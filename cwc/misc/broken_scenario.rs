use vstd::prelude::*;

#[path = "../common.rs"]
mod common;
use common::*;

verus! {

// Broken policy: preserve locality when possible, but do not fall back to a
// different domain when the local domain queue is empty.  This is the only
// policy choice that differs from success.rs.

pub open spec fn policy_unblock_to_domain(pre: State, domain: nat) -> State
    recommends
        domain_valid(pre, domain),
{
    // Same placement as success.rs: unblocked work is inserted into the chosen
    // source domain.  The bug is not hidden here.
    kfunc_dsq_insert_domain(pre, domain)
}

pub open spec fn policy_dispatch(pre: State, cpu: nat, _fallback_domain: nat) -> State
    recommends
        cpu_valid(pre, cpu),
{
    let local_domain = pre.cpu_domain[cpu as int];
    if pre.domain_shared[local_domain as int] > 0 {
        // Locality-preserving fast path.  This part is reasonable by itself.
        kfunc_dsq_move_domain_to_local(pre, local_domain, cpu)
    } else {
        // Missing branch: success.rs checks fallback_domain here.  This version
        // leaves the CPU idle even if another domain has runnable work.
        pre
    }
}

// Same generic callback combinator as success.rs.
pub open spec fn policy_unblock_n_to_domain(pre: State, domain: nat, n: nat) -> State
    recommends
        domain_valid(pre, domain),
    decreases n,
{
    if n == 0 {
        pre
    } else {
        policy_unblock_n_to_domain(policy_unblock_to_domain(pre, domain), domain, (n - 1) as nat)
    }
}

// Same generic callback combinator as success.rs.  The implementation differs
// only through policy_dispatch above.
pub open spec fn policy_dispatch_cpu_seq(pre: State, cpus: Seq<nat>, fallback_domain: nat) -> State
    recommends
        valid(pre),
        cpu_seq_valid(pre, cpus),
    decreases cpus.len(),
{
    if cpus.len() == 0 {
        pre
    } else {
        policy_dispatch_cpu_seq(policy_dispatch(pre, cpus[0], fallback_domain), cpus.drop_first(), fallback_domain)
    }
}

// Meaning: repeated unblocks to one domain preserve validity and add exactly n
// tasks to that domain's queue.  This lemma is neutral: it proves the placement
// effect shared by the success and broken policies.
proof fn lemma_unblock_n_adds_to_domain(pre: State, domain: nat, n: nat)
    requires
        domain_valid(pre, domain),
    ensures
        valid(policy_unblock_n_to_domain(pre, domain, n)),
        same_topology(pre, policy_unblock_n_to_domain(pre, domain, n)),
        policy_unblock_n_to_domain(pre, domain, n).domain_shared[domain as int]
            == pre.domain_shared[domain as int] + n,
        forall|d: nat| d < pre.domains && d != domain ==>
            policy_unblock_n_to_domain(pre, domain, n).domain_shared[d as int]
                == pre.domain_shared[d as int],
    decreases n,
{
    if n == 0 {
        // No wakeups: nothing changes.
    } else {
        // Same induction structure as success.rs.  This proof establishes that
        // the later failure is not due to placement arithmetic.
        let after_one = policy_unblock_to_domain(pre, domain);
        assert(valid(after_one));
        assert(after_one.domain_shared[domain as int] == pre.domain_shared[domain as int] + 1);
        assert forall|d: nat| d < pre.domains && d != domain implies after_one.domain_shared[d as int]
            == pre.domain_shared[d as int] by {
        }
        lemma_unblock_n_adds_to_domain(after_one, domain, (n - 1) as nat);
        assert(policy_unblock_n_to_domain(pre, domain, n) == policy_unblock_n_to_domain(after_one, domain, (n - 1) as nat));
    }
}

// Meaning: wakeups placed into the source domain do not change an idle witness
// CPU in another domain.  This isolates the later CWC failure to the dispatch
// policy, not to the wakeup helper or ghost exception model.
proof fn lemma_unblock_n_preserves_idle_witness(pre: State, domain: nat, n: nat, witness: nat)
    requires
        domain_valid(pre, domain),
        cpu_valid(pre, witness),
        concurrent_idle(pre, witness),
    ensures
        cpu_valid(policy_unblock_n_to_domain(pre, domain, n), witness),
        concurrent_idle(policy_unblock_n_to_domain(pre, domain, n), witness),
    decreases n,
{
    if n == 0 {
        // Zero wakeups trivially preserve the chosen idle witness.
    } else {
        // A wakeup into `domain` only changes domain_shared, so it cannot change
        // the witness CPU's local queue, running bit, or CWC exception flags.
        let after_one = policy_unblock_to_domain(pre, domain);
        assert(valid(after_one));
        assert(after_one.local[witness as int] == pre.local[witness as int]);
        assert(after_one.running[witness as int] == pre.running[witness as int]);
        assert(after_one.blocked[witness as int] == pre.blocked[witness as int]);
        assert(after_one.synced[witness as int] == pre.synced[witness as int]);
        assert(concurrent_idle(after_one, witness));
        lemma_unblock_n_preserves_idle_witness(after_one, domain, (n - 1) as nat, witness);
        assert(policy_unblock_n_to_domain(pre, domain, n) == policy_unblock_n_to_domain(after_one, domain, (n - 1) as nat));
    }
}

// Meaning: if a CPU's own domain queue is empty, this policy leaves the state
// unchanged.  That is exactly the missing cross-domain fallback.
proof fn lemma_local_only_dispatch_empty_domain_preserves_witness(
    pre: State,
    cpu: nat,
    witness: nat,
    source_domain: nat,
    empty_domain: nat,
)
    requires
        cpu_valid(pre, cpu),
        cpu_valid(pre, witness),
        domain_valid(pre, source_domain),
        domain_valid(pre, empty_domain),
        cpu_in_domain(pre, cpu, empty_domain),
        cpu_in_domain(pre, witness, empty_domain),
        pre.domain_shared[empty_domain as int] == 0,
        concurrent_idle(pre, witness),
    ensures
        valid(policy_dispatch(pre, cpu, source_domain)),
        same_topology(pre, policy_dispatch(pre, cpu, source_domain)),
        policy_dispatch(pre, cpu, source_domain).domain_shared[source_domain as int]
            == pre.domain_shared[source_domain as int],
        policy_dispatch(pre, cpu, source_domain).domain_shared[empty_domain as int] == 0,
        concurrent_idle(policy_dispatch(pre, cpu, source_domain), witness),
{
    assert(pre.cpu_domain[cpu as int] == empty_domain);
    // Since this CPU's local domain queue is empty and the policy has no
    // fallback branch, dispatch is exactly the identity transition.  This is
    // the local form of the bug.
    assert(policy_dispatch(pre, cpu, source_domain) == pre);
}

// Meaning: the one-step missing-fallback fact lifts over a whole list of CPUs
// in the idle domain.  No CPU in that list can consume source-domain work.
proof fn lemma_local_only_dispatch_seq_preserves_witness(
    pre: State,
    cpus: Seq<nat>,
    witness: nat,
    source_domain: nat,
    empty_domain: nat,
)
    requires
        valid(pre),
        cpu_seq_valid(pre, cpus),
        cpu_seq_in_domain(pre, cpus, empty_domain),
        cpu_valid(pre, witness),
        domain_valid(pre, source_domain),
        domain_valid(pre, empty_domain),
        cpu_in_domain(pre, witness, empty_domain),
        pre.domain_shared[empty_domain as int] == 0,
        concurrent_idle(pre, witness),
    ensures
        valid(policy_dispatch_cpu_seq(pre, cpus, source_domain)),
        same_topology(pre, policy_dispatch_cpu_seq(pre, cpus, source_domain)),
        policy_dispatch_cpu_seq(pre, cpus, source_domain).domain_shared[source_domain as int]
            == pre.domain_shared[source_domain as int],
        policy_dispatch_cpu_seq(pre, cpus, source_domain).domain_shared[empty_domain as int] == 0,
        concurrent_idle(policy_dispatch_cpu_seq(pre, cpus, source_domain), witness),
    decreases cpus.len(),
{
    if cpus.len() == 0 {
        // No more CPUs to dispatch, so the current witness and source-domain
        // queue are preserved as-is.
    } else {
        // Dispatch one CPU from the empty domain.  The one-step lemma shows this
        // does nothing useful, and the induction hypothesis repeats that fact
        // for the remaining CPUs.
        assert(cpus[0] < pre.cpus);
        assert(pre.cpu_domain[cpus[0] as int] == empty_domain);
        lemma_local_only_dispatch_empty_domain_preserves_witness(
            pre,
            cpus[0],
            witness,
            source_domain,
            empty_domain,
        );
        let after_one = policy_dispatch(pre, cpus[0], source_domain);
        lemma_cpu_seq_valid_tail(pre, cpus);
        lemma_cpu_seq_in_domain_tail(pre, cpus, empty_domain);
        assert(cpu_seq_valid(after_one, cpus.drop_first()));
        assert(cpu_seq_in_domain(after_one, cpus.drop_first(), empty_domain));
        assert(cpu_valid(after_one, witness));
        assert(domain_valid(after_one, source_domain));
        assert(domain_valid(after_one, empty_domain));
        assert(cpu_in_domain(after_one, witness, empty_domain));
        lemma_local_only_dispatch_seq_preserves_witness(
            after_one,
            cpus.drop_first(),
            witness,
            source_domain,
            empty_domain,
        );
        assert(policy_dispatch_cpu_seq(pre, cpus, source_domain)
            == policy_dispatch_cpu_seq(after_one, cpus.drop_first(), source_domain));
    }
}

proof fn scenario_domain_locality_policy_breaks_cwc()
    ensures
        domain_shared_cwc(
            policy_dispatch_cpu_seq(
                policy_unblock_n_to_domain(eight_cpu_numa_initial(true), 0nat, 4nat),
                domain1_cpus(),
                0nat,
            ),
        ),
{
    // Same scenario shape as success.rs: four tasks wake in domain 0 and CPUs
    // 4-7 in domain 1 receive dispatch opportunities.  The only semantic
    // difference is the missing fallback branch in policy_dispatch.
    let start = eight_cpu_numa_initial(true);
    let source_domain = 0nat;
    let idle_domain = 1nat;
    let witness = 4nat;
    let dispatch_targets = domain1_cpus();

    assert(valid(start));
    assert(domain_valid(start, source_domain));
    assert(domain_valid(start, idle_domain));
    assert(cpu_seq_valid(start, dispatch_targets));
    assert(cpu_seq_in_domain(start, dispatch_targets, idle_domain));
    assert(cpu_valid(start, witness));
    assert(cpu_in_domain(start, witness, idle_domain));
    assert(concurrent_idle(start, witness));

    lemma_unblock_n_adds_to_domain(start, source_domain, 4nat);
    lemma_unblock_n_preserves_idle_witness(start, source_domain, 4nat, witness);
    let after_unblocks = policy_unblock_n_to_domain(start, source_domain, 4nat);
    // After placement, domain 0 has all the work and domain 1 is still empty.
    // CPU 4 is our witness: it is idle, synchronized, and not explained by a
    // block exception.
    assert(valid(after_unblocks));
    assert(domain_valid(after_unblocks, idle_domain));
    assert(after_unblocks.domain_shared[source_domain as int] == 4);
    assert(after_unblocks.domain_shared[idle_domain as int] == 0);
    assert(cpu_seq_valid(after_unblocks, dispatch_targets));
    assert(cpu_seq_in_domain(after_unblocks, dispatch_targets, idle_domain));
    assert(cpu_valid(after_unblocks, witness));
    assert(cpu_in_domain(after_unblocks, witness, idle_domain));
    assert(concurrent_idle(after_unblocks, witness));

    lemma_local_only_dispatch_seq_preserves_witness(
        after_unblocks,
        dispatch_targets,
        witness,
        source_domain,
        idle_domain,
    );
    let after_dispatches = policy_dispatch_cpu_seq(after_unblocks, dispatch_targets, source_domain);
    // Dispatching CPUs 4-7 did not consume domain 0 work.  The witness CPU 4 is
    // still concurrently idle.  These two facts contradict domain_shared_cwc.
    assert(valid(after_dispatches));
    assert(domain_valid(after_dispatches, idle_domain));
    assert(after_dispatches.domain_shared[source_domain as int] == 4);
    assert(after_dispatches.domain_shared[idle_domain as int] == 0);
    assert(has_shared_work(after_dispatches));
    assert(cpu_valid(after_dispatches, witness));
    assert(concurrent_idle(after_dispatches, witness));

    // Intended failure: the shared machinery establishes a concrete witness
    // against the final forall in domain_shared_cwc.
    assert(domain_shared_cwc(after_dispatches));
}

} // verus!

fn main() {}
