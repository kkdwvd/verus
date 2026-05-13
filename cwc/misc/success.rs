use vstd::prelude::*;

#[path = "../common.rs"]
mod common;
use common::*;

verus! {

// Success policy: preserve locality when possible, but when a CPU's own domain
// queue is empty, fall back to the source domain that has stranded work.  This
// is the single policy choice that differs from broken_scenario.rs.

pub open spec fn policy_unblock_to_domain(pre: State, domain: nat) -> State
    recommends
        domain_valid(pre, domain),
{
    // The placement callback for this simplified model chooses a domain DSQ.
    // Both success and broken policies use the same placement behavior; the
    // interesting difference is dispatch.
    kfunc_dsq_insert_domain(pre, domain)
}

pub open spec fn policy_dispatch(pre: State, cpu: nat, fallback_domain: nat) -> State
    recommends
        cpu_valid(pre, cpu),
        domain_valid(pre, fallback_domain),
{
    let local_domain = pre.cpu_domain[cpu as int];
    if pre.domain_shared[local_domain as int] > 0 {
        // First preserve locality: if this CPU's own domain has work, use it.
        kfunc_dsq_move_domain_to_local(pre, local_domain, cpu)
    } else if pre.domain_shared[fallback_domain as int] > 0 {
        // CWC-critical branch: if this CPU's domain is empty but a known source
        // domain still has work, let this CPU consume that work instead of
        // remaining idle.
        kfunc_dsq_move_domain_to_local(pre, fallback_domain, cpu)
    } else {
        // No local or fallback work is available, so the callback has no CWC
        // obligation to create local work.
        pre
    }
}

// Generic callback combinator: repeat the unblock placement callback n times.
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

// Generic callback combinator: run dispatch on an arbitrary sequence of CPUs.
pub open spec fn policy_dispatch_cpu_seq(pre: State, cpus: Seq<nat>, fallback_domain: nat) -> State
    recommends
        valid(pre),
        cpu_seq_valid(pre, cpus),
        domain_valid(pre, fallback_domain),
    decreases cpus.len(),
{
    if cpus.len() == 0 {
        pre
    } else {
        policy_dispatch_cpu_seq(policy_dispatch(pre, cpus[0], fallback_domain), cpus.drop_first(), fallback_domain)
    }
}

// Meaning: repeated unblocks to one domain preserve validity and add exactly n
// tasks to that domain's queue.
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
        // Zero wakeups leave the state unchanged, so the postconditions reduce
        // to arithmetic identities.
    } else {
        // Peel off one wakeup, prove its direct effect, then use the induction
        // hypothesis for the remaining n-1 wakeups.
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

// Meaning: for a CPU in an empty domain, the fallback dispatch path consumes
// one task from fallback_domain and gives that CPU local work.
proof fn lemma_fallback_dispatch_consumes_source(
    pre: State,
    cpu: nat,
    fallback_domain: nat,
    empty_domain: nat,
)
    requires
        cpu_valid(pre, cpu),
        domain_valid(pre, fallback_domain),
        domain_valid(pre, empty_domain),
        cpu_in_domain(pre, cpu, empty_domain),
        pre.domain_shared[empty_domain as int] == 0,
        pre.domain_shared[fallback_domain as int] > 0,
    ensures
        valid(policy_dispatch(pre, cpu, fallback_domain)),
        same_topology(pre, policy_dispatch(pre, cpu, fallback_domain)),
        policy_dispatch(pre, cpu, fallback_domain).domain_shared[fallback_domain as int] + 1
            == pre.domain_shared[fallback_domain as int],
        policy_dispatch(pre, cpu, fallback_domain).domain_shared[empty_domain as int] == 0,
        !idle(policy_dispatch(pre, cpu, fallback_domain), cpu),
{
    assert(pre.cpu_domain[cpu as int] == empty_domain);
    let post = policy_dispatch(pre, cpu, fallback_domain);
    // Because the CPU's own domain is empty and fallback_domain has work,
    // policy_dispatch must take the fallback branch.  These assertions expose
    // the concrete state changes needed to prove the CPU is no longer idle.
    assert(post.local[cpu as int] == pre.local[cpu as int] + 1);
    assert(post.running[cpu as int] == pre.running[cpu as int]);
    assert(runnable_on_cpu(post, cpu) > 0);
}

// Meaning: the one-step fallback fact lifts over a whole CPU list.  If the
// source queue has at least as many tasks as the list length, every dispatch
// consumes one source-domain task, so the source queue is drained when counts
// match exactly.
proof fn lemma_fallback_dispatch_seq_drains_source(
    pre: State,
    cpus: Seq<nat>,
    fallback_domain: nat,
    empty_domain: nat,
)
    requires
        valid(pre),
        cpu_seq_valid(pre, cpus),
        cpu_seq_in_domain(pre, cpus, empty_domain),
        domain_valid(pre, fallback_domain),
        domain_valid(pre, empty_domain),
        pre.domain_shared[empty_domain as int] == 0,
        pre.domain_shared[fallback_domain as int] == cpus.len(),
    ensures
        valid(policy_dispatch_cpu_seq(pre, cpus, fallback_domain)),
        same_topology(pre, policy_dispatch_cpu_seq(pre, cpus, fallback_domain)),
        policy_dispatch_cpu_seq(pre, cpus, fallback_domain).domain_shared[fallback_domain as int] == 0,
        policy_dispatch_cpu_seq(pre, cpus, fallback_domain).domain_shared[empty_domain as int] == 0,
    decreases cpus.len(),
{
    if cpus.len() == 0 {
        // If there are no CPUs to dispatch and the source queue size equals
        // cpus.len(), the source queue is already empty.
        assert(pre.domain_shared[fallback_domain as int] == 0);
    } else {
        // Dispatch the head CPU using the one-step fallback lemma, then recurse
        // on the remaining CPUs.  The source queue count decreases in lockstep
        // with the CPU sequence length.
        assert(cpus[0] < pre.cpus);
        assert(pre.cpu_domain[cpus[0] as int] == empty_domain);
        lemma_fallback_dispatch_consumes_source(pre, cpus[0], fallback_domain, empty_domain);
        let after_one = policy_dispatch(pre, cpus[0], fallback_domain);
        lemma_cpu_seq_valid_tail(pre, cpus);
        lemma_cpu_seq_in_domain_tail(pre, cpus, empty_domain);
        assert(cpu_seq_valid(after_one, cpus.drop_first()));
        assert(cpu_seq_in_domain(after_one, cpus.drop_first(), empty_domain));
        assert(domain_valid(after_one, fallback_domain));
        assert(domain_valid(after_one, empty_domain));
        assert(after_one.domain_shared[fallback_domain as int] == cpus.drop_first().len());
        lemma_fallback_dispatch_seq_drains_source(
            after_one,
            cpus.drop_first(),
            fallback_domain,
            empty_domain,
        );
        assert(policy_dispatch_cpu_seq(pre, cpus, fallback_domain)
            == policy_dispatch_cpu_seq(after_one, cpus.drop_first(), fallback_domain));
    }
}

proof fn scenario_cross_domain_fallback_preserves_cwc()
    ensures
        domain_shared_cwc(
            policy_dispatch_cpu_seq(
                policy_unblock_n_to_domain(eight_cpu_numa_initial(true), 0nat, 4nat),
                domain1_cpus(),
                0nat,
            ),
        ),
{
    // This scenario mirrors the broken scenario exactly: four tasks wake in
    // domain 0 and CPUs 4-7 in domain 1 receive dispatch opportunities.  The
    // only difference is that this policy has the cross-domain fallback branch.
    let start = eight_cpu_numa_initial(true);
    let source_domain = 0nat;
    let idle_domain = 1nat;
    let dispatch_targets = domain1_cpus();

    assert(valid(start));
    assert(domain_valid(start, source_domain));
    assert(domain_valid(start, idle_domain));
    assert(cpu_seq_valid(start, dispatch_targets));
    assert(cpu_seq_in_domain(start, dispatch_targets, idle_domain));

    lemma_unblock_n_adds_to_domain(start, source_domain, 4nat);
    let after_unblocks = policy_unblock_n_to_domain(start, source_domain, 4nat);
    // After placement, all four tasks are stranded in domain 0 and domain 1's
    // queue is empty.  This is the point where a locality-only dispatch policy
    // would fail.
    assert(after_unblocks.domain_shared[source_domain as int] == 4);
    assert(after_unblocks.domain_shared[idle_domain as int] == 0);
    assert(cpu_seq_valid(after_unblocks, dispatch_targets));
    assert(cpu_seq_in_domain(after_unblocks, dispatch_targets, idle_domain));

    lemma_fallback_dispatch_seq_drains_source(
        after_unblocks,
        dispatch_targets,
        source_domain,
        idle_domain,
    );
    let after_dispatches = policy_dispatch_cpu_seq(after_unblocks, dispatch_targets, source_domain);
    // The fallback dispatch lemma gives the important global fact: no domain
    // queue still contains work.  Therefore the CWC implication is true
    // vacuously; there is no shared work left to demand non-idle CPUs.
    assert(after_dispatches.domain_shared[source_domain as int] == 0);
    assert(after_dispatches.domain_shared[idle_domain as int] == 0);
    assert(!has_shared_work(after_dispatches));
    assert(domain_shared_cwc(after_dispatches));
}

} // verus!

fn main() {}
