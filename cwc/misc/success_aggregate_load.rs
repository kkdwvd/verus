use vstd::prelude::*;

#[path = "../common.rs"]
mod common;
use common::*;

verus! {

// Fixed version of broken_aggregate_load.rs.
//
// The scheduler may still use aggregate domain-load observations as a cheap
// fast path.  The repair is that a coarse observation is no longer allowed to
// veto a concrete per-CPU CWC witness: if the candidate source CPU is actually
// overloaded and the candidate target CPU is actually idle, dispatch invokes the
// honest move helper even when the aggregate comparison says the destination
// domain is not lighter.

pub struct Observation {
    pub domain_load: Seq<nat>,
}

pub open spec fn valid_observation(s: State, obs: Observation) -> bool {
    valid(s) && obs.domain_load.len() == s.domains
}

pub open spec fn kfunc_move_local_to_local(pre: State, source_cpu: nat, target_cpu: nat) -> State
    recommends
        cpu_valid(pre, source_cpu),
        cpu_valid(pre, target_cpu),
        source_cpu != target_cpu,
        pre.local[source_cpu as int] > 0,
{
    State {
        local: pre.local
            .update(source_cpu as int, (pre.local[source_cpu as int] - 1) as nat)
            .update(target_cpu as int, pre.local[target_cpu as int] + 1),
        ..pre
    }
}

pub open spec fn policy_balance_with_per_cpu_repair(
    pre: State,
    obs: Observation,
    source_cpu: nat,
    target_cpu: nat,
) -> State
    recommends
        valid_observation(pre, obs),
        cpu_valid(pre, source_cpu),
        cpu_valid(pre, target_cpu),
        source_cpu != target_cpu,
{
    let source_domain = pre.cpu_domain[source_cpu as int];
    let target_domain = pre.cpu_domain[target_cpu as int];
    if obs.domain_load[source_domain as int] > obs.domain_load[target_domain as int]
        && overloaded(pre, source_cpu)
        && idle(pre, target_cpu)
        && pre.local[source_cpu as int] > 0
    {
        // Cheap aggregate-load path: when the domain summary agrees with the
        // per-CPU facts, move immediately.
        kfunc_move_local_to_local(pre, source_cpu, target_cpu)
    } else if overloaded(pre, source_cpu)
        && idle(pre, target_cpu)
        && pre.local[source_cpu as int] > 0
    {
        // CWC repair path: even if aggregate domain summaries are equal, stale,
        // or misleading, the concrete overloaded/idle pair is enough evidence
        // to repair the work-conservation witness.
        kfunc_move_local_to_local(pre, source_cpu, target_cpu)
    } else {
        pre
    }
}

// Generic precondition for proving the repaired callback.
//
// This is intentionally stronger than "there exists some violation": the
// callback is passed the source/target pair it is about to repair, and we assume
// no other CPU is concurrently overloaded.  That lets the proof focus on the
// bug from broken_aggregate_load.rs: an aggregate-load guard masking this one
// concrete imbalance.
pub open spec fn single_pair_cwc_repair_obligation(
    s: State,
    obs: Observation,
    source_cpu: nat,
    target_cpu: nat,
) -> bool {
    &&& valid_observation(s, obs)
    &&& cpu_valid(s, source_cpu)
    &&& cpu_valid(s, target_cpu)
    &&& source_cpu != target_cpu
    &&& s.cpu_domain[source_cpu as int] != s.cpu_domain[target_cpu as int]
    &&& s.local[source_cpu as int] == 1
    &&& concurrent_overloaded(s, source_cpu)
    &&& concurrent_idle(s, target_cpu)
    &&& forall|cpu: nat| cpu < s.cpus && cpu != source_cpu ==> !concurrent_overloaded(s, cpu)
}

// The repair branch moves exactly one queued task from source_cpu to target_cpu.
//
// Because the source had exactly one queued local task in addition to its
// running task, moving that local task makes the source no longer overloaded.
// Because the target was idle, receiving one local task makes it no longer idle
// and still not overloaded.
proof fn lemma_repair_move_eliminates_pair(
    pre: State,
    obs: Observation,
    source_cpu: nat,
    target_cpu: nat,
)
    requires
        single_pair_cwc_repair_obligation(pre, obs, source_cpu, target_cpu),
    ensures
        valid(policy_balance_with_per_cpu_repair(pre, obs, source_cpu, target_cpu)),
        !overloaded(policy_balance_with_per_cpu_repair(pre, obs, source_cpu, target_cpu), source_cpu),
        !idle(policy_balance_with_per_cpu_repair(pre, obs, source_cpu, target_cpu), target_cpu),
        !overloaded(policy_balance_with_per_cpu_repair(pre, obs, source_cpu, target_cpu), target_cpu),
{
    assert(overloaded(pre, source_cpu));
    assert(idle(pre, target_cpu));
    assert(pre.local[source_cpu as int] > 0);
    let post = policy_balance_with_per_cpu_repair(pre, obs, source_cpu, target_cpu);
    assert(post == kfunc_move_local_to_local(pre, source_cpu, target_cpu));

    assert(pre.local[source_cpu as int] == 1);
    assert(post.local[source_cpu as int] == 0);
    assert(post.running[source_cpu as int] == pre.running[source_cpu as int]);
    assert(runnable_on_cpu(post, source_cpu) <= 1);
    assert(!overloaded(post, source_cpu));

    assert(idle(pre, target_cpu));
    assert(pre.local[target_cpu as int] == 0);
    assert(!pre.running[target_cpu as int]);
    assert(post.local[target_cpu as int] == 1);
    assert(post.running[target_cpu as int] == pre.running[target_cpu as int]);
    assert(runnable_on_cpu(post, target_cpu) == 1);
    assert(!idle(post, target_cpu));
    assert(!overloaded(post, target_cpu));
}

// Other CPUs keep their local queues and running bits.
//
// This packages the sequence-update arithmetic needed by the final forall over
// all CPUs.  The move helper only touches source_cpu and target_cpu.
proof fn lemma_repair_preserves_other_cpu_loads(
    pre: State,
    obs: Observation,
    source_cpu: nat,
    target_cpu: nat,
    cpu: nat,
)
    requires
        single_pair_cwc_repair_obligation(pre, obs, source_cpu, target_cpu),
        cpu < pre.cpus,
        cpu != source_cpu,
        cpu != target_cpu,
    ensures
        runnable_on_cpu(policy_balance_with_per_cpu_repair(pre, obs, source_cpu, target_cpu), cpu)
            == runnable_on_cpu(pre, cpu),
        concurrent_overloaded(policy_balance_with_per_cpu_repair(pre, obs, source_cpu, target_cpu), cpu)
            == concurrent_overloaded(pre, cpu),
{
    let post = policy_balance_with_per_cpu_repair(pre, obs, source_cpu, target_cpu);
    assert(post == kfunc_move_local_to_local(pre, source_cpu, target_cpu));
    assert(post.local[cpu as int] == pre.local[cpu as int]);
    assert(post.running[cpu as int] == pre.running[cpu as int]);
    assert(post.unblocked[cpu as int] == pre.unblocked[cpu as int]);
}

// The fixed callback discharges the paper-style GCWC obligation for the
// single-pair repair case: after the move, there is no concurrent-overloaded
// CPU left, so the GCWC implication is true.
proof fn theorem_per_cpu_repair_establishes_gcwc(
    pre: State,
    obs: Observation,
    source_cpu: nat,
    target_cpu: nat,
)
    requires
        single_pair_cwc_repair_obligation(pre, obs, source_cpu, target_cpu),
    ensures
        paper_gcwc(policy_balance_with_per_cpu_repair(pre, obs, source_cpu, target_cpu)),
{
    let post = policy_balance_with_per_cpu_repair(pre, obs, source_cpu, target_cpu);
    lemma_repair_move_eliminates_pair(pre, obs, source_cpu, target_cpu);

    assert forall|cpu: nat| cpu < post.cpus implies !concurrent_overloaded(post, cpu) by {
        if cpu == source_cpu {
            assert(!overloaded(post, source_cpu));
        } else if cpu == target_cpu {
            assert(!overloaded(post, target_cpu));
        } else {
            lemma_repair_preserves_other_cpu_loads(pre, obs, source_cpu, target_cpu, cpu);
            assert(!concurrent_overloaded(pre, cpu));
        }
    }
    assert(!(exists|cpu: nat| cpu < post.cpus && concurrent_overloaded(post, cpu)));
    assert(paper_gcwc(post));
}

// Same topology-level witness shape as broken_aggregate_load.rs.  The aggregate
// observations are equal, so the broken policy would skip the move.  The fixed
// policy repairs the concrete overloaded/idle pair anyway.
pub open spec fn aggregate_masked_witness_state() -> State {
    State {
        cpus: 8nat,
        domains: 2nat,
        cpu_domain: seq![0nat, 0nat, 0nat, 0nat, 1nat, 1nat, 1nat, 1nat],
        dsq_created: true,
        domain_shared: seq![0nat, 0nat],
        local: seq![1nat, 0nat, 0nat, 0nat, 0nat, 0nat, 0nat, 0nat],
        running: seq![true, false, false, false, false, true, false, false],
        blocked: seq![false, false, false, false, false, false, false, false],
        unblocked: seq![false, false, false, false, false, false, false, false],
        synced: seq![true, true, true, true, true, true, true, true],
    }
}

pub open spec fn aggregate_masked_observation() -> Observation {
    Observation {
        domain_load: seq![2nat, 2nat],
    }
}

proof fn lemma_witness_satisfies_repair_obligation()
    ensures
        single_pair_cwc_repair_obligation(
            aggregate_masked_witness_state(),
            aggregate_masked_observation(),
            0nat,
            4nat,
        ),
{
    let s = aggregate_masked_witness_state();
    let obs = aggregate_masked_observation();
    assert(valid(s));
    assert(valid_observation(s, obs));
    assert(cpu_valid(s, 0nat));
    assert(cpu_valid(s, 4nat));
    assert(s.cpu_domain[0] == 0);
    assert(s.cpu_domain[4] == 1);
    assert(s.local[0] == 1);
    assert(s.running[0]);
    assert(runnable_on_cpu(s, 0nat) == 2);
    assert(concurrent_overloaded(s, 0nat));
    assert(s.local[4] == 0);
    assert(!s.running[4]);
    assert(runnable_on_cpu(s, 4nat) == 0);
    assert(concurrent_idle(s, 4nat));

    assert forall|cpu: nat| cpu < s.cpus && cpu != 0nat implies !concurrent_overloaded(s, cpu) by {
        if cpu == 1nat {
            assert(runnable_on_cpu(s, cpu) == 0);
        } else if cpu == 2nat {
            assert(runnable_on_cpu(s, cpu) == 0);
        } else if cpu == 3nat {
            assert(runnable_on_cpu(s, cpu) == 0);
        } else if cpu == 4nat {
            assert(runnable_on_cpu(s, cpu) == 0);
        } else if cpu == 5nat {
            assert(runnable_on_cpu(s, cpu) == 1);
        } else if cpu == 6nat {
            assert(runnable_on_cpu(s, cpu) == 0);
        } else {
            assert(cpu == 7nat);
            assert(runnable_on_cpu(s, cpu) == 0);
        }
    }
}

proof fn scenario_aggregate_load_repair_preserves_gcwc()
    ensures
        paper_gcwc(policy_balance_with_per_cpu_repair(
            aggregate_masked_witness_state(),
            aggregate_masked_observation(),
            0nat,
            4nat,
        )),
{
    lemma_witness_satisfies_repair_obligation();
    theorem_per_cpu_repair_establishes_gcwc(
        aggregate_masked_witness_state(),
        aggregate_masked_observation(),
        0nat,
        4nat,
    );
}

} // verus!

fn main() {}
