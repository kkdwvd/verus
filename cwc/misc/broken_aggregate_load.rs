use vstd::prelude::*;

#[path = "../common.rs"]
mod common;
use common::*;

verus! {

// Broken policy inspired by the CFS bugs discussed in the Ipanema paper.
//
// This is deliberately more subtle than a scheduler that never steals work from
// another domain.  Here the load balancer does have a cross-domain move path,
// and the helper that moves work between CPUs is honest.  The mistake is in the
// scheduling code that decides whether to invoke the helper: it compares
// aggregate domain-load observations and skips the move if the destination
// domain appears at least as loaded as the source domain.
//
// That kind of guard can be realistic and wrong.  A domain-level load summary
// can be stale, weighted, or simply too coarse: one busy or high-weight CPU can
// make a domain look fully loaded while another CPU in the same domain is idle.
// CWC is per CPU, so aggregate balance is not enough evidence.

pub struct Observation {
    // Scheduler-visible domain summaries.  These are not trusted facts about
    // every CPU in the domain; they are the kind of non-synchronized aggregate
    // reads that a scalable load balancer might use to avoid expensive scans.
    pub domain_load: Seq<nat>,
}

pub open spec fn valid_observation(s: State, obs: Observation) -> bool {
    valid(s) && obs.domain_load.len() == s.domains
}

// Honest load-balancing helper: move one queued runnable task from one CPU to
// another CPU.  The helper itself is not the bug; if the scheduler calls it, it
// faithfully reduces source local backlog and gives the destination local work.
pub open spec fn kfunc_move_local_to_local(pre: State, source_cpu: nat, target_cpu: nat) -> State
    recommends
        cpu_valid(pre, source_cpu),
        cpu_valid(pre, target_cpu),
        pre.local[source_cpu as int] > 0,
{
    State {
        local: pre.local
            .update(source_cpu as int, (pre.local[source_cpu as int] - 1) as nat)
            .update(target_cpu as int, pre.local[target_cpu as int] + 1),
        ..pre
    }
}

// Aggregate-load guarded balancer.
//
// The intended behavior is plausible: move local backlog from source_cpu to
// target_cpu only when the source CPU is overloaded, the target CPU is idle, and
// the source domain's observed load is greater than the target domain's observed
// load.  The bug is that the final aggregate comparison can veto a move that CWC
// requires.
pub open spec fn policy_balance_by_observed_domain_load(
    pre: State,
    obs: Observation,
    source_cpu: nat,
    target_cpu: nat,
) -> State
    recommends
        valid_observation(pre, obs),
        cpu_valid(pre, source_cpu),
        cpu_valid(pre, target_cpu),
{
    let source_domain = pre.cpu_domain[source_cpu as int];
    let target_domain = pre.cpu_domain[target_cpu as int];
    if obs.domain_load[source_domain as int] > obs.domain_load[target_domain as int]
        && overloaded(pre, source_cpu)
        && idle(pre, target_cpu)
        && pre.local[source_cpu as int] > 0
    {
        kfunc_move_local_to_local(pre, source_cpu, target_cpu)
    } else {
        pre
    }
}

// The abstract counterexample shape.
//
// The actual machine state has a concurrent-overloaded source CPU and a
// concurrent-idle target CPU.  The scheduler nevertheless sees aggregate domain
// summaries under which the destination domain is not less loaded than the
// source domain, so the guard above will skip the honest move helper.
pub open spec fn aggregate_guard_masks_per_cpu_imbalance(
    s: State,
    obs: Observation,
    source_cpu: nat,
    target_cpu: nat,
) -> bool {
    &&& valid_observation(s, obs)
    &&& cpu_valid(s, source_cpu)
    &&& cpu_valid(s, target_cpu)
    &&& s.cpu_domain[source_cpu as int] != s.cpu_domain[target_cpu as int]
    &&& s.local[source_cpu as int] > 0
    &&& concurrent_overloaded(s, source_cpu)
    &&& concurrent_idle(s, target_cpu)
    &&& obs.domain_load[s.cpu_domain[source_cpu as int] as int]
        <= obs.domain_load[s.cpu_domain[target_cpu as int] as int]
}

// The guard failure is a scheduler-code fact, not a helper-spec fact.
//
// Even though the source CPU is overloaded and the target CPU is idle, the
// aggregate comparison is false.  The policy therefore returns the unchanged
// state, preserving the actual per-CPU CWC violation.
proof fn lemma_aggregate_guard_skip_preserves_imbalance(
    pre: State,
    obs: Observation,
    source_cpu: nat,
    target_cpu: nat,
)
    requires
        aggregate_guard_masks_per_cpu_imbalance(pre, obs, source_cpu, target_cpu),
    ensures
        aggregate_guard_masks_per_cpu_imbalance(
            policy_balance_by_observed_domain_load(pre, obs, source_cpu, target_cpu),
            obs,
            source_cpu,
            target_cpu,
        ),
{
    let source_domain = pre.cpu_domain[source_cpu as int];
    let target_domain = pre.cpu_domain[target_cpu as int];
    assert(obs.domain_load[source_domain as int] <= obs.domain_load[target_domain as int]);
    assert(!(obs.domain_load[source_domain as int] > obs.domain_load[target_domain as int]));
    assert(policy_balance_by_observed_domain_load(pre, obs, source_cpu, target_cpu) == pre);
}

// Connect the masked per-CPU imbalance to the paper-style GCWC predicate.
//
// This uses the original CWC shape from the paper: if some CPU is concurrently
// overloaded, then every CPU must fail to be concurrently idle.  One overloaded
// source CPU and one idle target CPU are enough to refute it.
proof fn lemma_masked_imbalance_refutes_paper_gcwc(
    s: State,
    obs: Observation,
    source_cpu: nat,
    target_cpu: nat,
)
    requires
        aggregate_guard_masks_per_cpu_imbalance(s, obs, source_cpu, target_cpu),
    ensures
        !paper_gcwc(s),
{
    assert(source_cpu < s.cpus);
    assert(target_cpu < s.cpus);
    assert(concurrent_overloaded(s, source_cpu));
    assert(concurrent_idle(s, target_cpu));
    assert(exists|cpu: nat| cpu < s.cpus && concurrent_overloaded(s, cpu)) by {
        assert(source_cpu < s.cpus && concurrent_overloaded(s, source_cpu));
    }
    assert(!(forall|cpu: nat| cpu < s.cpus ==> !concurrent_idle(s, cpu)));
}

// Verified diagnosis: for any state where aggregate domain summaries mask an
// actual per-CPU imbalance, this balancer preserves a GCWC counterexample.
proof fn theorem_aggregate_guard_preserves_counterexample(
    pre: State,
    obs: Observation,
    source_cpu: nat,
    target_cpu: nat,
)
    requires
        aggregate_guard_masks_per_cpu_imbalance(pre, obs, source_cpu, target_cpu),
    ensures
        !paper_gcwc(policy_balance_by_observed_domain_load(pre, obs, source_cpu, target_cpu)),
{
    lemma_aggregate_guard_skip_preserves_imbalance(pre, obs, source_cpu, target_cpu);
    lemma_masked_imbalance_refutes_paper_gcwc(
        policy_balance_by_observed_domain_load(pre, obs, source_cpu, target_cpu),
        obs,
        source_cpu,
        target_cpu,
    );
}

// A topology-level witness that the generic precondition is satisfiable.
//
// This is not an event trace.  It just records one possible observed state on
// the shared 4+4 topology: CPU 0 is overloaded, CPU 4 is idle, and the aggregate
// observations make the target domain look at least as loaded as the source.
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
        // Equal observed domain loads are enough to suppress a strict
        // "source domain must be heavier" balancing rule.  In a real scheduler
        // this equality could come from stale non-synchronized reads, weights,
        // or a domain average that hides an idle CPU.
        domain_load: seq![2nat, 2nat],
    }
}

proof fn lemma_aggregate_masked_precondition_is_satisfiable()
    ensures
        aggregate_guard_masks_per_cpu_imbalance(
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
    assert(s.cpu_domain[0] != s.cpu_domain[4]);
    assert(s.local[0] == 1);
    assert(s.running[0]);
    assert(runnable_on_cpu(s, 0nat) == 2);
    assert(overloaded(s, 0nat));
    assert(!s.unblocked[0]);
    assert(concurrent_overloaded(s, 0nat));
    assert(s.local[4] == 0);
    assert(!s.running[4]);
    assert(runnable_on_cpu(s, 4nat) == 0);
    assert(idle(s, 4nat));
    assert(!s.blocked[4]);
    assert(s.synced[4]);
    assert(concurrent_idle(s, 4nat));
    assert(obs.domain_load[0] == 2);
    assert(obs.domain_load[1] == 2);
    assert(obs.domain_load[s.cpu_domain[0] as int] <= obs.domain_load[s.cpu_domain[4] as int]);
}

// Intended failure: this is the proof obligation a developer might expect from
// the aggregate-load balancer.  The preceding theorem shows that the obligation
// is false for a satisfiable class of states.
proof fn attempted_gcwc_claim_for_aggregate_guard()
    ensures
        paper_gcwc(policy_balance_by_observed_domain_load(
            aggregate_masked_witness_state(),
            aggregate_masked_observation(),
            0nat,
            4nat,
        )),
{
    lemma_aggregate_masked_precondition_is_satisfiable();
    theorem_aggregate_guard_preserves_counterexample(
        aggregate_masked_witness_state(),
        aggregate_masked_observation(),
        0nat,
        4nat,
    );
    assert(paper_gcwc(policy_balance_by_observed_domain_load(
        aggregate_masked_witness_state(),
        aggregate_masked_observation(),
        0nat,
        4nat,
    )));
}

} // verus!

fn main() {}
