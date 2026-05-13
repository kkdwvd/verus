use vstd::prelude::*;

mod cfs_policy;
use cfs_policy::*;

verus! {

// Failing step-semantics proof for a more subtle CFS-inspired bug.
//
// The aggregate-only example fails before moving any work.  This file models a
// more realistic batching/bookkeeping mistake: the balancer repairs one
// overloaded/idle pair, but then uses the stale domain-load observation from the
// beginning of the pass to decide that no second repair is needed.  The result
// is a partial repair: useful work moved, helper specs are honest, but one
// overloaded CPU and one idle CPU remain.

pub enum Event {
    Unblock(nat),
    Block(nat),
    BeginUpdate(nat),
    EndUpdate(nat),
    BalanceTwoPairs(nat, nat, nat, nat, Observation),
}

pub open spec fn pairwise_distinct4(a: nat, b: nat, c: nat, d: nat) -> bool {
    &&& a != b
    &&& a != c
    &&& a != d
    &&& b != c
    &&& b != d
    &&& c != d
}

pub open spec fn legal_event(pre: State, event: Event) -> bool {
    match event {
        Event::Unblock(cpu) => cpu_valid(pre, cpu),
        Event::Block(cpu) => cpu_valid(pre, cpu),
        Event::BeginUpdate(cpu) => cpu_valid(pre, cpu),
        Event::EndUpdate(cpu) => cpu_valid(pre, cpu),
        Event::BalanceTwoPairs(first_source, first_target, second_source, second_target, obs) => {
            &&& valid_observation(pre, obs)
            &&& cpu_valid(pre, first_source)
            &&& cpu_valid(pre, first_target)
            &&& cpu_valid(pre, second_source)
            &&& cpu_valid(pre, second_target)
            &&& pairwise_distinct4(first_source, first_target, second_source, second_target)
        },
    }
}

// The BalanceTwoPairs event is bound to the stale-summary policy.  The other
// events are the same small scheduler state transitions used by the canonical
// success and aggregate-veto examples.
pub open spec fn step(pre: State, event: Event) -> State
    recommends
        legal_event(pre, event),
{
    match event {
        Event::Unblock(cpu) => model_unblock(pre, cpu),
        Event::Block(cpu) => model_block(pre, cpu),
        Event::BeginUpdate(cpu) => model_begin_update(pre, cpu),
        Event::EndUpdate(cpu) => model_end_update(pre, cpu),
        Event::BalanceTwoPairs(first_source, first_target, second_source, second_target, obs) =>
            policy_balance_two_pairs_stale_summary(
                pre,
                obs,
                first_source,
                first_target,
                second_source,
                second_target,
            ),
    }
}

// The event obligation says a two-pair balancing pass should establish GCWC
// when it is invoked on exactly two concrete overloaded/idle pairs and no other
// overload witnesses.  The final conjunct is the stale aggregate condition that
// causes the broken policy to skip the second repair.
pub open spec fn two_pair_repair_obligation(
    s: State,
    obs: Observation,
    first_source: nat,
    first_target: nat,
    second_source: nat,
    second_target: nat,
) -> bool {
    &&& valid_observation(s, obs)
    &&& cpu_valid(s, first_source)
    &&& cpu_valid(s, first_target)
    &&& cpu_valid(s, second_source)
    &&& cpu_valid(s, second_target)
    &&& pairwise_distinct4(first_source, first_target, second_source, second_target)
    &&& s.local[first_source as int] == 1
    &&& s.local[second_source as int] == 1
    &&& concurrent_overloaded(s, first_source)
    &&& concurrent_overloaded(s, second_source)
    &&& concurrent_idle(s, first_target)
    &&& concurrent_idle(s, second_target)
    &&& forall|cpu: nat| cpu < s.cpus && cpu != first_source && cpu != second_source ==>
        !concurrent_overloaded(s, cpu)
    &&& obs.domain_load[s.cpu_domain[second_source as int] as int]
        <= obs.domain_load[s.cpu_domain[second_target as int] as int]
}

pub open spec fn event_cwc_obligation(pre: State, event: Event, post: State) -> bool {
    match event {
        Event::BalanceTwoPairs(first_source, first_target, second_source, second_target, obs) => {
            two_pair_repair_obligation(pre, obs, first_source, first_target, second_source, second_target)
                ==> paper_gcwc(post)
        },
        _ => true,
    }
}

// After the first repair, the second pair is still a valid CWC witness pair.
//
// The proof is mostly bookkeeping: the honest move helper updates only
// first_source and first_target, and the pairwise-distinct precondition keeps the
// second source/target out of that write set.
proof fn lemma_first_repair_preserves_second_pair(
    pre: State,
    obs: Observation,
    first_source: nat,
    first_target: nat,
    second_source: nat,
    second_target: nat,
)
    requires
        two_pair_repair_obligation(pre, obs, first_source, first_target, second_source, second_target),
    ensures
        concurrent_overloaded(kfunc_move_local_to_local(pre, first_source, first_target), second_source),
        concurrent_idle(kfunc_move_local_to_local(pre, first_source, first_target), second_target),
        kfunc_move_local_to_local(pre, first_source, first_target).local[second_source as int]
            == pre.local[second_source as int],
{
    let after_first = kfunc_move_local_to_local(pre, first_source, first_target);
    assert(first_source != second_source);
    assert(first_target != second_source);
    assert(first_source != second_target);
    assert(first_target != second_target);
    assert(after_first.local[second_source as int] == pre.local[second_source as int]);
    assert(after_first.local[second_target as int] == pre.local[second_target as int]);
    assert(after_first.running[second_source as int] == pre.running[second_source as int]);
    assert(after_first.running[second_target as int] == pre.running[second_target as int]);
    assert(after_first.unblocked[second_source as int] == pre.unblocked[second_source as int]);
    assert(after_first.blocked[second_target as int] == pre.blocked[second_target as int]);
    assert(after_first.synced[second_target as int] == pre.synced[second_target as int]);
}

// The full broken step performs the first move and then skips the second move.
//
// Skipping the second move is caused by reusing the stale aggregate observation,
// not by a bad helper spec.  The helper would move the second task if called.
proof fn lemma_stale_summary_step_leaves_second_pair(
    pre: State,
    obs: Observation,
    first_source: nat,
    first_target: nat,
    second_source: nat,
    second_target: nat,
)
    requires
        two_pair_repair_obligation(pre, obs, first_source, first_target, second_source, second_target),
    ensures
        concurrent_overloaded(
            step(pre, Event::BalanceTwoPairs(first_source, first_target, second_source, second_target, obs)),
            second_source,
        ),
        concurrent_idle(
            step(pre, Event::BalanceTwoPairs(first_source, first_target, second_source, second_target, obs)),
            second_target,
        ),
{
    assert(overloaded(pre, first_source));
    assert(idle(pre, first_target));
    assert(pre.local[first_source as int] > 0);
    let after_first = kfunc_move_local_to_local(pre, first_source, first_target);
    lemma_first_repair_preserves_second_pair(pre, obs, first_source, first_target, second_source, second_target);

    assert(policy_balance_two_pairs_stale_summary(
        pre,
        obs,
        first_source,
        first_target,
        second_source,
        second_target,
    ) == after_first);
    assert(step(pre, Event::BalanceTwoPairs(first_source, first_target, second_source, second_target, obs))
        == after_first);
}

proof fn lemma_second_pair_refutes_gcwc(
    s: State,
    source_cpu: nat,
    target_cpu: nat,
)
    requires
        cpu_valid(s, source_cpu),
        cpu_valid(s, target_cpu),
        concurrent_overloaded(s, source_cpu),
        concurrent_idle(s, target_cpu),
    ensures
        !paper_gcwc(s),
{
    assert(source_cpu < s.cpus);
    assert(target_cpu < s.cpus);
    assert(exists|cpu: nat| cpu < s.cpus && concurrent_overloaded(s, cpu)) by {
        assert(source_cpu < s.cpus && concurrent_overloaded(s, source_cpu));
    }
    assert(!(forall|cpu: nat| cpu < s.cpus ==> !concurrent_idle(s, cpu)));
}

// Concrete 4+4 witness for the abstract precondition.  CPUs 0 and 1 each have
// one running task plus one queued local task; CPUs 4 and 6 are idle.  The stale
// observation says the two domains are equally loaded, causing the second repair
// to be skipped after the first repair succeeds.
pub open spec fn stale_summary_witness_state() -> State {
    State {
        cpus: 8nat,
        domains: 2nat,
        cpu_domain: seq![0nat, 0nat, 0nat, 0nat, 1nat, 1nat, 1nat, 1nat],
        dsq_created: true,
        domain_shared: seq![0nat, 0nat],
        local: seq![1nat, 1nat, 0nat, 0nat, 0nat, 0nat, 0nat, 0nat],
        running: seq![true, true, false, false, false, true, false, false],
        blocked: seq![false, false, false, false, false, false, false, false],
        unblocked: seq![false, false, false, false, false, false, false, false],
        synced: seq![true, true, true, true, true, true, true, true],
    }
}

pub open spec fn stale_summary_observation() -> Observation {
    Observation {
        domain_load: seq![3nat, 3nat],
    }
}

proof fn lemma_stale_summary_precondition_is_satisfiable()
    ensures
        two_pair_repair_obligation(
            stale_summary_witness_state(),
            stale_summary_observation(),
            0nat,
            4nat,
            1nat,
            6nat,
        ),
{
    let s = stale_summary_witness_state();
    let obs = stale_summary_observation();
    assert(valid(s));
    assert(valid_observation(s, obs));
    assert(cpu_valid(s, 0nat));
    assert(cpu_valid(s, 1nat));
    assert(cpu_valid(s, 4nat));
    assert(cpu_valid(s, 6nat));
    assert(pairwise_distinct4(0nat, 4nat, 1nat, 6nat));
    assert(s.local[0] == 1);
    assert(s.local[1] == 1);
    assert(runnable_on_cpu(s, 0nat) == 2);
    assert(runnable_on_cpu(s, 1nat) == 2);
    assert(concurrent_overloaded(s, 0nat));
    assert(concurrent_overloaded(s, 1nat));
    assert(runnable_on_cpu(s, 4nat) == 0);
    assert(runnable_on_cpu(s, 6nat) == 0);
    assert(concurrent_idle(s, 4nat));
    assert(concurrent_idle(s, 6nat));
    assert(obs.domain_load[s.cpu_domain[1] as int] == 3);
    assert(obs.domain_load[s.cpu_domain[6] as int] == 3);

    assert forall|cpu: nat| cpu < s.cpus && cpu != 0nat && cpu != 1nat implies !concurrent_overloaded(s, cpu) by {
        if cpu == 5nat {
            assert(runnable_on_cpu(s, cpu) == 1);
        } else {
            assert(runnable_on_cpu(s, cpu) == 0);
        }
    }
}

// Intended failure: the event-level CWC obligation is false for this policy.
// The proof first establishes exactly what went wrong, then asks Verus to accept
// the same obligation that the successful step file proves for the repaired
// policy.
proof fn attempted_step_cwc_for_stale_summary_policy(
    pre: State,
    obs: Observation,
    first_source: nat,
    first_target: nat,
    second_source: nat,
    second_target: nat,
)
    requires
        two_pair_repair_obligation(pre, obs, first_source, first_target, second_source, second_target),
    ensures
        event_cwc_obligation(
            pre,
            Event::BalanceTwoPairs(first_source, first_target, second_source, second_target, obs),
            step(pre, Event::BalanceTwoPairs(first_source, first_target, second_source, second_target, obs)),
        ),
{
    lemma_stale_summary_step_leaves_second_pair(
        pre,
        obs,
        first_source,
        first_target,
        second_source,
        second_target,
    );
    lemma_second_pair_refutes_gcwc(
        step(pre, Event::BalanceTwoPairs(first_source, first_target, second_source, second_target, obs)),
        second_source,
        second_target,
    );

    assert(event_cwc_obligation(
        pre,
        Event::BalanceTwoPairs(first_source, first_target, second_source, second_target, obs),
        step(pre, Event::BalanceTwoPairs(first_source, first_target, second_source, second_target, obs)),
    ));
}

} // verus!

fn main() {}
