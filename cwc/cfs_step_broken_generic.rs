use vstd::prelude::*;

mod cfs_policy;
use cfs_policy::*;

verus! {

// Generic broken step proof.
//
// This file is intentionally different from the diagnostic broken examples.
// It does not construct an 8-CPU witness state and does not prove a bespoke
// counterexample lemma before failing.  Instead, it follows the same proof
// method as cfs_step_success.rs:
//
//   1. define the scheduler Event type,
//   2. define legal_event,
//   3. bind Event::Balance to a policy in step,
//   4. state the per-event CWC obligation, and
//   5. try to prove the generic one-step theorem for arbitrary pre/event.
//
// The only semantic difference from the success file is that Balance is bound
// to policy_balance_aggregate_only.  Verus rejects the proof obligation in the
// Balance branch because the aggregate-only policy does not guarantee that a
// concrete overloaded/idle pair is repaired.

pub enum Event {
    Unblock(nat),
    Block(nat),
    BeginUpdate(nat),
    EndUpdate(nat),
    Balance(nat, nat, Observation),
}

pub open spec fn legal_event(pre: State, event: Event) -> bool {
    match event {
        Event::Unblock(cpu) => cpu_valid(pre, cpu),
        Event::Block(cpu) => cpu_valid(pre, cpu),
        Event::BeginUpdate(cpu) => cpu_valid(pre, cpu),
        Event::EndUpdate(cpu) => cpu_valid(pre, cpu),
        Event::Balance(source_cpu, target_cpu, obs) => {
            &&& valid_observation(pre, obs)
            &&& cpu_valid(pre, source_cpu)
            &&& cpu_valid(pre, target_cpu)
            &&& source_cpu != target_cpu
        },
    }
}

// The step relation is the only callback binding used by the proof.
//
// This is the broken binding: Balance uses the aggregate-only policy.  If that
// policy were adequate, the generic theorem below would verify just as the
// success theorem verifies in cfs_step_success.rs.
pub open spec fn step(pre: State, event: Event) -> State
    recommends
        legal_event(pre, event),
{
    match event {
        Event::Unblock(cpu) => model_unblock(pre, cpu),
        Event::Block(cpu) => model_block(pre, cpu),
        Event::BeginUpdate(cpu) => model_begin_update(pre, cpu),
        Event::EndUpdate(cpu) => model_end_update(pre, cpu),
        Event::Balance(source_cpu, target_cpu, obs) =>
            policy_balance_aggregate_only(pre, obs, source_cpu, target_cpu),
    }
}

pub open spec fn scheduler_invariant(s: State) -> bool {
    valid(s)
}

// Same style of repair obligation as the success file.
//
// It says that if the Balance event is handed one concrete source/target pair
// that CWC requires repairing, and no other overload witness exists, the post
// state must satisfy paper_gcwc.  The aggregate-only policy is supposed to prove
// this obligation if it is correct.
pub open spec fn single_pair_repair_obligation(
    s: State,
    obs: Observation,
    source_cpu: nat,
    target_cpu: nat,
) -> bool {
    &&& valid_observation(s, obs)
    &&& cpu_valid(s, source_cpu)
    &&& cpu_valid(s, target_cpu)
    &&& source_cpu != target_cpu
    &&& s.local[source_cpu as int] == 1
    &&& concurrent_overloaded(s, source_cpu)
    &&& concurrent_idle(s, target_cpu)
    &&& forall|cpu: nat| cpu < s.cpus && cpu != source_cpu ==> !concurrent_overloaded(s, cpu)
}

pub open spec fn event_cwc_obligation(pre: State, event: Event, post: State) -> bool {
    match event {
        Event::Balance(source_cpu, target_cpu, obs) => {
            single_pair_repair_obligation(pre, obs, source_cpu, target_cpu) ==> paper_gcwc(post)
        },
        _ => true,
    }
}

proof fn lemma_unblock_preserves_valid(pre: State, cpu: nat)
    requires
        cpu_valid(pre, cpu),
    ensures
        valid(model_unblock(pre, cpu)),
{
}

proof fn lemma_block_preserves_valid(pre: State, cpu: nat)
    requires
        cpu_valid(pre, cpu),
    ensures
        valid(model_block(pre, cpu)),
{
}

proof fn lemma_begin_update_preserves_valid(pre: State, cpu: nat)
    requires
        cpu_valid(pre, cpu),
    ensures
        valid(model_begin_update(pre, cpu)),
{
}

proof fn lemma_end_update_preserves_valid(pre: State, cpu: nat)
    requires
        cpu_valid(pre, cpu),
    ensures
        valid(model_end_update(pre, cpu)),
{
}

proof fn lemma_balance_preserves_valid(pre: State, obs: Observation, source_cpu: nat, target_cpu: nat)
    requires
        valid_observation(pre, obs),
        cpu_valid(pre, source_cpu),
        cpu_valid(pre, target_cpu),
        source_cpu != target_cpu,
    ensures
        valid(policy_balance_aggregate_only(pre, obs, source_cpu, target_cpu)),
{
    if obs.domain_load[pre.cpu_domain[source_cpu as int] as int]
        > obs.domain_load[pre.cpu_domain[target_cpu as int] as int]
        && overloaded(pre, source_cpu)
        && idle(pre, target_cpu)
        && pre.local[source_cpu as int] > 0
    {
    }
}

// Intended failure: this is the same generic one-step theorem that the fixed
// policy proves in cfs_step_success.rs.
//
// The theorem's postcondition is the important assertion:
//
//   event_cwc_obligation(pre, event, step(pre, event))
//
// For a Balance event under the repair precondition, that obligation reduces to
// `paper_gcwc(step(pre, event))`.  The aggregate-only policy cannot establish
// that postcondition for arbitrary legal Balance events, so Verus rejects this
// theorem at the postcondition.
pub proof fn step_preserves_invariant_and_event_cwc(pre: State, event: Event)
    requires
        scheduler_invariant(pre),
        legal_event(pre, event),
    ensures
        scheduler_invariant(step(pre, event)),
        event_cwc_obligation(pre, event, step(pre, event)),
{
    match event {
        Event::Unblock(cpu) => {
            lemma_unblock_preserves_valid(pre, cpu);
        },
        Event::Block(cpu) => {
            lemma_block_preserves_valid(pre, cpu);
        },
        Event::BeginUpdate(cpu) => {
            lemma_begin_update_preserves_valid(pre, cpu);
        },
        Event::EndUpdate(cpu) => {
            lemma_end_update_preserves_valid(pre, cpu);
        },
        Event::Balance(source_cpu, target_cpu, obs) => {
            lemma_balance_preserves_valid(pre, obs, source_cpu, target_cpu);
        },
    }
}

} // verus!

fn main() {}
