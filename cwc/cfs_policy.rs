use vstd::prelude::*;

#[path = "common.rs"]
pub mod common;
pub use common::*;

verus! {

// Canonical CFS-inspired policy model.
//
// This file is intentionally implementation-shaped: it contains the transition
// fragments and policy callbacks that a scheduler would execute.  The proof
// files import these definitions and decide which callback is bound to the
// Balance event in the step semantics.
//
// The point of isolating this file is reviewability.  A reader can inspect the
// policy choices here without reading the proof machinery, then check the proof
// files to see whether those choices satisfy the CWC obligations.

pub struct Observation {
    // Domain-level load summaries visible to the policy.  They model the cheap,
    // coarse observations used by CFS-style balancing.  They are not assumed to
    // imply precise per-CPU facts.
    pub domain_load: Seq<nat>,
}

pub open spec fn valid_observation(s: State, obs: Observation) -> bool {
    valid(s) && obs.domain_load.len() == s.domains
}

// A runnable task becomes queued on one CPU.
//
// This is the abstract effect of wakeup/new-runnable handling for the step
// semantics.  The `unblocked` mark records that this event can explain a later
// overload on the same CPU, so that CPU is not automatically a CWC witness
// against some overlapping event.
pub open spec fn model_unblock(pre: State, cpu: nat) -> State
    recommends
        cpu_valid(pre, cpu),
{
    State {
        local: pre.local.update(cpu as int, pre.local[cpu as int] + 1),
        unblocked: pre.unblocked.update(cpu as int, true),
        ..pre
    }
}

// A running task blocks or exits.
//
// The `blocked` mark records that this event can explain a later idle CPU.  CWC
// should not blame a separate overlapping balance event for idleness introduced
// by this transition.
pub open spec fn model_block(pre: State, cpu: nat) -> State
    recommends
        cpu_valid(pre, cpu),
{
    State {
        running: pre.running.update(cpu as int, false),
        blocked: pre.blocked.update(cpu as int, true),
        ..pre
    }
}

// Enter and leave a scheduler update fragment.
//
// A CPU whose scheduler state is not synchronized is not a stable idle witness.
// These two transitions make that synchronization boundary explicit in the step
// semantics.
pub open spec fn model_begin_update(pre: State, cpu: nat) -> State
    recommends
        cpu_valid(pre, cpu),
{
    State {
        synced: pre.synced.update(cpu as int, false),
        ..pre
    }
}

pub open spec fn model_end_update(pre: State, cpu: nat) -> State
    recommends
        cpu_valid(pre, cpu),
{
    State {
        synced: pre.synced.update(cpu as int, true),
        ..pre
    }
}

// Honest helper used by the balance policies.
//
// If called, it moves exactly one queued runnable task from source_cpu to
// target_cpu.  The helper is not where the bug lives: the broken policy fails
// because it sometimes chooses not to call this helper.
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

// Broken policy: aggregate-load-only balancing.
//
// This policy has a real cross-CPU move path, but the aggregate domain-load
// comparison is allowed to veto the move.  If the observed destination domain
// looks at least as loaded as the source domain, the policy returns without
// checking whether source_cpu and target_cpu are a concrete CWC witness pair.
pub open spec fn policy_balance_aggregate_only(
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
        kfunc_move_local_to_local(pre, source_cpu, target_cpu)
    } else {
        pre
    }
}

// Fixed policy: aggregate fast path plus per-CPU CWC repair.
//
// The first branch keeps the cheap CFS-style heuristic.  The second branch is
// the repair: a concrete overloaded source CPU and idle target CPU are enough to
// move work even when the aggregate domain summaries are equal, stale, or too
// coarse to reveal the imbalance.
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
        kfunc_move_local_to_local(pre, source_cpu, target_cpu)
    } else if overloaded(pre, source_cpu)
        && idle(pre, target_cpu)
        && pre.local[source_cpu as int] > 0
    {
        kfunc_move_local_to_local(pre, source_cpu, target_cpu)
    } else {
        pre
    }
}

// More contrived broken policy: partial repair with a stale aggregate gate.
//
// This models a batching mistake.  The policy repairs the first concrete
// overloaded/idle pair using per-CPU evidence, then decides whether to repair a
// second pair using the original aggregate observation.  If that observation is
// stale or too coarse, the second repair can be skipped even though the second
// source/target CPUs are still a concrete CWC witness pair after the first move.
//
// This is different from policy_balance_aggregate_only: the helper is called,
// useful work is moved, and the remaining violation comes from the bookkeeping
// used to decide whether the balancing pass is complete.
pub open spec fn policy_balance_two_pairs_stale_summary(
    pre: State,
    obs: Observation,
    first_source: nat,
    first_target: nat,
    second_source: nat,
    second_target: nat,
) -> State
    recommends
        valid_observation(pre, obs),
        cpu_valid(pre, first_source),
        cpu_valid(pre, first_target),
        cpu_valid(pre, second_source),
        cpu_valid(pre, second_target),
        first_source != first_target,
        second_source != second_target,
{
    let after_first = if overloaded(pre, first_source)
        && idle(pre, first_target)
        && pre.local[first_source as int] > 0
    {
        kfunc_move_local_to_local(pre, first_source, first_target)
    } else {
        pre
    };
    let source_domain = after_first.cpu_domain[second_source as int];
    let target_domain = after_first.cpu_domain[second_target as int];
    if obs.domain_load[source_domain as int] > obs.domain_load[target_domain as int]
        && overloaded(after_first, second_source)
        && idle(after_first, second_target)
        && after_first.local[second_source as int] > 0
    {
        kfunc_move_local_to_local(after_first, second_source, second_target)
    } else {
        after_first
    }
}

} // verus!

fn main() {}
