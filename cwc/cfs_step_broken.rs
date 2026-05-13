use vstd::prelude::*;

mod cfs_policy;
use cfs_policy::*;

verus! {

// Failing step-semantics proof for the canonical CFS-inspired policy.
//
// This file has the same proof shape as cfs_step_success.rs, but the Balance
// event is wired to `policy_balance_aggregate_only`.  That policy has a real
// move path, but a coarse aggregate domain-load comparison can veto the move
// even when the concrete source/target CPUs form a CWC witness pair.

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

// Same event binding point as the success file, but with the broken Balance
// implementation.  This is the only semantic policy difference.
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

// The same CWC obligation as the success proof, with one extra fact: the
// aggregate observation suppresses the broken policy's move branch.
pub open spec fn aggregate_veto_repair_obligation(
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
    &&& obs.domain_load[s.cpu_domain[source_cpu as int] as int]
        <= obs.domain_load[s.cpu_domain[target_cpu as int] as int]
}

pub open spec fn event_cwc_obligation(pre: State, event: Event, post: State) -> bool {
    match event {
        Event::Balance(source_cpu, target_cpu, obs) => {
            aggregate_veto_repair_obligation(pre, obs, source_cpu, target_cpu) ==> paper_gcwc(post)
        },
        _ => true,
    }
}

// The aggregate-only policy skips the move when the source domain is not
// observed as strictly heavier than the target domain.  The concrete per-CPU CWC
// witnesses remain unchanged.
proof fn lemma_aggregate_veto_makes_balance_identity(
    pre: State,
    obs: Observation,
    source_cpu: nat,
    target_cpu: nat,
)
    requires
        aggregate_veto_repair_obligation(pre, obs, source_cpu, target_cpu),
    ensures
        step(pre, Event::Balance(source_cpu, target_cpu, obs)) == pre,
{
    let source_domain = pre.cpu_domain[source_cpu as int];
    let target_domain = pre.cpu_domain[target_cpu as int];
    assert(obs.domain_load[source_domain as int] <= obs.domain_load[target_domain as int]);
    assert(!(obs.domain_load[source_domain as int] > obs.domain_load[target_domain as int]));
    assert(policy_balance_aggregate_only(pre, obs, source_cpu, target_cpu) == pre);
}

// One overloaded source CPU and one idle target CPU are enough to refute
// paper_gcwc.  The proof does not rely on a hand-built event trace; the
// precondition is an abstract class of states that the policy must handle.
proof fn lemma_aggregate_veto_refutes_gcwc(
    s: State,
    obs: Observation,
    source_cpu: nat,
    target_cpu: nat,
)
    requires
        aggregate_veto_repair_obligation(s, obs, source_cpu, target_cpu),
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

// A concrete 4+4 topology witness showing that the generic precondition is not
// vacuous.  CPU 0 has one running task plus one local queued task, CPU 4 is idle,
// and the observed domain loads are equal, so the aggregate-only policy refuses
// to move work.
pub open spec fn aggregate_veto_witness_state() -> State {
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

pub open spec fn aggregate_veto_observation() -> Observation {
    Observation {
        domain_load: seq![2nat, 2nat],
    }
}

proof fn lemma_aggregate_veto_precondition_is_satisfiable()
    ensures
        aggregate_veto_repair_obligation(
            aggregate_veto_witness_state(),
            aggregate_veto_observation(),
            0nat,
            4nat,
        ),
{
    let s = aggregate_veto_witness_state();
    let obs = aggregate_veto_observation();
    assert(valid(s));
    assert(valid_observation(s, obs));
    assert(cpu_valid(s, 0nat));
    assert(cpu_valid(s, 4nat));
    assert(s.local[0] == 1);
    assert(s.running[0]);
    assert(runnable_on_cpu(s, 0nat) == 2);
    assert(concurrent_overloaded(s, 0nat));
    assert(s.local[4] == 0);
    assert(!s.running[4]);
    assert(runnable_on_cpu(s, 4nat) == 0);
    assert(concurrent_idle(s, 4nat));
    assert(obs.domain_load[s.cpu_domain[0] as int] == 2);
    assert(obs.domain_load[s.cpu_domain[4] as int] == 2);

    assert forall|cpu: nat| cpu < s.cpus && cpu != 0nat implies !concurrent_overloaded(s, cpu) by {
        if cpu == 5nat {
            assert(runnable_on_cpu(s, cpu) == 1);
        } else {
            assert(runnable_on_cpu(s, cpu) == 0);
        }
    }
}

// Intended failure: this is the one-step obligation the success file proves for
// the fixed policy.  With the aggregate-only policy, the Balance step is the
// identity under the aggregate veto, so the overloaded and idle witnesses remain
// and the CWC obligation cannot be discharged.
proof fn attempted_step_cwc_for_aggregate_only_policy(
    pre: State,
    obs: Observation,
    source_cpu: nat,
    target_cpu: nat,
)
    requires
        aggregate_veto_repair_obligation(pre, obs, source_cpu, target_cpu),
    ensures
        event_cwc_obligation(
            pre,
            Event::Balance(source_cpu, target_cpu, obs),
            step(pre, Event::Balance(source_cpu, target_cpu, obs)),
        ),
{
    lemma_aggregate_veto_makes_balance_identity(pre, obs, source_cpu, target_cpu);
    lemma_aggregate_veto_refutes_gcwc(pre, obs, source_cpu, target_cpu);

    assert(event_cwc_obligation(
        pre,
        Event::Balance(source_cpu, target_cpu, obs),
        step(pre, Event::Balance(source_cpu, target_cpu, obs)),
    ));
}

} // verus!

fn main() {}
