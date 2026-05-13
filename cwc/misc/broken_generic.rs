use vstd::prelude::*;

#[path = "../common.rs"]
mod common;
use common::*;

verus! {

// This file presents the broken policy as a generic preservation problem rather
// than as a concrete event trace.
//
// The question is: can a locality-only dispatch callback prove absence of a CWC
// violation for every state that may arise on a topology?  The answer is no.
// We characterize the bad shape abstractly:
//
//   - some source domain has queued work,
//   - another domain has no local domain-queue work,
//   - a synchronized CPU in that empty domain is idle, and
//   - dispatch is attempted on CPUs from that empty domain.
//
// No exact number of wakeups or hand-written CPU-by-CPU event scenario is part
// of the main proof.  The topology and state must satisfy the preconditions,
// but the preservation lemmas are quantified over any such state.

pub open spec fn policy_dispatch(pre: State, cpu: nat, _fallback_domain: nat) -> State
    recommends
        cpu_valid(pre, cpu),
{
    let local_domain = pre.cpu_domain[cpu as int];
    if pre.domain_shared[local_domain as int] > 0 {
        // Locality-preserving fast path.  This is useful when the CPU's own
        // domain has work, but it does not help an idle CPU in another empty
        // domain.
        kfunc_dsq_move_domain_to_local(pre, local_domain, cpu)
    } else {
        // The missing fallback is the entire scheduler mistake: the callback
        // leaves the CPU idle even if _fallback_domain has runnable work.
        pre
    }
}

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

// The core bad shape, independent of any particular trace.
//
// A state with this predicate already contains enough evidence to refute the
// domain-queue CWC property: source_domain still has runnable shared work, while
// witness is a non-excepted idle CPU in idle_domain.
pub open spec fn stranded_work_with_idle_witness(
    s: State,
    source_domain: nat,
    idle_domain: nat,
    witness: nat,
) -> bool {
    &&& valid(s)
    &&& domain_valid(s, source_domain)
    &&& domain_valid(s, idle_domain)
    &&& cpu_valid(s, witness)
    &&& cpu_in_domain(s, witness, idle_domain)
    &&& s.domain_shared[source_domain as int] > 0
    &&& s.domain_shared[idle_domain as int] == 0
    &&& concurrent_idle(s, witness)
}

// The dispatch opportunities we are analyzing.
//
// This says only that each dispatch target is a valid CPU in the empty domain.
// The sequence may have any length, and the proof below does not depend on
// concrete CPU IDs.
pub open spec fn dispatch_targets_in_domain(s: State, cpus: Seq<nat>, domain: nat) -> bool
    recommends
        valid(s),
        domain < s.domains,
{
    cpu_seq_valid(s, cpus) && cpu_seq_in_domain(s, cpus, domain)
}

// One dispatch step from an empty domain preserves the bad shape.
//
// Because the target CPU belongs to idle_domain and that domain queue is empty,
// policy_dispatch takes the identity branch.  The source-domain queue and idle
// witness therefore survive unchanged.
proof fn lemma_empty_domain_dispatch_preserves_stranded_work(
    pre: State,
    cpu: nat,
    source_domain: nat,
    idle_domain: nat,
    witness: nat,
)
    requires
        stranded_work_with_idle_witness(pre, source_domain, idle_domain, witness),
        cpu_valid(pre, cpu),
        cpu_in_domain(pre, cpu, idle_domain),
    ensures
        stranded_work_with_idle_witness(
            policy_dispatch(pre, cpu, source_domain),
            source_domain,
            idle_domain,
            witness,
        ),
{
    assert(pre.cpu_domain[cpu as int] == idle_domain);
    assert(pre.domain_shared[idle_domain as int] == 0);
    assert(policy_dispatch(pre, cpu, source_domain) == pre);
}

// The same preservation fact lifted over any sequence of dispatch targets.
//
// This is the proof obligation one wants for absence checking: it is not about
// CPUs 4, 5, 6, and 7 specifically.  It says that once the locality-only policy
// is in the bad shape, repeatedly dispatching CPUs from the empty domain cannot
// repair the violation.
proof fn lemma_empty_domain_dispatch_seq_preserves_stranded_work(
    pre: State,
    cpus: Seq<nat>,
    source_domain: nat,
    idle_domain: nat,
    witness: nat,
)
    requires
        stranded_work_with_idle_witness(pre, source_domain, idle_domain, witness),
        dispatch_targets_in_domain(pre, cpus, idle_domain),
    ensures
        stranded_work_with_idle_witness(
            policy_dispatch_cpu_seq(pre, cpus, source_domain),
            source_domain,
            idle_domain,
            witness,
        ),
    decreases cpus.len(),
{
    if cpus.len() == 0 {
        // No dispatches means the abstract bad shape is unchanged.
    } else {
        // Dispatch the head target.  The one-step lemma proves the bad shape is
        // preserved, and the common tail lemmas re-establish the generic CPU
        // sequence preconditions for the recursive call.
        assert(cpus[0] < pre.cpus);
        assert(pre.cpu_domain[cpus[0] as int] == idle_domain);
        lemma_empty_domain_dispatch_preserves_stranded_work(
            pre,
            cpus[0],
            source_domain,
            idle_domain,
            witness,
        );
        let after_one = policy_dispatch(pre, cpus[0], source_domain);
        lemma_cpu_seq_valid_tail(pre, cpus);
        lemma_cpu_seq_in_domain_tail(pre, cpus, idle_domain);
        assert(cpu_seq_valid(after_one, cpus.drop_first()));
        assert(cpu_seq_in_domain(after_one, cpus.drop_first(), idle_domain));
        assert(dispatch_targets_in_domain(after_one, cpus.drop_first(), idle_domain));
        lemma_empty_domain_dispatch_seq_preserves_stranded_work(
            after_one,
            cpus.drop_first(),
            source_domain,
            idle_domain,
            witness,
        );
        assert(policy_dispatch_cpu_seq(pre, cpus, source_domain)
            == policy_dispatch_cpu_seq(after_one, cpus.drop_first(), source_domain));
    }
}

// A helper lemma that connects the abstract bad shape to the CWC predicate.
//
// One non-empty domain queue plus one non-excepted idle CPU is enough to refute
// domain_shared_cwc.  The witness CPU is explicit; no forall-over-every-CPU
// assertion is needed at the call site.
proof fn lemma_stranded_work_refutes_domain_shared_cwc(
    s: State,
    source_domain: nat,
    idle_domain: nat,
    witness: nat,
)
    requires
        stranded_work_with_idle_witness(s, source_domain, idle_domain, witness),
    ensures
        !domain_shared_cwc(s),
{
    assert(valid(s));
    assert(source_domain < s.domains);
    assert(s.domain_shared[source_domain as int] > 0);
    assert(has_shared_work(s)) by {
        assert(source_domain < s.domains && s.domain_shared[source_domain as int] > 0);
    }
    assert(witness < s.cpus);
    assert(concurrent_idle(s, witness));
    assert(exists|cpu: nat| cpu < s.cpus && concurrent_idle(s, cpu)) by {
        assert(witness < s.cpus && concurrent_idle(s, witness));
    }
    assert(!(forall|cpu: nat| cpu < s.cpus ==> !concurrent_idle(s, cpu)));
}

// This verified theorem is the useful diagnosis: for every state satisfying
// the abstract precondition, local-only dispatch preserves a CWC counterexample.
proof fn theorem_locality_only_dispatch_preserves_counterexample(
    pre: State,
    cpus: Seq<nat>,
    source_domain: nat,
    idle_domain: nat,
    witness: nat,
)
    requires
        stranded_work_with_idle_witness(pre, source_domain, idle_domain, witness),
        dispatch_targets_in_domain(pre, cpus, idle_domain),
    ensures
        !domain_shared_cwc(policy_dispatch_cpu_seq(pre, cpus, source_domain)),
{
    lemma_empty_domain_dispatch_seq_preserves_stranded_work(
        pre,
        cpus,
        source_domain,
        idle_domain,
        witness,
    );
    lemma_stranded_work_refutes_domain_shared_cwc(
        policy_dispatch_cpu_seq(pre, cpus, source_domain),
        source_domain,
        idle_domain,
        witness,
    );
}

// Intended failure: this is what an absence proof for the locality-only policy
// would need to establish.  The generic theorem above proves the opposite under
// satisfiable, topology-level preconditions, so Verus rejects the final assert.
proof fn attempted_generic_cwc_claim_for_locality_only_dispatch(
    pre: State,
    cpus: Seq<nat>,
    source_domain: nat,
    idle_domain: nat,
    witness: nat,
)
    requires
        stranded_work_with_idle_witness(pre, source_domain, idle_domain, witness),
        dispatch_targets_in_domain(pre, cpus, idle_domain),
    ensures
        domain_shared_cwc(policy_dispatch_cpu_seq(pre, cpus, source_domain)),
{
    theorem_locality_only_dispatch_preserves_counterexample(
        pre,
        cpus,
        source_domain,
        idle_domain,
        witness,
    );
    assert(domain_shared_cwc(policy_dispatch_cpu_seq(pre, cpus, source_domain)));
}

} // verus!

fn main() {}
