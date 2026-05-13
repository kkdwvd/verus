use vstd::prelude::*;

verus! {

// Shared proof model for the CWC examples.
//
// This file is intentionally policy-neutral.  It defines the machine state,
// the CWC predicates, basic topology predicates, and the honest kernel-helper
// contracts.  The step-semantics proof and the examples under misc/ import this
// module and differ in scheduler policy, not in the meaning of the state or
// helpers.

pub struct State {
    pub cpus: nat,
    pub domains: nat,
    // Explicit topology: cpu_domain[cpu] is the NUMA/cache domain containing
    // that CPU.  The examples instantiate this as a 4+4 split, but the common
    // predicates only require a valid mapping.
    pub cpu_domain: Seq<nat>,
    pub dsq_created: bool,
    // One shared DSQ per domain.  This lets the examples model a CFS-like
    // locality policy that can strand work in one domain while another is idle.
    pub domain_shared: Seq<nat>,
    // Number of runnable tasks already handed to each CPU's local DSQ.
    pub local: Seq<nat>,
    // Whether each CPU is currently running a task.
    pub running: Seq<bool>,
    // Ipanema-style ghost marks used to explain away apparent CWC violations
    // caused by concurrent block/unblock/update fragments.
    pub blocked: Seq<bool>,
    pub unblocked: Seq<bool>,
    pub synced: Seq<bool>,
}

// Basic well-formedness for the topology map.
//
// This is the minimum required before indexing cpu_domain.  It says every CPU
// has exactly one domain and every mapped domain number is in range.  Nothing
// here says whether a scheduler is good; it is just the machine description.
pub open spec fn valid_topology(s: State) -> bool {
    &&& s.cpus > 0
    &&& s.domains > 0
    &&& s.cpu_domain.len() == s.cpus
    &&& forall|cpu: nat| cpu < s.cpus ==> s.cpu_domain[cpu as int] < s.domains
}

// Full well-formedness for all per-domain and per-CPU vectors.
//
// The proof model represents scheduler state with parallel sequences.  `valid`
// is the guard that makes every later `s.local[cpu]`, `s.running[cpu]`, or
// `s.domain_shared[domain]` access meaningful.
pub open spec fn valid(s: State) -> bool {
    &&& valid_topology(s)
    &&& s.domain_shared.len() == s.domains
    &&& s.local.len() == s.cpus
    &&& s.running.len() == s.cpus
    &&& s.blocked.len() == s.cpus
    &&& s.unblocked.len() == s.cpus
    &&& s.synced.len() == s.cpus
}

// Most callbacks preserve topology.  This predicate lets the examples state
// that fact without repeating field equalities everywhere.
pub open spec fn same_topology(pre: State, post: State) -> bool {
    &&& post.cpus == pre.cpus
    &&& post.domains == pre.domains
    &&& post.cpu_domain =~= pre.cpu_domain
}

pub open spec fn cpu_valid(s: State, cpu: nat) -> bool {
    valid(s) && cpu < s.cpus
}

pub open spec fn domain_valid(s: State, domain: nat) -> bool {
    valid(s) && domain < s.domains
}

pub open spec fn cpu_in_domain(s: State, cpu: nat, domain: nat) -> bool
    recommends
        cpu_valid(s, cpu),
        domain_valid(s, domain),
{
    s.cpu_domain[cpu as int] == domain
}

// A CPU list is valid if every element names an existing CPU.
//
// The recursive dispatch combinators consume a sequence of CPU IDs.  This
// predicate is the precondition that lets each recursive step safely dispatch
// the head CPU.
pub open spec fn cpu_seq_valid(s: State, cpus: Seq<nat>) -> bool {
    forall|i: int| 0 <= i < cpus.len() ==> cpus[i] < s.cpus
}

// A CPU list is in one domain if every CPU in it maps to that domain.
//
// The broken and success scenarios both dispatch CPUs 4-7, all of which are in
// domain 1.  The proofs are written against this generic predicate rather than
// against those concrete CPU numbers.
pub open spec fn cpu_seq_in_domain(s: State, cpus: Seq<nat>, domain: nat) -> bool
    recommends
        valid(s),
        domain < s.domains,
{
    forall|i: int| 0 <= i < cpus.len() ==> s.cpu_domain[cpus[i] as int] == domain
}

// Global existence of work in any domain-local shared DSQ.
//
// This is intentionally existential: a single non-empty domain queue is enough
// to make global work conservation relevant.
pub open spec fn has_shared_work(s: State) -> bool {
    exists|domain: nat| domain < s.domains && s.domain_shared[domain as int] > 0
}

// Per-CPU runnable count for the simplified CWC model.
//
// We count a CPU as having work if it is already running a task or has a task in
// its local DSQ.  Shared queues are checked separately by `has_shared_work`.
pub open spec fn runnable_on_cpu(s: State, cpu: nat) -> nat
    recommends
        cpu_valid(s, cpu),
{
    s.local[cpu as int] + if s.running[cpu as int] {
        1nat
    } else {
        0nat
    }
}

pub open spec fn idle(s: State, cpu: nat) -> bool
    recommends
        cpu_valid(s, cpu),
{
    runnable_on_cpu(s, cpu) == 0
}

pub open spec fn overloaded(s: State, cpu: nat) -> bool
    recommends
        cpu_valid(s, cpu),
{
    runnable_on_cpu(s, cpu) > 1
}

// Ipanema's exception-aware overload predicate.
//
// If a concurrent unblock placed work on this CPU, the resulting overload is
// not considered evidence against the event being verified.
pub open spec fn concurrent_overloaded(s: State, cpu: nat) -> bool
    recommends
        cpu_valid(s, cpu),
{
    overloaded(s, cpu) && !s.unblocked[cpu as int]
}

// Ipanema's exception-aware idle predicate.
//
// A CPU is only a useful idle witness if it is actually idle, no concurrent
// block explains the idleness, and the CPU is synchronized rather than midway
// through a scheduler update fragment.
pub open spec fn concurrent_idle(s: State, cpu: nat) -> bool
    recommends
        cpu_valid(s, cpu),
{
    idle(s, cpu) && !s.blocked[cpu as int] && s.synced[cpu as int]
}

// Paper-style global CWC over per-CPU overload.  The domain-queue examples
// mostly use domain_shared_cwc below because their backlog is queue-local.
pub open spec fn paper_gcwc(s: State) -> bool {
    (exists|cpu: nat| cpu < s.cpus && concurrent_overloaded(s, cpu)) ==>
        (forall|cpu: nat| cpu < s.cpus ==> !concurrent_idle(s, cpu))
}

// Domain-queue CWC: if any domain-local shared queue still has runnable work,
// then no non-excepted CPU may remain idle.
//
// This is the property the examples ultimately assert.  It is deliberately
// stronger than "each domain services its own queue": it says global runnable
// work should be able to reach globally idle CPUs unless an Ipanema exception
// explains why not.
pub open spec fn domain_shared_cwc(s: State) -> bool {
    valid(s) ==> (has_shared_work(s) ==> forall|cpu: nat| cpu < s.cpus ==> !concurrent_idle(s, cpu))
}

// --------------------------------------------------------------------------
// Honest sched-ext kfunc contracts.
// --------------------------------------------------------------------------

// Insert one runnable task into the specified domain DSQ.
//
// This is a trusted kernel-helper contract.  It does not try to prove anything
// about Linux internals; it states the abstract effect the scheduler proof is
// allowed to rely on.
pub open spec fn kfunc_dsq_insert_domain(pre: State, domain: nat) -> State
    recommends
        domain_valid(pre, domain),
{
    State {
        domain_shared: pre.domain_shared.update(
            domain as int,
            pre.domain_shared[domain as int] + 1,
        ),
        ..pre
    }
}

// Move one runnable task from a domain DSQ to a CPU-local DSQ.
//
// This is the other key trusted helper.  It consumes exactly one task from the
// selected domain queue and makes that task locally runnable on the selected
// CPU.  The helper is honest: if the scheduler asks to move from the wrong
// domain, the helper faithfully does that wrong-domain operation.
pub open spec fn kfunc_dsq_move_domain_to_local(pre: State, domain: nat, cpu: nat) -> State
    recommends
        cpu_valid(pre, cpu),
        domain_valid(pre, domain),
        pre.domain_shared[domain as int] > 0,
{
    State {
        domain_shared: pre.domain_shared.update(
            domain as int,
            (pre.domain_shared[domain as int] - 1) as nat,
        ),
        local: pre.local.update(cpu as int, pre.local[cpu as int] + 1),
        ..pre
    }
}

// Tail validity for CPU sequences.
//
// Recursive sequence proofs dispatch the head CPU and recurse on the tail.  SMT
// solvers do not automatically infer that a valid sequence has a valid tail, so
// this small lemma packages that fact once.
pub proof fn lemma_cpu_seq_valid_tail(s: State, cpus: Seq<nat>)
    requires
        cpu_seq_valid(s, cpus),
        cpus.len() > 0,
    ensures
        cpu_seq_valid(s, cpus.drop_first()),
{
    assert forall|i: int| 0 <= i < cpus.drop_first().len() implies cpus.drop_first()[i] < s.cpus by {
        assert(cpus.drop_first()[i] == cpus[i + 1]);
    }
}

// Domain-membership tail lemma for CPU sequences.
//
// Same idea as `lemma_cpu_seq_valid_tail`, but preserving the stronger fact
// that every CPU in the tail belongs to the same domain.  Both policy proofs
// use this when lifting one dispatch step to a list of dispatches.
pub proof fn lemma_cpu_seq_in_domain_tail(s: State, cpus: Seq<nat>, domain: nat)
    requires
        valid(s),
        domain < s.domains,
        cpu_seq_in_domain(s, cpus, domain),
        cpus.len() > 0,
    ensures
        cpu_seq_in_domain(s, cpus.drop_first(), domain),
{
    assert forall|i: int| 0 <= i < cpus.drop_first().len() implies s.cpu_domain[cpus.drop_first()[i] as int] == domain by {
        assert(cpus.drop_first()[i] == cpus[i + 1]);
    }
}

// This concrete topology is shared by the examples.  The proofs above are not
// tied to it; it is just the 8-CPU 4+4 NUMA case used in the exposition.
//
// A reader can change this topology and the CPU list below together, then see
// which proof preconditions still hold.  The generic lemmas are written over
// `cpu_seq_valid` and `cpu_seq_in_domain`, not over hard-coded CPU IDs.
pub open spec fn domain1_cpus() -> Seq<nat> {
    seq![4nat, 5nat, 6nat, 7nat]
}

pub open spec fn eight_cpu_numa_initial(domain0_busy: bool) -> State {
    State {
        cpus: 8nat,
        domains: 2nat,
        cpu_domain: seq![0nat, 0nat, 0nat, 0nat, 1nat, 1nat, 1nat, 1nat],
        dsq_created: true,
        domain_shared: seq![0nat, 0nat],
        local: seq![0nat, 0nat, 0nat, 0nat, 0nat, 0nat, 0nat, 0nat],
        running: if domain0_busy {
            seq![true, true, true, true, false, false, false, false]
        } else {
            seq![false, false, false, false, false, false, false, false]
        },
        blocked: seq![false, false, false, false, false, false, false, false],
        unblocked: seq![false, false, false, false, false, false, false, false],
        synced: seq![true, true, true, true, true, true, true, true],
    }
}

} // verus!
