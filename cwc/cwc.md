# Concurrent Work Conservation for a CFS-Inspired Scheduler

This directory is a small Verus proof artifact for illustrating concurrent
work conservation (CWC) on a sched-ext-style scheduler model inspired by
CFS-style aggregate load balancing.

The Rust files are the main documentation.  Comments live next to the
definitions, callbacks, lemmas, and final assertions they explain, so changes to
the model and explanation can be reviewed together.

The main working example is now the CFS-inspired aggregate-load balancer in
the root files.  Older standalone examples live under `misc/`.

Read in this order:

1. `common.rs`: shared state, topology, CWC predicates, and honest kfunc specs.
2. `cfs_policy.rs`: the canonical CFS-inspired policy implementation model,
   including the aggregate-only policy and the repaired policy.
3. `cfs_step_broken_generic.rs`: the clean plug-the-policy-into-step-semantics
   failure.  It has no concrete topology witness and fails inside the generic
   one-step theorem.
4. `cfs_step_success.rs`: the step-semantics proof that binds Balance to the
   repaired policy and verifies the trace-level CWC obligations.
5. `cfs_step_broken.rs`: a diagnostic failure bound to the
   aggregate-only policy; Verus rejects the final CWC assertion.
6. `cfs_step_broken_stale_summary.rs`: a more contrived batching bug where the
   policy repairs one pair but skips the second pair using a stale aggregate
   summary.
7. `run.sh`: the wrapper that checks the canonical success/failure pair.

The `misc/` directory contains earlier standalone examples and counterexamples:

- `misc/success.rs`
- `misc/broken_scenario.rs`
- `misc/broken_generic.rs`
- `misc/broken_aggregate_load.rs`
- `misc/success_aggregate_load.rs`

Run from the repository root:

```sh
./cwc/run.sh
```

Expected result:

- `cfs_policy.rs` verifies as the isolated implementation model.
- `cfs_step_broken_generic.rs` fails at the generic one-step theorem's CWC
  postcondition.
- `cfs_step_success.rs` verifies.
- `cfs_step_broken.rs` fails at its final CWC assertion.
- `cfs_step_broken_stale_summary.rs` fails at its final CWC assertion.

The broken cases are intentionally scheduler-code mistakes, not dishonest kfunc
specifications.  The helper specs stay honest; the rejected assertions come from
policy logic that is too weak for CWC.  Additional older examples are kept in
`misc/` for reference, but the root proof now focuses on the canonical
CFS-inspired step-semantics model.
