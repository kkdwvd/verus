#!/usr/bin/env bash
set -euo pipefail

ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
VERUS="${VERUS:-$ROOT/source/target-verus/release/verus}"
TMPDIR="$(mktemp -d)"
trap 'rm -rf "$TMPDIR"' EXIT

if [[ ! -x "$VERUS" ]]; then
  echo "error: Verus binary not found or not executable: $VERUS" >&2
  echo "set VERUS=/path/to/verus or build source/target-verus/release/verus" >&2
  exit 1
fi

echo "== cfs_policy.rs should verify =="
(
  cd "$TMPDIR"
  "$VERUS" "$ROOT/cwc/cfs_policy.rs" --triggers-mode silent
)

echo
echo "== cfs_step_broken_generic.rs should fail =="
set +e
GENERIC_OUTPUT="$(cd "$TMPDIR" && "$VERUS" "$ROOT/cwc/cfs_step_broken_generic.rs" --triggers-mode silent 2>&1)"
GENERIC_STATUS=$?
set -e

printf '%s\n' "$GENERIC_OUTPUT"

if [[ $GENERIC_STATUS -eq 0 ]]; then
  echo "error: cfs_step_broken_generic.rs unexpectedly verified" >&2
  exit 1
fi

if ! grep -q "postcondition not satisfied" <<<"$GENERIC_OUTPUT"; then
  echo "error: cfs_step_broken_generic.rs failed, but not at the expected generic step postcondition" >&2
  exit 1
fi

echo
echo "== cfs_step_success.rs should verify =="
(
  cd "$TMPDIR"
  "$VERUS" "$ROOT/cwc/cfs_step_success.rs" --triggers-mode silent
)

echo
echo "== cfs_step_broken.rs should fail =="
set +e
BROKEN_OUTPUT="$(cd "$TMPDIR" && "$VERUS" "$ROOT/cwc/cfs_step_broken.rs" --triggers-mode silent 2>&1)"
BROKEN_STATUS=$?
set -e

printf '%s\n' "$BROKEN_OUTPUT"

if [[ $BROKEN_STATUS -eq 0 ]]; then
  echo "error: cfs_step_broken.rs unexpectedly verified" >&2
  exit 1
fi

if ! grep -q "assertion failed" <<<"$BROKEN_OUTPUT"; then
  echo "error: cfs_step_broken.rs failed, but not at the expected CWC assertion" >&2
  exit 1
fi

echo
echo "== cfs_step_broken_stale_summary.rs should fail =="
set +e
STALE_OUTPUT="$(cd "$TMPDIR" && "$VERUS" "$ROOT/cwc/cfs_step_broken_stale_summary.rs" --triggers-mode silent 2>&1)"
STALE_STATUS=$?
set -e

printf '%s\n' "$STALE_OUTPUT"

if [[ $STALE_STATUS -eq 0 ]]; then
  echo "error: cfs_step_broken_stale_summary.rs unexpectedly verified" >&2
  exit 1
fi

if ! grep -q "assertion failed" <<<"$STALE_OUTPUT"; then
  echo "error: cfs_step_broken_stale_summary.rs failed, but not at the expected CWC assertion" >&2
  exit 1
fi

echo
echo "ok: success verifies and broken policy is rejected"
