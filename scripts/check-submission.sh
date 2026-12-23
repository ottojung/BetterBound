#!/usr/bin/env bash
# Check one submission locally, the way CI does: compile it (job A), then check
# the compiled file with the trusted checker (job B). Prints the verdict JSON.
#
#   scripts/check-submission.sh PROBLEM-ID path/to/Submission.lean [BUDGET]
#
# BUDGET, in thousands of kernel heartbeats, replaces the problem's own budget;
# it is only for testing. Run from the repository root after `lake build`.
set -euo pipefail
problem="$1"
src="$2"
out="$(mktemp -d)"
trap 'rm -r -- "$out"' EXIT
lake env lean -o "$out/Submission.olean" "$src" >&2
lake env .lake/build/bin/bb-check "$problem" "$out/Submission.olean" "${@:3}"
