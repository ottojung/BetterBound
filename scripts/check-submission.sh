#!/usr/bin/env bash
# Check one submission locally, the way CI does: compile it and write its text
# form (the Compile job), then check that text with the trusted checker (the Check job). Prints the
# verdict JSON. Set EXPORT_OUT to keep the text form.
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
lake env .lake/build/bin/bb-export "$out/Submission.olean" "$out/submission.json" >&2
[ -n "${EXPORT_OUT:-}" ] && cp "$out/submission.json" "$EXPORT_OUT"
lake env .lake/build/bin/bb-check "$problem" "$out/submission.json" "${@:3}"
