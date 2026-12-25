#!/usr/bin/env bash
# Check one submission locally, the way CI does. Prints the verdict JSON, and on the
# error output the agent and model the file names. Set EXPORT_OUT to keep the text form.
#
#   scripts/check-submission.sh PROBLEM-ID path/to/Submission.lean [BUDGET]
#   scripts/check-submission.sh PROBLEM-ID path/to/Submission.scm
#
# A Lean file is compiled and written in its text form (the Compile job). For a
# Scheme program without a proof, bb-prove runs it on every input and writes that text
# form itself. Then the trusted checker checks the text (the Check job).
#
# BUDGET, in thousands of kernel heartbeats, replaces the problem's own budget;
# it is only for testing. Run from the repository root after `lake build`.
set -euo pipefail
problem="$1"
src="$2"
out="$(mktemp -d)"
trap 'rm -r -- "$out"' EXIT
# What the board will show beside the account; see scripts/made_with.py.
if command -v python3 > /dev/null; then python3 scripts/made_with.py "$src" >&2; fi
case "$src" in
  *.scm)
    code=0
    lake env .lake/build/bin/bb-prove "$problem" "$src" "$out/submission.json" || code=$?
    # 3 means that the program was turned away, and the verdict is already printed
    [ "$code" = 3 ] && exit 0
    [ "$code" = 0 ] || exit "$code" ;;
  *)
    lake env lean -o "$out/Submission.olean" "$src" >&2
    lake env .lake/build/bin/bb-export "$out/Submission.olean" "$out/submission.json" >&2 ;;
esac
[ -n "${EXPORT_OUT:-}" ] && cp "$out/submission.json" "$EXPORT_OUT"
lake env .lake/build/bin/bb-check "$problem" "$out/submission.json" "${@:3}"
