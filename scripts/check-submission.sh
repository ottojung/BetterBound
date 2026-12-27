#!/usr/bin/env bash
# Check a submission on this computer, the way GitHub's machines do. Prints the verdict as
# JSON, and on the error output the agent and model that the program names.
#
#   scripts/check-submission.sh PROBLEM FOLDER [BUDGET]
#
# FOLDER holds program.scm and proof.lean. On a problem whose every input can be run it can
# hold program.scm alone: try-program.mjs runs it and writes the proof, as submit.sh does.
#
# BUDGET, in thousands of kernel heartbeats, replaces the problem's own budget, and
# EXPORT_OUT names a file to keep the proof's text form in. Both are only for testing. Run from
# the repository root. It builds what it needs of the library first.
set -euo pipefail
problem="$1" folder="$2"
bin=.lake/build/bin
out="$(mktemp -d)"
trap 'rm -r -- "$out"' EXIT
cp "$folder/program.scm" "$out/"
# What the board will show beside the account; see scripts/made_with.py.
python3 scripts/made_with.py "$out/program.scm" >&2
if [ -e "$folder/proof.lean" ]; then cp "$folder/proof.lean" "$out/"
else node scripts/try-program.mjs --proof "$problem" "$out/program.scm" > "$out/proof.lean"; fi
lake build bb-export bb-check $(python3 scripts/ci/modules.py "$problem" "$out/proof.lean") >&2
lake env lean --root="$out" -o "$out/proof.olean" "$out/proof.lean" >&2
$bin/bb-export "$out/proof.olean" "$out/submission.json" >&2
[ -z "${EXPORT_OUT:-}" ] || cp "$out/submission.json" "$EXPORT_OUT"
lake env $bin/bb-check "$problem" "$out/program.scm" "$out/submission.json" "${@:3}"
