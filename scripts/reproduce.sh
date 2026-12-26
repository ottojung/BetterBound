#!/usr/bin/env bash
# Confirm that a recorded submission's proof produces exactly the text form the
# checker judged. Run from a checkout of main at the commit the verdict names as
# checkedBy, after `lake build`, with the data branch checked out in DATA_DIR:
#
#   git worktree add data origin/data
#   scripts/reproduce.sh data PROBLEM SUBMISSION
#
# It writes the text form of the recorded proof.lean as the check did, compares its SHA-256
# with the one in verdict.json, and runs the checker on it.
set -euo pipefail
data="$1"; problem="$2"; id="$3"
dir="$data/submissions/$problem/$id"
want="$(python3 -c 'import json,sys; print(json.load(open(sys.argv[1]))["verdict"]["exportSha256"])' "$dir/verdict.json")"
out="$(mktemp -d)"
trap 'rm -r -- "$out"' EXIT
EXPORT_OUT="$out/submission.json" scripts/check-submission.sh "$problem" "$dir"
got="$(sha256sum "$out/submission.json" | cut -d' ' -f1)"
echo "recorded text form: $want"
echo "reproduced:         $got"
if [ "$want" = "$got" ]; then
  echo "The recorded source reproduces what was checked."
else
  echo "MISMATCH: the recorded source does not reproduce what was checked." >&2
  exit 1
fi
