#!/usr/bin/env bash
# Confirm that a recorded submission's source produces exactly the text form the
# checker judged. Run from a checkout of main at the commit the verdict names as
# checkedBy, after `lake build`, with the data branch checked out in DATA_DIR:
#
#   git worktree add data origin/data
#   scripts/reproduce.sh data contains-one tonum
#
# It writes the recorded file's text form as the check did (from Submission.lean, or
# from the program Submission.scm if it came without a proof), compares the SHA-256
# with the one in verdict.json, and runs the checker on it.
set -euo pipefail
data="$1"; problem="$2"; id="$3"
dir="$data/submissions/$problem/$id"
want="$(python3 -c 'import json,sys; print(json.load(open(sys.argv[1]))["verdict"]["exportSha256"])' "$dir/verdict.json")"
out="$(mktemp -d)"
trap 'rm -r -- "$out"' EXIT
EXPORT_OUT="$out/submission.json" scripts/check-submission.sh "$problem" "$(ls "$dir"/Submission.*)"
got="$(sha256sum "$out/submission.json" | cut -d' ' -f1)"
echo "recorded text form: $want"
echo "reproduced:         $got"
if [ "$want" = "$got" ]; then
  echo "The recorded source reproduces what was checked."
else
  echo "MISMATCH: the recorded source does not reproduce what was checked." >&2
  exit 1
fi
