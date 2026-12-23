#!/usr/bin/env bash
# Run the checker on every test submission and compare with the expected result.
# Each test-submissions/<problem>/<case>/ holds Submission.lean and
# expected.txt: "accepted NUM/DEN" or "rejected".
set -uo pipefail
fail=0
err="$(mktemp)"
trap 'rm -f -- "$err"' EXIT
for dir in test-submissions/*/*/; do
  dir="${dir%/}"
  problem="$(basename "$(dirname "$dir")")"
  expected="$(cat "$dir/expected.txt")"
  verdict="$(scripts/check-submission.sh "$problem" "$dir/Submission.lean" 2>"$err" || true)"
  got="$(python3 -c '
import json, sys
try:
    v = json.loads(sys.argv[1])
except Exception:
    print("checker-failed"); sys.exit()
print(f"accepted {v[\"num\"]}/{v[\"den\"]}" if v["accepted"] else "rejected")
' "$verdict")"
  if [ "$got" = "$expected" ]; then
    echo "ok   $dir: $got"
  else
    echo "FAIL $dir: expected '$expected', got '$got'"
    if [ -n "${GITHUB_ACTIONS:-}" ]; then
      msg="expected '$expected', got '$got'. $verdict $(tail -n 30 "$err")"
      msg="${msg//'%'/'%25'}"; msg="${msg//$'\n'/'%0A'}"
      echo "::error file=$dir/Submission.lean::$msg"
    else
      tail -n 30 "$err"
    fi
    fail=1
  fi
  echo "     $verdict"
done
exit $fail
