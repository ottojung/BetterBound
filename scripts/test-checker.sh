#!/usr/bin/env bash
# Run the checker on every test submission and compare with the expected result.
# Each test-submissions/<problem>/<case>/ holds Submission.lean and
# expected.txt: "accepted NUM/DEN" or "rejected". An optional budget.txt
# replaces the problem's proof-checking budget, to test that it is enforced.
set -uo pipefail
fail=0
err="$(mktemp)"
trap 'rm -f -- "$err"' EXIT
for dir in test-submissions/*/*/; do
  dir="${dir%/}"
  problem="$(basename "$(dirname "$dir")")"
  expected="$(cat "$dir/expected.txt")"
  budget=()
  [ -f "$dir/budget.txt" ] && budget=("$(cat "$dir/budget.txt")")
  verdict="$(scripts/check-submission.sh "$problem" "$dir/Submission.lean" "${budget[@]}" 2>"$err" || true)"
  got="$(python3 scripts/ci/verdict_summary.py "$verdict")"
  if [ "$got" = "$expected" ]; then
    echo "ok   $dir: $got"
    [ -n "${GITHUB_ACTIONS:-}" ] && echo "::notice file=$dir/Submission.lean::$got: $verdict"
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
