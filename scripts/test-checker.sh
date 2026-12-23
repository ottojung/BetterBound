#!/usr/bin/env bash
# Run the checker on every test submission and compare with the expected result.
# Each test-submissions/<problem>/<case>/ holds Submission.lean and
# expected.txt: "accepted NUM/DEN", "rejected" or "does-not-compile". An
# optional budget.txt replaces the problem's proof-checking budget, to test that
# it is enforced. A case that must not compile has error.txt, a piece of text
# the compiler's error has to contain, so it fails for the right reason.
set -uo pipefail
fail=0
err="$(mktemp)"
trap 'rm -f -- "$err"' EXIT
for dir in test-submissions/*/*/; do
  dir="${dir%/}"
  problem="$(basename "$(dirname "$dir")")"
  expected="$(cat "$dir/expected.txt")"
  if [ "$expected" = "does-not-compile" ]; then
    want="$(cat "$dir/error.txt")"
    if out="$(lake env lean "$dir/Submission.lean" 2>&1)"; then
      got="compiles"
    elif grep -qF -- "$want" <<<"$out"; then
      got="does-not-compile"
    else
      got="does not compile, but the error does not mention '$want'"
    fi
    if [ "$got" = "$expected" ]; then
      echo "ok   $dir: $got"
      [ -n "${GITHUB_ACTIONS:-}" ] && echo "::notice file=$dir/Submission.lean::$got: $(grep -m1 -F -- "$want" <<<"$out")"
    else
      echo "FAIL $dir: expected '$expected', got '$got'"
      [ -n "${GITHUB_ACTIONS:-}" ] && echo "::error file=$dir/Submission.lean::expected '$expected', got '$got'"
      echo "$out" | tail -n 30
      fail=1
    fi
    continue
  fi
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
