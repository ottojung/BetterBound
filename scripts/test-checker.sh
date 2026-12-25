#!/usr/bin/env bash
# Run the checker on every test submission and compare with the expected result.
# Each test-submissions/<problem>/<case>/ holds Submission.lean, or Submission.scm for a
# program without a proof, and
# expected.txt: "accepted NUM/DEN", "rejected" or "does-not-compile". A rejected case
# may have reason.txt, a piece of text the verdict's reason has to contain. An
# optional budget.txt replaces the problem's proof-checking budget, to test that
# it is enforced. A case that must not compile has error.txt, a piece of text
# the compiler's error has to contain, so it fails for the right reason.
# An accepted verdict must carry the program as an R5RS file; with PROGRAMS_OUT
# set, those files are saved there as <problem>--<case>.scm.
set -uo pipefail
fail=0
err="$(mktemp)"
trap 'rm -f -- "$err"' EXIT
for dir in test-submissions/*/*/; do
  dir="${dir%/}"
  file="$(ls "$dir"/Submission.*)"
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
  verdict="$(scripts/check-submission.sh "$problem" "$file" "${budget[@]}" 2>"$err" || true)"
  got="$(python3 scripts/ci/verdict_summary.py "$verdict")"
  if [ "$got" = rejected ] && [ -f "$dir/reason.txt" ] && ! grep -qF -- "$(cat "$dir/reason.txt")" <<<"$verdict"; then
    got="$got, but the reason does not mention '$(cat "$dir/reason.txt")'"
  fi
  if [[ "$got" == accepted* ]]; then
    if ! python3 -c 'import json,sys; v=json.loads(sys.argv[1]); sys.exit(0 if v.get("r5rs") else 1)' "$verdict"; then
      got="$got, but without the program as R5RS"
    elif [ -n "${PROGRAMS_OUT:-}" ]; then
      mkdir -p "$PROGRAMS_OUT"
      python3 -c 'import json,sys; sys.stdout.write(json.loads(sys.argv[1])["r5rs"])' "$verdict" \
        > "$PROGRAMS_OUT/$problem--$(basename "$dir").scm"
    fi
  fi
  if [ "$got" = "$expected" ]; then
    echo "ok   $dir: $got"
    [ -n "${GITHUB_ACTIONS:-}" ] && echo "::notice file=$file::$got: $verdict"
  else
    echo "FAIL $dir: expected '$expected', got '$got'"
    if [ -n "${GITHUB_ACTIONS:-}" ]; then
      errs="$(grep -A 25 -m 3 'error' "$err" || true)"
      msg="expected '$expected', got '$got'. $verdict ${errs:-$(tail -n 30 "$err")}"
      msg="${msg//'%'/'%25'}"; msg="${msg//$'\n'/'%0A'}"
      echo "::error file=$file::$msg"
    else
      grep -A 25 -m 3 'error' "$err" || tail -n 30 "$err"
    fi
    fail=1
  fi
  echo "     $(python3 -c 'import json,sys; v=json.loads(sys.argv[1]); v.pop("r5rs", None); print(json.dumps(v))' "$verdict" 2>/dev/null || echo "$verdict")"
done
exit $fail
