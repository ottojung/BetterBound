#!/usr/bin/env bash
# Run the checker on every test submission and compare with the expected result.
#
#   scripts/test-checker.sh [FOLDER ...]       (without one, those that test the checker)
#
# Each test-submissions/<problem>/<case>/ is a submission, program.scm and proof.lean, or
# program.scm alone, for which try-program.mjs writes the proof. With it comes expected.txt:
# "accepted BOUND", "rejected" by the checker, "does-not-compile", or "no-proof" if
# try-program.mjs turns it away. reason.txt is a piece of text that the reason has to contain.
# budget.txt replaces the problem's proof-checking budget, to test that it is enforced.
# With PROGRAMS_OUT set, the R5RS files of the accepted programs are saved there.
set -uo pipefail
fail=0
err="$(mktemp)"
trap 'rm -f -- "$err"' EXIT
# The starting programs are left out: what they prove tells nothing about the checker.
if [ $# = 0 ]; then
  for dir in test-submissions/{contains-one,count-ones}/*/; do
    [ "$(basename "$dir")" = reference ] || set -- "$@" "$dir"
  done
fi
for dir in "$@"; do
  dir="${dir%/}"
  problem="$(basename "$(dirname "$dir")")"
  expected="$(cat "$dir/expected.txt")"
  budget=()
  [ -f "$dir/budget.txt" ] && budget=("$(cat "$dir/budget.txt")")
  verdict="$(scripts/check-submission.sh "$problem" "$dir" "${budget[@]}" 2> "$err")"
  got="$(python3 - "$verdict" "$dir" "$expected" "$err" "$problem--$(basename "$dir").scm" <<'PYTHON'
import json, os, sys
said, folder, expected, err, name = sys.argv[1:]
log = open(err).read()
if said:
    v = json.loads(said)
    got, why = f"accepted {v['bound']}" if v["accepted"] else "rejected", v["reason"]
    if v["accepted"] and "(define " not in v["r5rs"]:
        got += ", but without the program as R5RS"
    elif v["accepted"] and os.environ.get("PROGRAMS_OUT"):
        os.makedirs(os.environ["PROGRAMS_OUT"], exist_ok=True)
        with open(os.path.join(os.environ["PROGRAMS_OUT"], name), "w") as f:
            f.write(v["r5rs"])
else:
    got, why = "does-not-compile" if "proof.lean:" in log else "no-proof", log
reason = os.path.join(folder, "reason.txt")
if got == expected and os.path.exists(reason) and open(reason).read().strip() not in why:
    got += ", but the reason does not mention " + open(reason).read()
print(got if got == expected else f"{got}\n{said or log[-3000:]}")
PYTHON
)"
  if [ "$got" = "$expected" ]; then
    echo "ok   $dir: $got"
  else
    echo "FAIL $dir: expected '$expected', got $got"
    [ -n "${GITHUB_ACTIONS:-}" ] && { msg="expected '$expected', got $got"; msg="${msg//'%'/'%25'}"; echo "::error file=$dir/program.scm::${msg//$'\n'/'%0A'}"; }
    fail=1
  fi
done
exit $fail
