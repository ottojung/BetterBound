#!/usr/bin/env bash
# Run every program of BetterBoundTests/R5RS.lean in an ordinary R5RS Scheme and
# check that it gives the machine's answer, or stops with an error where the
# machine does. Uses chibi-scheme's R5RS environment, so anything outside R5RS
# is an error there too.
#
#   scripts/test-r5rs.sh            (after lake build)
#   scripts/test-r5rs.sh DIR        (with files that bb-r5rs already wrote)
set -uo pipefail
if [ $# -ge 1 ]; then
  dir="$1"
else
  dir="$(mktemp -d)"
  trap 'rm -r -- "$dir"' EXIT
  lake env .lake/build/bin/bb-r5rs "$dir" || exit 1
fi
fail=0
count=0
for scm in "$dir"/*.scm; do
  name="$(basename "$scm" .scm)"
  expected="$(cat "$dir/$name.expected")"
  machine="$(cat "$dir/$name.machine")"
  if out="$(timeout 60 chibi-scheme -xscheme.r5rs "$scm" 2>/dev/null)"; then
    got="$out"
  else
    got="error"
  fi
  count=$((count + 1))
  if [ "$got" = "$expected" ]; then
    note=""
    [ "$expected" != "$machine" ] && note=" (the machine stops with an error here: storing a number other than 0 or 1)"
    echo "ok   $name: $got$note"
  else
    echo "FAIL $name: R5RS gives '$got', the machine '$machine'"
    [ -n "${GITHUB_ACTIONS:-}" ] && echo "::error::$name: R5RS gives '$got', the machine '$machine'"
    fail=1
  fi
done
echo "$count runs compared"
exit $fail
