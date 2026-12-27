#!/usr/bin/env bash
# Exercise the recording tool the way the recording job uses it.
set -euo pipefail
tmp="$(mktemp -d)"
trap 'rm -r -- "$tmp"' EXIT
v() { echo "{\"accepted\":true,\"reason\":\"accepted\",\"problem\":\"contains-one\",\"bound\":\"$1\"}" > "$tmp/v.json"; }
apply() { .lake/build/bin/bb-ledger "$tmp/ledger.json" "$tmp/v.json" "$1" "$2" 1 abc 2026-12-23T00:00:00Z > "$tmp/new.json"; mv "$tmp/new.json" "$tmp/ledger.json"; }

v 27/2; apply erin s     # the first one starts the ledger at 27/2, and earns nothing
v 10; apply alice a      # 10 earns 7/2
v 21/2; apply bob b      # 21/2 does not beat 10: no points
v 19/2; apply carol c    # 19/2 earns 1/2
tiny="$(python3 -c 'print(10**900 + 1)')/$(python3 -c 'print(3 * 10**900 + 1)')"
v "$tiny"; apply dave d  # numbers of any length stay exact
python3 - "$tmp/ledger.json" "$tiny" <<'PYTHON'
import json, sys
from fractions import Fraction
l, tiny = json.load(open(sys.argv[1])), sys.argv[2]
assert l["initialRecord"] == "27/2", l
assert l["record"] == tiny, l
assert Fraction(l["issued"]) == Fraction(27, 2) - Fraction(tiny), l
bal = {b["account"]: Fraction(b["points"]) for b in l["balances"]}
assert bal == {"alice": Fraction(7, 2), "carol": Fraction(1, 2), "dave": Fraction(19, 2) - Fraction(tiny)}, bal
assert [s["points"] for s in l["submissions"]][:4] == ["0", "7/2", "0", "1/2"], l
print("ledger tool ok")
PYTHON
