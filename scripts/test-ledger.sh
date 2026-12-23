#!/usr/bin/env bash
# Exercise the recording tool the way the recording job uses it.
set -euo pipefail
tmp="$(mktemp -d)"
trap 'rm -r -- "$tmp"' EXIT
v() { echo "{\"accepted\":true,\"reason\":\"accepted\",\"problem\":\"contains-one-v2\",\"num\":$1,\"den\":$2}" > "$tmp/v.json"; }
apply() { lake exe bb-ledger apply "$tmp/ledger.json" "$tmp/v.json" "$1" "$2" 1 abc 2026-12-23T00:00:00Z > "$tmp/new.json"; mv "$tmp/new.json" "$tmp/ledger.json"; }

v 7 1;  apply alice a    # a fresh ledger starts at B0 = 11; 7 earns 4
v 15 2; apply bob b      # 15/2 does not beat 7: no points
v 13 2; apply carol c    # 13/2 earns 1/2
python3 - "$tmp/ledger.json" <<'EOF'
import json, sys
l = json.load(open(sys.argv[1]))
assert l["initialRecord"] == "11", l
assert l["record"] == "13/2", l
assert l["issued"] == "9/2", l
bal = {b["account"]: b["points"] for b in l["balances"]}
assert bal == {"alice": "4", "carol": "1/2"}, bal
assert [s["points"] for s in l["submissions"]] == ["4", "0", "1/2"], l
print("ledger tool ok")
EOF
