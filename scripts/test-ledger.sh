#!/usr/bin/env bash
# Exercise the recording tool the way the recording job uses it.
set -euo pipefail
tmp="$(mktemp -d)"
trap 'rm -r -- "$tmp"' EXIT
v() { echo "{\"accepted\":true,\"reason\":\"accepted\",\"problem\":\"contains-one-v3\",\"num\":$1,\"den\":$2}" > "$tmp/v.json"; }
apply() { lake exe bb-ledger apply "$tmp/ledger.json" "$tmp/v.json" "$1" "$2" 1 abc 2026-12-23T00:00:00Z > "$tmp/new.json"; mv "$tmp/new.json" "$tmp/ledger.json"; }

v 10 1; apply alice a    # a fresh ledger starts at B0 = 14; 10 earns 4
v 21 2; apply bob b      # 21/2 does not beat 10: no points
v 19 2; apply carol c    # 19/2 earns 1/2
python3 - "$tmp/ledger.json" <<'EOF'
import json, sys
l = json.load(open(sys.argv[1]))
assert l["initialRecord"] == "14", l
assert l["record"] == "19/2", l
assert l["issued"] == "9/2", l
bal = {b["account"]: b["points"] for b in l["balances"]}
assert bal == {"alice": "4", "carol": "1/2"}, bal
assert [s["points"] for s in l["submissions"]] == ["4", "0", "1/2"], l
print("ledger tool ok")
EOF
