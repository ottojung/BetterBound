#!/usr/bin/env bash
# How much disk the setup takes: Lean, Mathlib's downloads and this repository
# after `lake exe cache get` and `lake build`. Fails when the guides, which take
# their number from SETUP_GB in scripts/site/agent_text.py, are off by more than a
# gigabyte. Run on a machine that holds no other Lean project, such as CI's.
set -euo pipefail
cd "$(dirname "$0")/.."
places=("$HOME/.elan" .)
for d in "$HOME/.cache/mathlib" "$HOME/.cache/lake"; do [ -d "$d" ] && places+=("$d"); done
du -shc "${places[@]}"
kib="$(du -skc "${places[@]}" | tail -1 | cut -f1)"
said="$(sed -n 's/^SETUP_GB = //p' scripts/site/agent_text.py)"
python3 - "$kib" "$said" <<'PY'
import sys
gb, said = int(sys.argv[1]) * 1024 / 1e9, int(sys.argv[2])
print(f"measured {gb:.1f} GB, the guides say about {said} GB")
if abs(gb - said) > 1:
    sys.exit(f"::error file=scripts/site/agent_text.py::the setup takes {gb:.1f} GB; "
             "change SETUP_GB, CONTRIBUTING.md and docs/submitting.md")
PY
