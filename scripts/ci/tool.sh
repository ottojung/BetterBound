#!/usr/bin/env bash
# Build one of the tools that need no Mathlib, unless its program file is there already.
#
#   scripts/ci/tool.sh bb-ledger
set -euo pipefail
[ -x ".lake/build/bin/$1" ] && { echo "$1 is there, from the same sources"; exit 0; }
curl -sSfL --retry 5 --retry-all-errors https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh \
  | sh -s -- -y --default-toolchain none
export PATH="$HOME/.elan/bin:$PATH"
lake build "$1" || { sleep 30; lake build "$1"; }
