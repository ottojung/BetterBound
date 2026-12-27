#!/usr/bin/env bash
# Fetch the data branch into a new repository DIR: the names of all files, and none of their
# contents. scripts/ci/records.py gets the contents that are asked for, in a few requests.
#
#   scripts/ci/fetch_data.sh DIR [REMOTE]
set -euo pipefail
git init -q "$1"
git -C "$1" remote add origin "${2:-https://github.com/ottojung/BetterBound}"
git -C "$1" fetch -q --depth 1 --filter=blob:none origin data
git -C "$1" update-ref HEAD FETCH_HEAD
