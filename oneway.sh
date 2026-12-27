#!/bin/bash
# usage: oneway.sh facts NAME... | proof ID...   a tree w/oneway from claude/one-way-scratch with three's build (logs w/oneway.*.log)
S=/home/lubko/.local/state/bb-scheme-lake; D=$S/w/oneway; L=$S/w/oneway
export ELAN_HOME=/mnt/slow-drive/workspace/better-bound-tools/elan PATH=$S/tc/bin:$PATH XDG_CACHE_HOME=/mnt/slow-drive/workspace/better-bound-tools/cache
R=/mnt/slow-drive/workspace/better-bound-scheme/.git
git --git-dir=$R fetch -q origin +claude/one-way-scratch:refs/remotes/origin/claude/one-way-scratch || exit 1
if [ ! -e $D ]; then mkdir -p $D/.lake; ln -s $(readlink -f $S/w/newlib/.lake/packages) $D/.lake/packages; cp -a --reflink=auto $S/w/three/.lake/build $D/.lake/build; fi
git --git-dir=$R archive origin/claude/one-way-scratch | tar x -C $D
cd $D
git --git-dir=$R log -1 --format=%h origin/claude/one-way-scratch
m=$1; shift
case $m in
build) rm -f $L.build.log; (nice lake build "$@"; echo "EXIT $?") > $L.build.tmp 2>&1; mv $L.build.tmp $L.build.log;;
facts) rm -f $L.facts.log; (git init -q .; git add -A; nice python3 scripts/problem-facts.py "$@"; echo "EXIT $?") > $L.facts.tmp 2>&1; mv $L.facts.tmp $L.facts.log;;
proof) for i in "$@"; do rm -f $L.$i.log; (s=$(date +%s); cd submissions/$i/starting-program && LEAN_NUM_THREADS=6 nice timeout 900 lake --dir=$D env lean proof.lean; echo "EXIT $? $(( $(date +%s) - s ))s") > $L.$i.tmp 2>&1 && mv $L.$i.tmp $L.$i.log & done; wait;;
check) rm -f $L.check.log; (for i in "$@"; do nice scripts/check-submission.sh $i submissions/$i/starting-program 2> $L.$i.err; echo "$i $?"; done) > $L.check.tmp 2>&1; mv $L.check.tmp $L.check.log;;
esac
echo DONE
