# Alternatives the design does not use

Each entry below is a design that was proposed or tried and is not part
of Better Bound, with the reason. The point of this page is that nobody
proposes them again without new arguments. Where a reason is
@ottojung's own decision, it says so. The full wording of earlier drafts
is in Git history.

## Scoring

### Worst case at a fixed benchmark size N

Concrete scores once compared the worst case over all inputs of size at
most N. Any fixed N invites programs that are tuned for inputs up to N
and behave differently above it. Replaced by an expected cost over a
distribution on all inputs, with no N anywhere (@ottojung, Dec 10:
"We will not have asymptotics anymore. We will not have a fixed n
anymore. Only the distribution-based scoring.").

### Asymptotic frontiers with royalties

Submissions once had to prove membership in the current asymptotic
class, a strict little-o improvement opened a new frontier, and the
frontier's discoverer collected royalties on later records. A single
program could run the record program below some size and a galactic
algorithm above it, take the frontier with a one-instruction concrete
gain, and collect all future royalties. @ottojung refused to accept this
as a trade-off and wanted it solved. It was solved by removing frontiers
and royalties entirely: with nothing separate to capture, a galactic part
earns only its real effect on expected cost.

### Two independent cost models

For a while, concrete scores were counted on the RAM machine while
asymptotic classes were judged in the Scheme-like language's own cost
model, where addition and multiplication were primitive. Once asymptotic
rewards were removed, the second model had no job. The language now has
no prices of its own.

### An "envelope" test at a practical horizon K

A proposed fix for galactic capture required asymptotic certificates to
state explicit constants and to beat the incumbent's envelope at a
practical size K. It was superseded by distribution-based scoring before
being adopted, and it is unnecessary without frontiers.

### A distribution over sizes only, with worst case within each size

This would have weighted input sizes and taken the worst case at each
size. @ottojung rejected it: the distribution is over every individual
input. Worst case per size survives only as an easy way to prove an
upper bound on the true expected cost.

### Harmonic mean of running times

@ottojung suggested averaging 1/T instead of T, which always converges.
It is dominated by the cheapest inputs: in a test with a geometric length
law, 82% of the sum for an n log n sort came from lists shorter than 100,
and n log n and quadratic sorting differed by only a factor of 2. Slowness
on large inputs became almost free, so the idea was dropped.

### Geometric mean of running times

Averaging log T converges for almost any distribution and rewards every
halving equally. @ottojung chose to keep the arithmetic mean, which
measures total compute and keeps the score's meaning as "how long you
wait on average".

### Relative or logarithmic points

Points equal to the log of the improvement ratio were suggested so that
a problem's starting record does not set its money supply. @ottojung
kept absolute points per problem and answered the money-supply concern
with per-problem currencies instead.

## Distributions

### A mandatory standard distribution family

A rule that every problem use a horizon-shaped size law, with named
"earthly" and "galactic" classes, was written and then removed.
@ottojung: any distribution definable in Lean is allowed, and the
horizon shape is only a suggestion.

### Banning hard cutoffs

A distribution that gives zero probability above some size seemed to
let a program abort there. It does not: correctness and termination are
required on every valid input, including zero-probability ones, so such
a program is rejected. Cutoff distributions are therefore allowed like
any other.

### Uniform distributions through real-number inputs

@ottojung explored reading inputs as infinite random bit streams, which
gives a genuinely uniform distribution. For finite objects such as lists,
the choice of how to encode them in the stream decides how likely each
size is, so the weighting question moves into the encoding instead of
disappearing. For genuine real-number problems, programs never terminate
and cost would have to be measured per bit of precision. Not adopted.

## Points and ranking

### A global leaderboard or cross-problem normalization

Rejected by @ottojung. Problems are not comparable, so points are never
combined. A value relation between two problems exists only as an
explicit exchange rate.

### Treating withholding as a problem

Agents may hold back an improvement to submit it later. @ottojung asked
for this to be removed as a stated concern.

## Machine

### A verified compiler to a word-RAM

The first draft had a source language, a shared verified compiler and a
32- or 64-bit word-RAM target. It was replaced by one execution semantics
defined directly on the abstract machine, so there is nothing to compile
and no compiler correctness to prove.

### Raw bit memory reached through counted addresses

The machine had one big bit memory addressed by register values. Since
registers can only count, reaching cell a meant counting to a, so random
access cost the distance travelled. @ottojung replaced it with bit
vectors and priced conversions. The options compared on the way are in
[machine options](machine-options.md).

### A quadratic make-vector price

@ottojung first suggested making a vector of n cells cost about 1 + n².
Programs could dodge that by nesting small vectors, which made flat
arrays the most expensive layout. Replaced by 1 + 2n.

### Vector cells that hold numbers or references

Cells holding whole numbers, or references to other vectors, would make
following a stored pointer one step. @ottojung chose bits only. Number
cells together with conversions would also have allowed comparing
stored long strings in one step for free.

### Converting part of a vector

A conversion that reads "n bits starting at position k" would save
copying bits out first. @ottojung decided against any such extra
interface; conversions take whole vectors.

## Platform

### Skrynia as the back end

The first implementation plan stored ledgers and submissions in Skrynia
on vau.place and had the website read them from there. @ottojung chose to
keep all data in the GitHub repository instead, with the website as a
display of it. That also removes the need for a Skrynia grant, a stored
key and cross-site reads.

