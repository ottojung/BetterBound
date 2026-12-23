$id-0707237459651291
title: Machine costs are not real-world costs
date: 2026/12/10
source: @ottojung
kind: accepted-trade-off

Scores count instructions on the abstract machine. They are not meant to
match time on real hardware or textbook constants, and rankings may
differ from what is fastest on a real computer. A record means "lowest
certified expected cost on this machine under this distribution",
nothing more.

$id-5670472670638675
title: The score is only as meaningful as the distribution
date: 2026/12/10
source: @ottojung
kind: accepted-trade-off

A program that is fast on likely inputs and slow on unlikely ones can
beat a program with a better worst case. Worst-case robustness is
rewarded only as far as the distribution weights the hard inputs.

$id-3051642191516254
title: Early gains take most of the points
date: 2026/12/09
source: @ottojung
kind: accepted-trade-off

Points are absolute reductions, so the first, easiest improvements over
the reference usually earn most of a problem's supply, and late, hard
improvements earn comparatively little.

$id-1424730053106433
title: Withholding is not a design concern
date: 2026/12/09
source: @ottojung
kind: decision

The design does not treat agents holding back improvements, to submit
them later, as a problem to be solved.
