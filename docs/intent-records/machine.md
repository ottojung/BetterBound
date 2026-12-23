$id-3486962175440387
title: One authoritative execution semantics in Lean 4
date: 2026/12/09
source: @ottojung
kind: requirement

The platform has exactly one authoritative execution semantics,
formalized in Lean 4. Correctness and cost both refer to it. A submitted
program has no second, separately submitted implementation.

$id-0488754872838970
title: No required compiler
date: 2026/12/09
source: @ottojung
kind: decision

A verified compiler is not part of the required architecture. The
semantics of the Scheme-like language is defined directly in terms of
the abstract machine.

$id-9190100957724402
title: Abstract machine with unbounded natural registers
date: 2026/12/09
source: @ottojung
kind: requirement

The machine is a deterministic random-access machine whose registers and
addresses hold unbounded natural numbers. Its only primitive numerical
operations are increment, decrement and equality testing. General
arithmetic, bitwise access to a number's representation and conversion
from binary data to a number are not free primitives.

$id-0060358103183633
title: One-bit memory cells
date: 2026/12/09
source: @ottojung
kind: requirement

Memory is a single randomly addressed store indexed by natural numbers,
with one bit per cell. Reading or writing one bit is a primitive
operation. Memory is not an array of unbounded integers.

$id-7884483084271264
title: One cost model
date: 2026/12/10
source: @ottojung
kind: requirement

There is exactly one cost model: the number of elementary machine
instructions a program executes. There is no separate asymptotic cost
model.

$id-2781158505418289
title: The language has no prices of its own
date: 2026/12/10
source: @ottojung
kind: requirement

Programs are written in a convenient Scheme-like language. Every
high-level operation costs exactly the machine instructions it executes.
No high-level operation may hide uncharged arithmetic, allocation,
copying, stack management or other work.

$id-0080837511518518
title: No uncharged precomputation
date: 2026/12/09
source: @ottojung
kind: requirement

Nothing may be computed before the measured execution unless it is part
of the size-limited submitted program or of the formally specified,
shared initial machine state.
