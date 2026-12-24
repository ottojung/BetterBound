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
title: Registers hold numbers or vectors
date: 2026/12/24
source: @ottojung
kind: requirement

The machine is deterministic. Its registers hold unbounded whole
numbers or vectors. Its only primitive numerical operations are
increment, decrement and equality testing, plus the priced conversions
between numbers and bit vectors. General arithmetic is not a primitive.

$id-2713595934333331
title: Memory is bit vectors
date: 2026/12/23
source: @ottojung
kind: decision

There is no raw addressable memory. A program stores data only in
vectors that it creates, and every cell of a vector holds one bit.
Vectors do not hold numbers or references to other vectors.

$id-3378225351494231
title: Vector operations
date: 2026/12/23
source: @ottojung
kind: decision

The vector operations are making a vector of n cells, all 0, reading a
cell, writing a cell, and asking a vector's length. Reading, writing and
asking the length each cost one step.

$id-5812189633479178
title: Making a vector costs 1 + 2n
date: 2026/12/23
source: @ottojung
kind: decision

Making a vector of n cells costs 1 + 2n steps.

$id-2444465126900137
title: Conversions between numbers and bit vectors
date: 2026/12/24
source: @ottojung
kind: decision

A program can turn a whole bit vector of length n into the number it
spells in binary, and a number 0 or more into a new bit vector of its n
binary digits. Each conversion costs 1 + 2n steps. Conversions work only
on whole vectors; there is no conversion of part of a vector. Converting
a negative number into a vector is an error.
$id-6620417203856112
title: Numbers can be negative
date: 2026/12/24
source: @ottojung
kind: decision

Numbers are integers: positive, negative and 0. Decrementing 0 gives -1.
Vectors convert only to and from numbers that are 0 or more.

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

$id-1238914371782946
title: Copying a vector register shares the vector
date: 2026/12/23
source: @ottojung
kind: decision

Copying a register that holds a vector makes both registers refer to the
same vector. A write through either one is seen through both. There is
no one-step copy of a vector's cells.

$id-4920615387310264
title: Programs are a subset of R5RS Scheme
date: 2026/12/24
source: @ottojung
kind: requirement

A submitted program is written in a subset of R5RS Scheme. With the
definitions of the language's extra procedures put in front, every
accepted program is a valid R5RS program and gives the same answer in an
ordinary R5RS Scheme as on the machine. A list of raw machine
instructions is not accepted as a program.

$id-6966121681236641
title: Loops are tail recursion
date: 2026/12/24
source: @ottojung
kind: decision

The language has no `while` and no `when`. A loop is a procedure that
calls itself in tail position: as the last step of any path through its
body. A path that does not call itself ends the loop. A choice is written
with `if`.

$id-7898163575432824
title: A declaration costs one step
date: 2026/12/24
source: @ottojung
kind: decision

Declaring a variable with `define` costs the same as storing its
starting value with `set!`: one step for a number or another variable.

$id-1741460222997302
title: Conversions are R5RS procedures
date: 2026/12/24
source: @ottojung
kind: decision

`vector->number` and `number->vector` are not part of R5RS. When a
program is translated into R5RS text, they are defined there as ordinary
R5RS procedures.
