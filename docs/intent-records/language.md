$id-3486962175440387
title: One authoritative execution semantics in Lean 4
date: 2026/12/09
source: @ottojung
kind: requirement

The platform has exactly one authoritative execution semantics,
formalized in Lean 4. Correctness and cost both refer to it.

$id-3372041035592785
title: Costs are counted directly on the Scheme code
date: 2026/12/26
source: @ottojung
kind: requirement

"We should calculate the costs directly on the scheme code." What a
program does and what it costs are defined on the Scheme program itself.
There is no other language that programs are translated to.

$id-7884483084271264
title: One cost model
date: 2026/12/10
source: @ottojung
kind: requirement

There is exactly one cost model: the number of steps that a program
takes. There is no separate asymptotic cost model.

$id-0080837511518518
title: No uncharged precomputation
date: 2026/12/09
source: @ottojung
kind: requirement

Nothing may be computed before the measured run unless it is part of the
size-limited program.

$id-4920615387310264
title: Programs are a subset of R5RS Scheme
date: 2026/12/24
source: @ottojung
kind: requirement

A program is written in a subset of R5RS Scheme. With the definitions of
the language's extra procedures put in front, every accepted program is a
valid R5RS program and gives the same answer in an ordinary R5RS Scheme.

$id-1741460222997302
title: Conversions are R5RS procedures
date: 2026/12/24
source: @ottojung
kind: decision

`vector->number` and `number->vector` are not part of R5RS. Where a
program is written out as R5RS text, they are defined there as ordinary
R5RS procedures.

$id-6620417203856112
title: Numbers can be negative
date: 2026/12/24
source: @ottojung
kind: decision

Numbers are integers: positive, negative and 0.

$id-6132761538348251
title: A negative number cannot be converted to a vector
date: 2026/12/24
source: @ottojung
kind: decision

"Let's keep it as an error. So negative numbers cannot be converted to
vectors."

$id-7481643979733989
title: A vector holds any values
date: 2026/12/26
source: @ottojung
kind: requirement

A cell of a vector holds any value of the language: a number, `#t`, `#f`
or another vector. The conversions between numbers and vectors work on
vectors of `#t` and `#f`.

$id-1238914371782946
title: Handing a vector on shares it
date: 2026/12/23
source: @ottojung
kind: decision

Giving a vector another name, or handing it to a procedure, makes both
names refer to the same vector. A write through either one is seen
through both.

$id-2315279601407403
title: Everything is an expression
date: 2026/12/26
source: @ottojung
kind: requirement

An expression can stand wherever a value is needed, so operations, calls
and `if`s can be nested.

$id-7938310718738712
title: An `if` with one branch has no value
date: 2026/12/26
source: @ottojung
kind: decision

An `if` with one branch cannot be used where a value is needed.

$id-6966121681236641
title: Loops are tail recursion
date: 2026/12/24
source: @ottojung
kind: decision

A loop is a procedure that calls itself as its last step. There is no
other recursion: "We shouldn't support like general recursion, only like
tail call recursion".

$id-9747424099818759
title: Variables do not change
date: 2026/12/26
source: @ottojung
kind: decision

Proposed by Claude and accepted with the language. The language has no
`set!`. A loop calls itself with new values.

$id-0841415053670262
title: A call is free
date: 2026/12/26
source: @ottojung
kind: decision

"a function call on itself should cost 0". What a call costs is reading
the values it hands over and running the procedure's body.

$id-9885505753941493
title: Constants are free
date: 2026/12/26
source: @ottojung
kind: decision

A number, `#t` or `#f` written in the program does not "cost anything".

$id-1157208237696072
title: Using a value costs one step
date: 2026/12/26
source: @ottojung
kind: decision

"referencing a value does cost like 1". That goes for a variable that is
read and for the value of a nested expression. So `(foo x y 5)` costs 2
and what `foo` does, `(= 1 x)` costs 2 and `(= 1 (+ 0 0))` costs 3.

$id-7649943551270134
title: An `if` costs one step
date: 2026/12/26
source: @ottojung
kind: decision

A free `if` was "weird", so an `if` costs one step, and one more for
using the value of its test unless that is a constant.

$id-1292050573286220
title: When an operation may have a price of its own
date: 2026/12/26
source: @ottojung
kind: requirement

An operation may have a price "if we can translate them into a more basic
operations while maintaining the asymptotic complexity": "into existing
lower level operations of our scheme, ones that have no doubt of being
implementable". The price then says what that program costs, up to a fixed
factor.

$id-3422736288862841
title: Adding and subtracting cost by the longest number
date: 2026/12/26
source: @ottojung
kind: decision

The price of `+` and `-` grows with the number of binary digits of "the
biggest number among the two inputs and the result".

$id-1408982296097112
title: Comparing costs by the shorter number
date: 2026/12/26
source: @ottojung
kind: decision

The price of `=` and `<` grows with the number of binary digits of the
smaller of the two numbers.

$id-9317814095188017
title: A vector costs one step per cell to make or convert
date: 2026/12/26
source: @ottojung
kind: decision

Proposed by Claude and accepted with the prices. Making a vector of n
cells, and converting one of n cells to a number or from one, costs n
steps more than the operation itself. Reading a cell, writing one and
asking the length have no such extra.
