# The language, on one page

A program is one or more procedures, each `(define (name parameter ...) body)`. The last one is
called with the problem's inputs, and what it gives back is the answer.

**Values:** whole numbers of any size, `#t` and `#f`, and vectors. A cell of a vector holds any value.
Copying a vector's name does not copy the vector.

**Expressions**
- a number, `#t`, `#f`, a name
- `(if test a b)`; `(if test a)`. As in R5RS, everything except `#f` counts as true.
- `(let* ((x value) ...) body)`
- `(begin a b ...)`; a body with several expressions is a `begin`
- `(f argument ...)`, a call of a procedure
- operations: `+` `-` `=` `<` (two whole numbers each), `make-vector n value`, `vector value ...`,
  `vector-ref`, `vector-set!`, `vector-length`, `number->vector`, `vector->number`
  (the last two turn a number 0 or more into a vector of #t/#f, lowest binary digit first, and back)

There is no `set!`: a variable never changes, and a loop is a procedure that calls itself with new values.

**Checked before a program is accepted**
1. A procedure uses only its own parameters and names from `let*`. It calls procedures above it,
   and itself as its last step. (So no stack is ever needed, and no procedure is a value: then
   nobody could check this.)
2. Arguments of a call or operation never write to a vector, directly or through a procedure,
   because R5RS does not say which argument is computed first.
3. `vector-set!` and an `if` with one branch have no value, so they cannot be used as one.
4. Names: lowercase, all different within a procedure and from the procedures' names, not a word of Scheme.

A wrong kind of value, a place outside a vector and so on is an error; a program that can hit one on a
valid input is not accepted (that is part of its proof). Size limit: 1,000 words; a written number counts one per
binary digit.

# Prices

**One step for each value that is read, each operation, and each `if`.**
- A constant (a number, `#t`, `#f`) is free.
- A variable costs one step each time it is read, also when it is what a body or a branch gives back.
- An operation costs one step, plus what is below.
- An `if` costs one step.
- The value of a nested expression costs one step when an operation, a call or the test of an `if`
  uses it. So `(= 1 (+ a b))` costs the same as naming the sum first with `let*`.
- Calls, `let*` and `begin` are free.

So `(foo x y 5)` is 2 and the body of `foo`, `(= 1 0)` is 1, `(= 1 (+ 0 x))` is 4 for x = 1, and
`(if (= i n) #t #f)` is 5 for i = n = 1. `Examples.lean` checks these.

On top of that, some operations do an amount of work that depends on their values:
- making a vector (`make-vector`, `vector`, `number->vector`): one step per cell
- `vector->number`: one step per cell
- `+` and `-`: one step for each binary digit after the first, of the longest of three numbers: the
  two that go in and the result. So `(+ i 1)` is 2 for i = 0,
  3 for i = 1 and 11 for i = 1,000.
- `=` and `<`: one step for each binary digit of the shorter number after its first. Comparing with 0
  or 1 has no extra.

Signs don't count: -6 is as long as 6.

`Digits.lean` writes the last four operations as programs of the language itself with no arithmetic:
only `if`, `let*`, calls, `#t` and `#f`, `vector`, and `vector-ref` at the places 0 and 1. It proves
that they give the same answers and take at most 160 times (`+`, `-`) and 50 times (`=`, `<`) the
steps of the operation, for numbers of any length. Two prices stay assumptions: `vector-ref` and `vector-set!`
cost the same at every place, and a vector is made or converted for one step per cell.

`Free.lean` proves that nothing useful is free: a run without a single step changes no vector, gives
back a constant, and goes the same way whatever the variables and the vectors hold.

**Steps alone don't stop a program.** Calls are free, so 40 short procedures that each call the one
above twice make 2^40 calls in no steps, and `(define (f) (f))` never ends. Whatever runs programs
(the page, the check on every input, the kernel) needs its own limit on calls. One way that needs no
running: write out every call of an earlier procedure in the text of the last one and refuse a
program that gets too long; between two paid steps a run that ends does no more
than that much.

A procedure's definition costs nothing. The score is the average number of steps over the problem's
random inputs, exact constants count, and a submission must prove correctness and its bound in Lean.
