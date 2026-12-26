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

**One step for every expression that is evaluated.** `(+ i 1)` is three: the sum, `i`, and `1`.
On top of that, some operations do an amount of work that depends on their values:
- making a vector (`make-vector`, `vector`, `number->vector`): one step per cell
- `vector->number`: one step per cell
- `+` and `-`: one step for each binary digit after the first, of the longest of three numbers: the
  two that go in and the result. So `(+ 1 1)` is 4 and `(+ 255 1)` is 11.
- `=` and `<`: one step for each binary digit of the shorter number after its first. Comparing with 0
  or 1 has no extra.

Signs don't count: -6 is as long as 6.

`Digits.lean` writes the last four operations as programs of the language itself with no arithmetic:
only `if`, `let*`, calls, `#t` and `#f`, `vector`, and `vector-ref` at the places 0 and 1. It proves
that they give the same answers and take at most 130 times (`+`, `-`) and 30 times (`=`, `<`) the
steps above, for numbers of any length. Two prices stay assumptions: `vector-ref` and `vector-set!`
cost the same at every place, and a vector is made or converted for one step per cell.

A procedure's definition costs nothing. The score is the average number of steps over the problem's
random inputs, exact constants count, and a submission must prove correctness and its bound in Lean.
