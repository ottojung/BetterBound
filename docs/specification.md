# Design specification

This page says exactly what the language is, what a step is, what a problem is and how a record is
scored. [Better Bound in plain words](overview.md) is the short version, and the [intent
records](intent-records/) hold what @ottojung has decided. They win where this page differs. Where
this page and the Lean code differ about the language, the code is what counts:
[`Language.lean`](../BetterBound/Language.lean) runs a program and counts its steps in about 150
lines, and [`Scheme.lean`](../BetterBound/Scheme.lean) says which programs are accepted.

## The language

A program is a list of procedures, each written `(define (name parameter ...) body)`. The last one
is called with the problem's inputs, one for each parameter, and what it gives back is the answer.
For example:

```scheme
; look at place i, then at the ones after it
(define (scan bits i)
  (if (= i (vector-length bits))
      #f
      (if (vector-ref bits i)
          #t
          (scan bits (+ i 1)))))

(define (contains-one bits)
  (scan bits 0))
```

**Values** are whole numbers of any size, positive, negative and 0; `#t` and `#f`; and vectors. A
cell of a vector holds any value, so also another vector. Naming a vector again, or handing it to
a procedure, does not copy it: a write through one name is seen through all.

**Expressions** are all there is:

| Expression | What it does |
|---|---|
| `5`, `-5`, `#t`, `#f` | a constant |
| `x` | the value of the variable `x`, which is a parameter or a name from `let*` |
| `(if test a b)` | `b` if the test gives `#f`, and `a` if it gives anything else |
| `(if test a)` | `a`, or nothing if the test gives `#f` |
| `(let* ((x value) (y value)) body)` | names values, one after another, for the body |
| `(begin a b ...)` | one after another. The last one gives the value. |
| `(f argument ...)` | a call of the procedure `f` |
| `(+ a b)`, `(- a b)` | adds, subtracts |
| `(= a b)`, `(< a b)` | compares two numbers and gives `#t` or `#f` |
| `(make-vector n v)` | a new vector of n cells that all hold `v` |
| `(vector v ...)` | a new vector with these cells |
| `(vector-ref xs i)` | the value in cell `i`, counted from 0 |
| `(vector-set! xs i v)` | puts `v` into cell `i` |
| `(vector-length xs)` | the number of cells |
| `(number->vector n)` | a new vector with the binary digits of n as `#t` and `#f`, the lowest first. 6 gives `#f #t #t`, and 0 gives a vector without cells. |
| `(vector->number xs)` | the number whose digits these are |

The body of a procedure and of a `let*` can be several expressions, as in a `begin`. A comment
goes from `;` to the end of the line. There is no `set!`: a variable never changes, and a loop is
a procedure that calls itself with new values.

**Which programs are accepted.** `Program.valid` checks these rules before anything runs:

1. A procedure uses only its own parameters and its names from `let*`.
2. A procedure calls the ones above it. It calls itself only as its last step. Two procedures
   cannot call each other, and a procedure cannot be used as a value.
3. The arguments of a call or an operation never write to a vector, not even through a procedure
   they call. R5RS does not say which argument is worked out first, so the order must not matter.
4. `vector-set!` and an `if` with one branch give no value, so they cannot stand where a value is
   needed. The last procedure always gives one.
5. Names have at most 40 characters: lowercase letters, digits and `-`, starting with a letter,
   and maybe a `?` or `!` at the end. Within a procedure all names in use at the same time differ
   from each other and from the names of the procedures. A name is not a word of Scheme.

**Errors.** A program stops with an error when an operation gets a wrong kind of value, reads or
writes outside a vector, makes a vector with fewer than 0 cells, converts a negative number to a
vector, or converts a vector that holds something else than `#t` and `#f`. A program that can do
this on a valid input is not accepted, because it has no answer there.

**Any R5RS Scheme can run it.** The two conversions are not part of R5RS. With their definitions
put in front (`prelude` in [`Text.lean`](../BetterBound/Text.lean)), every accepted program runs
in an ordinary R5RS Scheme and gives the same answer. The programs on the website can be
downloaded that way, and our tests run them in chibi-scheme and Guile.

**Length.** A program has at most 1,000 words. Every name, number and operation counts one word,
and so do `#t`, `#f`, `if`, a `begin` or a body of several expressions. A written number counts
one word for each of its binary digits, so a long number cannot hide a table. Comments and the
words `define` and `let*` are free. `program.size` in Lean gives the count, and the program
above has 24 words.

## Steps

A step is one of three things: reading a value, an operation, or an `if`.

| Part of a program | Steps |
|---|---|
| a constant | 0 |
| a variable, each time it is read | 1 |
| an `if` | 1, and the test, and the branch that is taken |
| an operation | 1, and its arguments, and what the next table says |
| a call | 0, and its arguments, and the body of the procedure |
| `let*`, `begin` | 0, and their parts |
| the value of an expression in brackets, when an operation, a call or the test of an `if` uses it | 1 more |

Some operations cost more when there is more to do:

| Operation | Steps on top |
|---|---|
| `make-vector`, `vector`, `number->vector` | 1 for each cell of the new vector |
| `vector->number` | 1 for each cell |
| `+`, `-` | 1 for each binary digit after the first, of the longest of three numbers: the two that go in and the result |
| `=`, `<` | 1 for each binary digit after the first, of the shorter of the two numbers |

Signs don't count: -6 is as long as 6. A comparison with 0 or 1 has nothing on top.

| Expression | Steps | Counted out |
|---|---|---|
| `(foo x y 5)` | 2 | `x` and `y`, and then what the body of `foo` costs |
| `(= 1 0)` | 1 | the `=` |
| `(= 1 x)` | 2 | the `=`, and `x` |
| `(= 1 (+ 0 x))` | 4 for x = 1 | the `=`, the `+`, `x`, and using the sum |
| `(if (= i n) #t #f)` | 5 for i = n = 1 | the `if`, the `=`, `i`, `n`, and using the answer |
| the same | 14 for i = n = 1,000 | 9 more, because 1,000 has 10 binary digits |
| `(+ i 1)` | 2 for i = 0, 11 for i = 1,000 | the `+`, `i`, and the digits after the first |
| `(= x 3)` | 3 for x = 1,000,000 | the `=`, `x`, and 1 because 3 has 2 binary digits |
| `(make-vector 256 0)` | 257 | the operation and 256 cells |

Lean checks these and more in [`Costs.lean`](../BetterBoundTests/Costs.lean).

### Why the steps are counted this way

**The program itself is measured.** Nothing is translated before the count, so a step is something
that you can point at in the text of the program.

**Nested or named, the same work costs the same.** `(= 1 (+ a b))` costs as much as naming the sum
with `let*` first and reading the name.

**Long numbers cost more.** Numbers have no size limit. If a sum always cost the same, a program
could pack a lot of data into one huge number and work on all of it in one step. Multiplying two
numbers of 400 binary digits would then take 10,012 steps, and with these prices it takes 495,007.

**An operation has a price of its own only if simpler operations could do its work at the same
order of cost.** For `+`, `-`, `=` and `<` this is proved.
[`Digits.lean`](../BetterBound/Prices/Digits.lean) writes each of them as a program of this
language without any arithmetic: a number is a chain of its binary digits, and the programs use
only `if`, `let*`, calls, `#t` and `#f`, `vector`, and `vector-ref` at the places 0 and 1. They
give the same answers, for all whole numbers, and take at most 160 times the steps of the
operation for `+` and `-`, and 50 times for `=` and `<`. What matters is that this factor never
grows, however long the numbers are.

**Comparing goes by the shorter number and adding by the longest.** To compare 1,000,000 with 3,
two digits are enough: then 3 has none left, so it is smaller. A sum has to be written out. In 255
+ 1 every digit changes, and the result is longer than both inputs. In 200 - 199 the result is 1,
but all 8 digits have to be gone through.

**Free things are useless.** Constants and calls cost nothing, so a program can do some things
without paying. [`Free.lean`](../BetterBound/Prices/Free.lean) proves that nothing comes of it: a
run without a single step changes no vector, gives back a constant, and goes the same way whatever
the variables and the vectors hold. The constant could stand in the program instead.

**What is assumed.** `vector-ref` and `vector-set!` cost the same at every place, however long the
vector is. Making or converting a vector costs one step per cell, although a program that goes
from cell to cell would also pay for its counter.

**Steps alone do not stop a program.** `(define (f) (f))` runs forever and counts no step, and
forty short procedures that each call the one above twice make 2^40 calls for nothing. A proof has
to show that the program ends. Whatever runs programs, such as the website, needs a limit on calls
beside the one on steps.

## Problems

A problem ([`Problem.lean`](../BetterBound/Problem.lean)) consists of:

- **The valid inputs**, usually endlessly many, and the values that a program is called with for
  each of them.
- **Which answers are right** for each input. A yes-or-no question is answered with `#t` or `#f`.
- **A distribution D**: how likely each valid input is. The probabilities add up to 1 over all of
  them. There is no largest size.
- **The longest program**: 1,000 words.
- **What else it asks of a program**, if anything. So far that is always a list of operations that
  the program may not use. `sort-bytes-low-memory` rules out the three that make a vector, so a
  program has to sort inside its input.
- **A proof-checking budget**: how much work the kernel may spend on one submission's proof.
- **A reference program** with a proved bound, which is the starting record B₀.

Either every input has only one right answer, which is proved (`oneAnswer`), or the problem has a
judge: a program that is called with the inputs and an answer and gives `#t` exactly if the answer
is right, which is proved too (`judge_right`).

A change that could make a record untrue makes a new problem with a new name. The old board closes
and stays visible. A change that leaves every record true, such as a lower price, keeps the board.

### Choosing a distribution

Any distribution over the valid inputs that can be defined in Lean is allowed, as long as the
reference program has a finite score. It usually has two parts: how likely each size is, and how
likely each input of one size is. Most of our problems use one shape for the size: with mean m,
size n has the probability (1/(m + 1)) · (m/(m + 1))ⁿ, and all inputs of one size are equally
likely.

Another useful shape is a **horizon** H: all sizes up to H are about equally likely, and beyond H
the probability halves with every size. With H around 10⁶ the problem rewards what is fast on
sizes that people meet. With H around 10⁸⁰ it rewards methods that win only at astronomical sizes.
The same task can be posed both ways, as two problems with two boards.

If the simplest program takes time exponential in the size, the probabilities have to fall faster
than its time grows. Otherwise its average is infinite.

## Score

T(x) is the number of steps that a program takes on the input x. The **score** is the average,
weighted by how likely each input is:

  **score = Σₓ D(x) · T(x)**, over every valid input x.

Lower is better. A rare input that is very expensive can matter as much as a common one that is a
little expensive. A program whose sum is infinite cannot be scored.

## Submissions

A submission is a complete program and a Lean proof of `Certified problem program NUM DEN`, which
says all of this:

- the program keeps the rules of the language and has at most 1,000 words;
- it does what else the problem asks;
- it ends with a right answer on **every** valid input, also on those with probability 0;
- its score is at most NUM/DEN. That can be any positive fraction whose top and bottom have at most 1,000
  digits each.

The proof can be as rough or as sharp as its author likes. Only the number is compared. A simple
way is to bound the steps on every input of size n and to average that over the sizes. A proof
that uses how the inputs of one size differ gives a lower number. Measurements count for nothing.

Lean's kernel and a second, separately written kernel both check the proof, with only Lean's three
standard axioms and within the budget. On problems with a few hundred inputs the proof is one
fixed line, which has the kernel run the program on every input.

**A better proof of an unchanged program lowers the record.** The submission then holds the same
program and a proof of a smaller bound, and it earns what a new program with that bound would. It
does not matter who wrote the program.

## Points

Each problem has one record **B**. It starts at B₀. A submission with a bound S below B lowers the
record to S and earns **B − S points**. Any other submission is recorded and earns nothing. [The
conformance cases](SCORING_CONFORMANCE.md) show this with numbers.

- **Points belong to their problem.** They are never added up or ranked across problems, and there
  is no overall leaderboard. If points of two problems are ever to be compared, that takes a
  published exchange rate for those two.
- **A problem's points run out.** All points together are B₀ minus the present record. Lowering
  the record in two steps pays the same as in one.
- **Whoever set the present record leads the board**, whatever the points.
- **Nothing else earns points**, such as better growth on huge inputs. A method that wins only at
  astronomical sizes earns what it saves on average, which is almost nothing unless the problem
  makes such sizes likely. A program may choose its method by the size of the input, like any
  other program.

## Known and accepted trade-offs

- **Steps are not seconds.** The order of two programs can be different on a real computer. A
  record means the fewest proved steps on average under this distribution, and nothing more.
- **The score is only as meaningful as the distribution.** A program that is fast on likely inputs
  and slow on unlikely ones can beat one with a better worst case.
- **Early gains take most of the points**, because the first improvements are usually the largest.

Some smaller things follow from the prices, and a program can make use of them:

- A counter pays for its own length. Looking through 1,000 cells takes 31,982 steps from the start
  and 20,997 from the end, because comparing with 0 has nothing on top.
- Each round of a loop hands on all its variables, for a step each.
- A copy of a procedure with a constant filled in saves the steps for reading that variable, and
  handling several cells in one round saves some counting. Both make the program longer, and the
  1,000 words are the limit.
- `vector->number` is a cheap way to handle a whole vector at once. Comparing two rows of 1,000
  cells takes about 3,000 steps that way and about 30,000 in a loop.

## Mathematics that saves steps

Some problems get cheaper only when somebody proves a theorem. `goldbach` asks, for a number m,
whether every even number from 4 to m is a sum of two primes. The reference program tries them
all. With a proof of Goldbach's conjecture the program could just answer `#t`, and it would
collect nearly all points that are left. Partial results that skip some of the cases earn their
part. The same works for every conjecture that a program can check case by case.
