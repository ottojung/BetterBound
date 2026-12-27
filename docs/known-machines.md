# How our steps compare to known machines

Running times of algorithms are usually counted on a machine from a textbook. This page says how the
steps of our language compare to three of them. Everything in the tables is proved in Lean, in
[`BetterBound/Machines/`](../BetterBound/Machines/), except for the one line that says otherwise.
`lake build BetterBound.Machines.Examples` checks it all again. No score depends on these proofs, so the
tests that run on each change leave them out.

**In short:** our steps lie between the two usual kinds of RAM. We are never faster than a word RAM by
more than a constant factor, as long as the numbers fit in its words, and never slower than a RAM that
pays for each digit by more than one. The distance to each of them is at most a factor that grows like the number of digits of a number, the
"log factor". So a running time like `n`, `n log n` or `n²` on one of them is the same with us, up to log
factors. It is not always exactly the same, and there is an example for each RAM.

"A constant factor" is a number that depends on the program, but not on its input.

## The three machines

| Machine | What it is | What a step costs |
|---|---|---|
| Turing machine | Tapes with one symbol in each cell, and heads that move one cell at a time. | 1 |
| RAM that pays for each digit | Numbers of any length in numbered cells. | The digits of the numbers and of the addresses it handles. Reading cell 1000 costs 10 for the address. |
| Word RAM | The same, but each cell holds a word of a fixed length, such as 64 digits. This is the one that people mean when they say that sorting takes `n log n`. | 1 for any instruction |

## A program for the machine, copied in our language

For each program of the machine there is a program of ours that ends with the same result.

| Machine | Our steps | Proof |
|---|---|---|
| Turing machine | At most a constant factor more. | `Turing.copies` |
| RAM that pays for each digit | At most a constant factor more, and `n log n` once to put the input into place. | `LogRam.copies` |
| Word RAM with words of `w` digits | At most a constant times `w` for each instruction, or `w²` in a program that multiplies. | `WordRam.copies` |

Our programs get the input as a linked list here, like `(vector 1 (vector 0 #f))`, and the numbers of the
two RAMs as lists of their digits. That matters: going through a flat vector of `n` cells costs us about
`n log n`, because each new place number has to be worked out, and a tape gives its next cell for 1.

## Our program, copied on the machine

| Machine | Its cost | Proof |
|---|---|---|
| Word RAM | At most a constant number of instructions for each of our steps, when all numbers of the run fit in its words. | `WordRam.copies_us` |
| RAM that pays for each digit | At most a constant times the digits of the largest number, the size of the input and the number of steps, for each of our steps. | `LogRam.copies_us` |
| Turing machine | Not proved here. Textbooks have it for the RAM that pays for each digit: a Turing machine needs about the square of its time (Cook and Reckhow, 1973). | |

These proofs also show that nothing in our count is too cheap. A call, a `let*` and a constant are free
with us, and a machine has to do something for them, but that never adds more than a constant factor.

## Where they really differ

**The word RAM is faster at adding.** Take `n` pairs of numbers with `w` digits. The word RAM adds them in
`8n + 4` instructions, however long the words are. Each program of ours needs at least `n · w` steps,
once `w` is large enough, because a sum costs its digits. With 64 digits that is about `8n` against `64n`
(`sums_gap`).

**We are faster than the RAM that pays for each digit at following a list.** Take `n` marks, and ask
whether all are set. We need at most `12n + 10` steps when they are in a linked list (`all_fast`). That
RAM needs about half of `n log n` when each mark has a cell of its own, wherever the cells are, because
it pays for the digits of every address (`LogRam.all_slow`). With us `vector-ref` costs the same at every
place.

## What to keep in mind

- **Numbers longer than a word:** `WordRam.copies_us` says nothing about them. Our language has numbers of
  any length, and a machine with short words would need several words for one.
- **The largest number is told to the machine:** in `copies_us` the machine finds a number above all
  numbers of the run in its input. Each run that ends has one (`Program.under_exists`).
- **Runs that never end:** the proofs are about runs that end with an answer.
- **The input of the RAM:** it is in the memory from the start, and its first cells are paid for like all
  others. On a machine that reads its input from a tape the example with the marks would look different.

## Sources

- S. A. Cook and R. A. Reckhow, "Time bounded random access machines", Journal of Computer and System
  Sciences 7 (1973): the RAM that pays for each digit.
- M. L. Fredman and D. E. Willard, "Surpassing the information theoretic bound with fusion trees",
  Journal of Computer and System Sciences 47 (1993), and T. Hagerup, "Sorting and searching on the word
  RAM", STACS 1998: the word RAM.
- J. E. Hopcroft, R. Motwani and J. D. Ullman, "Introduction to Automata Theory, Languages, and
  Computation", section 8.4: Turing machines with several tapes.
