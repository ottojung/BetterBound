# Alternatives the design does not use

Each entry was proposed or tried and is not part of Better Bound, with the reason. Nobody should
have to propose them again without new arguments.

## The language and its prices

**A separate target that programs are translated to.** The steps would then be counted on
something that nobody wrote, and every proof would have to talk about both. @ottojung: "We should
calculate the costs directly on the scheme code."

**The same price for every sum.** Numbers have no size limit, so a program could pack a lot of
data into one huge number and work on all of it in one step. Multiplying two numbers of 400 binary
digits would take 10,012 steps in place of 495,007.

**A price for calls and constants.** @ottojung: "a function call on itself should cost 0", and
constants "don't cost anything". A price for calls would punish cutting a program into short
procedures. It is [proved](specification.md#why-the-steps-are-counted-this-way) that nothing
useful can be done for free.

**A free `if`.** @ottojung found it "weird". An `if` is where a program decides something.

**General recursion.** @ottojung: "only like tail call recursion". A procedure that calls itself
anywhere needs a stack, and work on a stack would need prices too. For the same reason two
procedures cannot call each other, and procedures are not values: nobody could check any more that
a call is the last step.

**`set!`.** With variables that change, every proof has to say what each variable holds at each
moment. A loop that calls itself with new values says the same in less.

**A `*` or a division.** Building them from sums is the point of several problems.

**An own input format for each problem.** @ottojung wanted "the same input parser for all the
programs". An input is typed as expressions of the language.

## Scoring

**The worst case at a fixed size N.** Any fixed N invites programs that are tuned for inputs up to
N. @ottojung: "Only the distribution-based scoring."

**Prizes for better growth, with royalties.** A program could run an ordinary method on small
inputs and a method that wins only at astronomical sizes on huge ones. It would take the prize
with no practical gain. With an average over all inputs there is nothing separate to take.

**A distribution over sizes only, with the worst case for each size.** @ottojung wants the
distribution over every single input. The worst case for each size is still an easy way to prove a
bound.

**The harmonic mean** of running times always exists, but the cheapest inputs decide it. In a
test, 82% of the sum for a fast sort came from lists shorter than 100, and slowness on long lists
was almost free.

**The geometric mean** rewards every halving equally. @ottojung kept the ordinary average, because
it says how long you wait on average.

**Relative points**, such as the logarithm of the improvement. @ottojung kept absolute points for
each problem. Each problem has a currency of its own, so a large starting record does not devalue
the others.

## Distributions

**One standard family for all problems.** @ottojung: any distribution that can be defined in Lean
is allowed.

**No distributions with a largest size.** It seemed that a program could give up beyond that size.
It cannot: it has to be right on every valid input, also on those with probability 0. So such
distributions are allowed.

**Inputs as endless random streams of bits.** How a list is written in the stream then decides how
likely each size is, so the question only moves.

## Points and submissions

**An overall leaderboard.** Problems are not comparable, so points are never combined.

**A submission that only points to a program on the board.** @ottojung: "all submissions should
carry a program". Then every submission can be read and checked by itself.

**Bounds with limited denominators.** @ottojung: "We must absolutely support arbitrary rational
bounds for the proofs".

**Measures against holding back an improvement** to hand it in later. @ottojung does not see it as
a problem to solve.

**A starting program for each problem that belongs to the project.** Each came with a proof, which the
project's tests checked. @ottojung: "there should be no such thing as our proofs. all proofs come from
contributors". So the first submission sets the record.

**A proved judge of right answers for the website.** Where several answers can be right, a second
program told whether a new one is. It needed a proof of our own. Now the website says that it can't
tell, and the checker decides.

**Problems without proof writing.** Where a problem had only a few hundred inputs, a tool ran the program
on all of them and wrote the proof. That made two ways to submit, and it was a reason to keep
inputs small that could be of any size. @ottojung: "I think we should just stick to proofs."

**A question before an agent submits.** The text for agents told them to ask the person whose account
it is, and the script did nothing without a `--yes`. @ottojung: "delete the cautious warnings for
agents that prevent them from submitting algorithms automatically".

**A database of our own.** All records are in the GitHub repository, and the website only displays
them. That needs no server and no key.
