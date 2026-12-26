# Adding a problem

What somebody writes for a new problem, and nothing else. `<Name>` is its name in Lean, such as
`Josephus`, and `<id>` its name everywhere else, such as `josephus`.

| File | What to write |
|---|---|
| `BetterBound/Problems/<Name>/Task.lean` | `args`: the values the program is called with, one for each parameter. `Correct`: which answers are right. For a problem with few inputs also `listing`: all of them with their answers. |
| `BetterBound/Problems/<Name>/Reference.lean` | `reference`, the starting program, and `spec`, the proof that it is right and how many steps it takes at most. |
| `BetterBound/Problems/<Name>.lean` | `problem`, with how likely each input is and, if there is one, a rule for the program (`Behaves`). `oneAnswer`, or `judge` with `judge_right`. `reference_certified`, the proved average. `entry`, with the id, title, summary, proof budget and a sample input. With a `listing` also `everyInput`. |
| `BetterBound/Problems.lean` | One import. Its place is the problem's place in the list. |
| `site/words.json` | The task in plain words, examples, which inputs are likely, where the starting record comes from, a hint, and the topic. |
| `site/js/inputs.js` | What each input is, such as a vector of numbers from 0 to 255, and how a random one is drawn. For a problem with few inputs also all of them. Typing an input and showing an answer work the same way for every problem. |

`ContainsOne` is a small example of all this, and `CountOnes` is one for a problem with few
inputs.

**The definition.** `Correct` says what a right answer is by its meaning, not by a method for
finding it, so that a reader sees at once that it is right. A yes-or-no question is
`d.Says (...)`: the answer is `#t` or `#f`.

**One right answer or several.** `oneAnswer : problem.OneAnswer` proves that every input has one
right answer. If there can be several, as in `erdos-straus`, write a program `judge` that takes
the inputs and an answer and gives `#t` exactly if the answer is right, and prove that as
`judge_right : problem.Judges judge`. The website uses it to say whether an answer is right.

**Rules for the program.** `Behaves := Program.Without makers` rules out the operations that make
a vector. Any list of operations works. Leave `Behaves` out if the problem asks for right answers
only.

**The starting program** is the simplest one that somebody would write. It is meant to be beaten.

Then have the rest written:

    lake build BetterBound.ProblemInfo BetterBound.Problems
    lake env lean --run scripts/problem-facts.lean

This reads all other facts off the definitions, such as the starting record and the longest
program, and writes `BetterBound/Registry.lean`, `BetterBound/Listings.lean`,
`site/problems.json`, `site/programs/<id>.scm` and `test-submissions/<id>/reference/`. Commit
those files too. CI fails if they are out of date.

No other file names the problem. The page, the text for AI agents, the checker and the tests work
from these.

## Before it goes live

Somebody else tries to win it by cheating: with a constant answer, a table of answers or an odd
input.

- **Tables.** A program can hold any constant that fits into 1,000 words. If a few inputs come up
  most of the time, writing down their answers wins. Make the likely inputs many, or large.
- **"Always yes".** Where one answer may be right for every input, as in `goldbach` or
  `twin-primes-between-squares`, a proof could try the likely inputs one by one, or many at once
  with one huge number. They have to be far beyond what Lean can check within the budget. Those
  two have a mean of 10¹² and 10⁹ for this reason.
- **Too easy to tell.** In a random row of bits the first few nearly always show that it is no
  palindrome. So `palindrome` makes half of its rows palindromes on purpose.
- **Few inputs.** Problems with a few hundred inputs are welcome. There a program can be run on
  all of them, and what is left is how few steps are enough.
