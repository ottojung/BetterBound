# Adding a problem

A new problem says what is asked and how likely each input is. It comes without a program, a proof
or a record: the first program that somebody proves right sets the record.

This is what somebody writes for it, and nothing else. `<Name>` is its name in Lean, such as
`Josephus`, and `<id>` its name everywhere else, such as `josephus`.

| File | What to write |
|---|---|
| `BetterBound/Problems/<Name>/Task.lean` | `args`: the values the program is called with, one for each parameter. `Correct`: which answers are right. For a problem with few inputs also `listing`: all of them with their answers. |
| `BetterBound/Problems/<Name>.lean` | `problem`, with how likely each input is and, if there is one, a rule for the program (`Behaves`). `entry`, with the id, title, summary, proof budget, a sample input, and whether an input can have several right answers. |
| `BetterBound/Problems/<Name>/EveryInput.lean` | Only with a `listing`: `everyInput`, the lemma that lets Lean run a program on all inputs. |
| `site/words.json` | The task in plain words, examples, which inputs are likely, a hint, and the topic. `start` stays empty until the board has a program. Then it says in a sentence how that one works. |
| `site/inputs/<id>.js` | What each input is, such as a vector of numbers from 0 to 255, and how a random one is drawn. For a problem with few inputs also all of them. Typing an input and showing an answer work the same way for every problem. |

`ContainsOne` is a small example of all this, and `CountOnes` is one for a problem with few
inputs.

**The definition.** `Correct` says what a right answer is by its meaning, not by a method for
finding it, so that a reader sees at once that it is right. A yes-or-no question is
`d.Says (...)`: the answer is `#t` or `#f`.

**One right answer or several.** `severalAnswers` in `entry` is false if every input has one right
answer. The website and
`scripts/submit.sh` then call every other answer wrong, so when in doubt it is true. In `erdos-straus` there can be several, so
it is true there, and the website says that it can't tell when a program answers something else than
the proved one. What counts as right for a record is `Correct` alone.

**Rules for the program.** `Behaves := Program.Without makers` rules out the operations that make
a vector. Any list of operations works. Leave `Behaves` out if the problem asks for right answers
only.

Then have the rest written:

    python3 scripts/problem-facts.py <Name>

This reads all other facts off the definition, such as the longest program, and writes the problem's
entry in `site/problems.json`, at the end of the list. Commit that file too. CI compiles the
problems that a change touches, and fails if their entries are out of date.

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

It also has to be possible. Write a simple program and run it on the problem's page or with
`scripts/try-program.mjs`. When the problem is live, send that program in with a proof, like anybody
else. That opens the board.
