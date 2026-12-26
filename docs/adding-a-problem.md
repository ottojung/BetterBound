# Adding a problem

What somebody writes for a new problem, and nothing else. `<Name>` is its name in Lean,
such as `Josephus`, and `<id>` its name everywhere else, such as `josephus`.

| File | What to write |
|---|---|
| `BetterBound/Problems/<Name>/Task.lean` | What the program gets and what a right answer is. For a problem with few inputs also `listing`, all of them with their answers. |
| `BetterBound/Problems/<Name>/Reference.lean` | The starting program, `reference`, with the proof that it is right and how many steps it takes. |
| `BetterBound/Problems/<Name>.lean` | `problem`, with the distribution, the size cap and any requirement on how the program runs. `reference_certified`, the proved average. `entry`, with the id, title, summary, proof budget, a sample input, whether there is only one right answer, and any operations that are ruled out. With a `listing` also `everyInput`. |
| `BetterBound/Problems.lean` | One import. Its place is the problem's place in the list. |
| `site/words.json` | The task in plain words, examples, which inputs are likely, where the starting record comes from, a hint, and the topic. |
| `site/js/inputs.js` | How a visitor types an input and reads an answer, and how a random input is drawn. |

Then have the rest written:

    lake build BetterBound.ProblemInfo BetterBound.Problems
    lake env lean --run scripts/problem-facts.lean

This reads the starting record, the size cap, the number of inputs and the starting program
off the definitions, and writes `BetterBound/Registry.lean`, `BetterBound/Listings.lean`,
`site/problems.json`, `site/programs/<id>.scm` and `test-submissions/<id>/reference/`.
Commit those files too. CI fails if they are out of date, and the kernel confirms the facts
that decide about records (`BetterBoundTests/Registry.lean`).

No other file names the problem. The page, the text for AI agents, the checker and the
tests work from these. The page takes right answers from the program that holds the record,
or from the starting program, because both are proved right.

Before a problem goes live, somebody else tries to win it by cheating: with a constant
answer, a memorised table or an odd input. On a yes-or-no problem where "always yes" may be
right, the likely inputs have to be far beyond what Lean can try out within the budget.
