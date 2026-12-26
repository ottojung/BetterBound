# Open questions and ideas

Nothing on this page is decided. The questions belong to @ottojung, and the suggestions are
Claude's. What is decided moves into the [intent records](intent-records/).

## Questions

**Who admits problems, and how tight must a starting record be?** For now @ottojung says yes or no
to each new problem. A loose starting bound is a pool of points for whoever proves the reference
program's real score. Suggestion: leave it that way, because a sharper proof is worth something
too.

**Is there a smallest improvement?** An improvement can be as small as anybody likes. Splitting
one never pays, and there is a daily limit on submissions that lower a record by less than 1%.
Suggestion: no smallest improvement.

**Are tables of answers a problem?** Where small inputs are likely, a table of their answers can
win much of the score. The limit of 1,000 words holds this back. Suggestion: leave it to each
problem to make its likely inputs many or large.

**May programs use randomness?** They cannot. Suggestion: leave it so. Random inputs already cover
most uses, such as quicksort.

**Should `cond`, `and`, `or` and `not` join the language?** They are only shorter ways to write
`if`, so they can be added at any time without touching a record.

**Is an exchange rate between the points of two problems ever needed?** Suggestion: not for now.

**A submission from somebody else's fork.** Checks run in the contributor's own fork. Every part
has been tested, but no pull request from another account's fork has been seen yet. The first one
is the test: does the fork's run find the check workflow and sign its result, and does our side
read that and record it?

## Ideas

- **Sponsors.** Somebody who wants a problem solved could promise money for each point.
- **More kinds of machines.** The support page names this as a goal. @ottojung named quantum
  machines and, as a maybe, non-deterministic ones. Claude added machines that do many things at
  once and machines that use random numbers. Each kind would need its own language, prices and
  boards, because steps on different machines can't be compared. Today there is
  [one cost model](intent-records/language.md) ($id-7884483084271264), so adding a machine means
  changing that record to one cost model for each machine. A new machine can be tied to known ones
  with proofs, as [ours is](known-machines.md).
- **Lower bounds.** A proof that no program can score below some number earns nothing, but it
  tells everyone how much is left. A problem's page could show it.
- **A larger library of facts about costs**, such as what a loop or a common data structure takes, shared
  by all proofs. It would decide how much work a proof is.
- **The same task twice**, once for sizes that people meet and once for astronomical ones. Integer
  multiplication is a good case: the method with the best known growth (Harvey and van der Hoeven,
  2019) wins only at enormous sizes. Matrix multiplication is another.
- **More conjectures** that a program can check case by case, in the style of `goldbach`. A
  conjecture without a program that is proved to end, such as Collatz, cannot be a problem.

## Related work

- **AlphaDev** (DeepMind, 2023) found faster routines for sorting a few numbers.
- **FunSearch** (DeepMind, 2023) let language models search for programs that improve bounds in
  combinatorics.
- **Time credits** (Charguéraud and Pottier) are an established way to prove what a program costs.
- **Levin's average-case complexity** studies the same question as our score.
