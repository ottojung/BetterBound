# Attacks

What somebody could do to get a record they did not earn, or to stop everyone else, what happens
when they try, and what stays possible. CI tries those with a test again on every change.

The whole system stands on one rule: **nothing that a contributor's machine says is believed.** A
record needs a proof that two kernels accept, checked by our own check workflow on one of GitHub's
machines, and GitHub's signature that says so.

## Getting a record without earning it

| Attack | What happens | Test |
|---|---|---|
| A proof with a hole in it: `sorry`, a new axiom, `native_decide`, an unsafe or partial definition | Turned down. Only Lean's three standard axioms are allowed. | `test-submissions`, `test-hostile.py` |
| Prove something about another program than the one in `program.scm`, such as one that is on the board | Turned down. The checker reads `program.scm` and writes the statement about it itself. | `test-submissions` |
| Give the number in the bound another meaning, so that a certificate reads `1` and proves `13` | Turned down, for the same reason. | `test-submissions` |
| Redefine what a certificate or a problem is, or import a library of one's own | Turned down. The statement comes from our modules. | `test-hostile.py` |
| Change the compiled text after Lean made it | Turned down by the kernels. The text is all they read. | `test-hostile.py` |
| Call our check from a branch, tag or pull request where the files around it are different | Only results signed by the check on `main` count. | `test-verify.py` |
| Run part of the check on a machine of one's own and hand the signing job a false answer | The signing job finds everything out for itself and takes nothing from other jobs but the compiled text. | `test-check-workflow.py` |
| Use a signed result again, for another file, problem, account or commit, or from another version of the checker | Turned down. | `test-verify.py` |
| Rename an account and take over somebody's old name, with the points under it | The new owner of a name gets a line of its own. | `test-ci.py` |
| Take somebody's program as soon as it is pushed, and hand it in as one's own | Whoever pushed first goes first, by the time at which GitHub created the run. A result that takes a record waits while an earlier check for the problem is still running. This needs the author's pull request to be open, so the guides say to open it at once. | `test-ci.py` |
| Be the first on a new problem, with a needlessly high bound, and then collect the points below it | Allowed, and worth little: anybody can lower a high bound at once, and points belong to one problem only. The first submission itself earns nothing. | `test-ledger.sh` |
| Win a yes-or-no problem by trying the likely inputs in the proof, or any problem with a table of answers | The likely inputs are chosen too many or too large for that; see [adding a problem](adding-a-problem.md#before-it-goes-live). | |

## Getting around the prices

Each of these was tried on the language before it was used.

| Attack | What happens |
|---|---|
| Do useful work with what is free: constants, calls, `let*`, `begin` | [Proved](../BetterBound/Prices/Free.lean) to be useless. A run without a step changes nothing and gives back a constant. |
| Pack data into a huge number and work on all of it with one sum | The sum costs a step for each binary digit. |
| Let short procedures that call the one above twice repeat a paid step many times | Every repetition is paid. Only the counting of the loop is saved, about as much as writing some rounds out by hand. |
| Hide other code in a comment, so that people see a different program from the one that is proved | A program holds plain ASCII characters only. |
| Hide a table in a long number | Its digits count towards the 1,000 words. |
| Find two Schemes that disagree about a program | CI runs about 3,000 programs, many of them random, in Lean and in two ordinary Schemes, and all answers have to agree. The rules refuse programs whose answer depends on the order in which arguments are worked out. |

Saving a small part is possible and fine: rounds written out by hand, constants in place of names,
counting down to 0. Everybody can do it.

## Stopping everyone else

| Attack | What happens | Test |
|---|---|---|
| Thousands of submissions that need checking | Checks run on the contributor's own GitHub account and use up its time, not ours. | |
| A program that never ends, or a proof that keeps the kernels busy for hours | It stops at the problem's budget or at the time limit of the job, on the contributor's account. | `test-submissions` |
| Thousands of pull requests | One run at a time does a fixed amount of work. Every account gets a look before anybody's second one, in random order, and those over ten per account are closed. | `test-ci.py` |
| Many accounts, each with ten pull requests that wait | Those that wait take every second look, so other ones keep moving. | `test-ci.py` |
| Checks that never end, to keep the recording waiting for them | A run waits ten minutes at most. | `test-ci.py` |
| Making the bot write comment after comment | It says three times at most what is wrong with a check. | `test-ci.py` |
| Huge files | Turned down: 200,000 bytes for both files together. | `test-ci.py` |
| Endless results that change nothing, or endless tiny improvements | There is a [daily limit](submitting.md#waiting-your-turn). The first 50 results a day that lower a record by 1% are never held up. | `test-ci.py` |
| Bounds with a thousand digits, to make the exact sums of points endless | They count towards the lower daily limit. | `test-ci.py` |
| Damaged records | They are not published, and earlier states can be [brought back](implementation-notes.md#when-the-records-are-damaged). | `test-ci.py` |
| A flood of visitors | The site is a set of files that GitHub Pages serves. It has no server of ours to bring down. | |

## What stays possible

- **A big enough crowd still causes delay.** With hundreds of accounts, an honest pull request can
  wait hours. The owner can limit who may open pull requests for a while (Settings, Moderation
  options, Interaction limits), or pause the recording in `config/submissions.json`. What waits
  stays in the queue.
- **GitHub is trusted**: its machines, its signatures and its record of who opened what. So are
  Lean's kernel or con-ron (both would have to be wrong in the same place), the download of Lean,
  and Mathlib's published build.
- **The compile runs the contributor's code**, so the compiled proof could come from another
  source than the published `proof.lean`. The bound is still proved about the published program,
  and `scripts/reproduce.sh` shows whether a source gives the same text. If a published proof
  holds no proof, only code that fetches one, the owner can take the record back
  (`scripts/ci/take_down.py`).
- **A check that is kept running holds up a record** on its problem for up to an hour, if it was
  started before the record's own.
- **Somebody can use two accounts**, or improve a program from the boards a little. The second is
  allowed and welcome.
- **Pull requests that use this repository's machines.** One that changes something outside
  `submissions/` starts the tests. So GitHub asks for the owner's approval before anything from
  outside runs (Settings, Actions, General: "Require approval for all external contributors").
  Submissions need no approval, because nothing of theirs runs here.
