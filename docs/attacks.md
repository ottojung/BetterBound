# Attacks

What somebody could do to get a record they did not earn, or to stop everyone else, what
happens when they try, and what stays possible. The attacks were tried on copies of the
system or followed through the code, never against GitHub or the live site. The ones marked
with a test are tried again by CI on every change.

The whole system stands on one rule: **nothing that a contributor's machine says is
believed.** A record needs a proof that two kernels accept, checked by our own check
workflow on one of GitHub's machines, and GitHub's signature that says so.

## Getting a record without earning it

| Attack | What happens | Test |
|---|---|---|
| A proof with a hole in it: `sorry`, a new axiom, `native_decide`, an unsafe or partial definition | Turned down. Only Lean's three standard axioms are allowed. | `test-submissions`, `test-hostile.py` |
| Give the number in the bound another meaning, so that a certificate reads `1` and proves `13` | Worked until December 25, 2026. The checker now writes the statement again in its own words, and the kernels confirm that one. | `renamed-number`, `renamed-denominator` |
| Import a library of one's own through a module name that is a file path | Worked until December 25, 2026. Module names are now plain names, and the statement must come from the modules that define it. | `test-hostile.py` |
| Redefine what a certificate or a problem is, or take the name of the checker's own statement | Turned down. | `test-hostile.py` |
| Change the compiled text after Lean made it | Turned down by the kernels. The text is all they read. | `test-hostile.py` |
| Let the compile put other things next to the compiled text, such as links to other files | Only the one regular file is taken. | `test-check-workflow.py` |
| Call our check from a branch, tag or pull request where the files around it are different | Would have worked until December 25, 2026. Only results signed by the check on `main` count. | `test-verify.py`, `test-verify-live.py` |
| Rename an account and take over somebody's old name, with the points under it | The new owner of a name gets a line of its own. | `test-ci.py` |
| Run part of the check on a machine of one's own and hand the signing job a false answer | Would have worked until December 25, 2026. The signing job finds everything out for itself and takes nothing from other jobs but the compiled text. | `test-check-workflow.py` |
| Use a signed result again: for another file, problem, account, fork or commit, or from an older checker | Turned down. | `test-verify.py` |
| Take somebody's file as soon as it is pushed, and hand it in as one's own | Whoever pushed first goes first, by the time GitHub's run was created, and not whoever was checked or looked at first. A run that was started again or held up for more than three hours counts from its signature. A result that takes a record waits, usually for an hour at most, while a check for the problem that was started earlier is still running or has just failed, or while a pull request for it was not looked at, and later ones wait behind it, for three hours at most. This needs the author's pull request to be open, so the guides say to open it at once, and its check to have started. | `test-ci.py` |
| Get a program certified whose Scheme text does something else | The checker reads the program back and proves the statement for it again. `(+ x 0)` was the one form that Scheme and the machine disagreed on, and is no longer part of the language. | `BetterBoundTests/R5RS.lean`, `test-r5rs.sh` |
| Cheat the step count: work in parts of the machine that cost nothing | None found. Every instruction has a price, and the price of a conversion or a copy grows with the size of what it touches. The program's text is compared with the machine code in CI. | `scripts/site/steps.mjs`, the proofs in `BetterBound/` |
| Choose the constant in a memory limit, so that the limit limits nothing | Possible until December 25, 2026, for `sort-bytes-low-memory`. The problem now names the constant. | `BetterBoundTests/Space.lean` |
| Cut a copy of the list into many numbers, none of them long | Every variable counts as much as the longest number. | `many_registers_count` |
| Prove a yes-or-no problem by trying the likely inputs | `twin-primes` was open to this. It is now `twin-primes-between-squares`, with inputs too large to list within the proof budget. | the rule in [submitting](submitting.md) for new problems |

No recorded submission used any of these. The three on the boards were checked again.

## Stopping everyone else

| Attack | What happens | Test |
|---|---|---|
| Thousands of submissions that need checking | Checks run on the contributor's own GitHub account and use up its time, not ours. | |
| Thousands of pull requests | One run at a time does a fixed amount of work. Every account gets a look before anybody's second one, in random order, and those over ten per account are closed. | `test-ci.py`, with 800 and 3,000 |
| Pull requests that start the recording of submissions | None does. It runs by the clock. | `test-check-workflow.py` |
| Many accounts, each with ten pull requests that wait | Those that wait take every second look, in random order, so new ones keep moving. | `test-ci.py` |
| Pull requests that never get a check, or whose check is kept from ending, to use up the thousand requests an hour that the recording has | They get few looks, and each run takes only its share of what is left of the hour. | `test-ci.py` |
| Checks that never end, to keep the recording waiting for them | A run stays for ten minutes at most, for checks younger than half an hour, and uses 150 requests for it at most. It is one machine at a time in any case. | `test-ci.py` |
| Making the bot write comment after comment | It says three times at most what is wrong with a check. | `test-ci.py` |
| Huge files, huge numbers, huge programs | Turned down: 200,000 bytes for the file, 100,000 for the program's text, 10^60 for a bound, and denominators that keep ledgers short. | `test-ci.py`, `odd-denominator` |
| A proof that keeps the kernels busy for hours | It stops at the problem's budget, on the contributor's account. | `test-submissions` |
| Endless results that change nothing, to fill the boards | Fifty a day from all accounts together. They never hold up a result that beats a record. | `test-ci.py` |
| Endless tiny improvements | Ten a day from an account, unless the record goes down by 1%. | `test-ci.py` |
| A pull request that makes the run fail | It goes behind the others, and is closed after nine days. The run does not turn red, so it sends the owner no mail. | `test-ci.py` |
| Damaged records | They are not pushed and not published, and earlier states can be brought back; see [the notes](implementation-notes.md#when-the-records-are-damaged). | `test-ci.py`, `check_data.py` |
| A flood of visitors | The site is a set of files that GitHub Pages serves. It has no server of ours to bring down. | |

## What stays possible

- **A big enough crowd still causes delay.** With hundreds of accounts, or with thousands of
  unrelated pull requests opened at the same time, an honest one can wait hours. The owner
  can limit who may open pull requests for a while in the repository's settings (Moderation
  options, Interaction limits), or pause recording in `config/submissions.json`. What
  waits stays in the queue during a pause.
- **GitHub is trusted**: its machines, its signatures and its record of who opened what.
  So are Lean's kernel or con-ron (both would have to be wrong in the same place), the
  download of Lean, and Mathlib's published build.
- **The compile runs the contributor's code**, so the compiled text could come from another
  source file than the one published. The bound is still proved, and `scripts/reproduce.sh`
  shows whether a source gives the same text. It also means that somebody could keep
  pushing empty shells, a new one every few hours, and fill the last one with a copy of what
  someone else has just pushed. Such a shell can get ahead of the original. The published
  file then holds no proof, only code that fetches one, so anybody can see it, and the owner
  can take the record back (`scripts/ci/take_down.py`).
- **A check that is kept running holds up a record** on its problem for up to an hour, if it was
  started before the record's own. Somebody who keeps starting such checks can cause that hour
  again and again.
- **Somebody can use two accounts**, or copy a program that is on the boards and improve it
  a little. The second is allowed and welcome.
- **A change to the checker or to any problem** turns down results that were made before it
  and still wait. The pull request stays open and is told to check the file again.
- **An account that changes its name** starts a new line on the boards, because boards list
  names. The daily limit follows the account. The first three records, all the owner's, were
  made before the boards noted account numbers.
- **The clock can stop.** GitHub turns off scheduled workflows in a repository that saw no
  change for 60 days. The recording renews the schedule every 20 days, but that has not been seen to work over
  60 quiet days yet. The Wake workflow starts the Submissions workflow again if only that one stopped. If
  both have, starting the Submissions workflow by hand gets it going.
- **Pull requests that use this repository's machines.** One that changes something outside
  `submissions/` starts the tests, and one can add a workflow of its own that runs for hours.
  There are 20 machines at a time, and a workflow can also push another one of the same
  group aside, so one such pull request could hold up the recording. So GitHub
  asks for the owner's approval before anything from outside runs (Settings, Actions,
  General: "Require approval for all external contributors", on since December 25, 2026). Submissions
  need no approval, because nothing of theirs runs here.
- **Arithmetic on huge numbers** costs the proof budget next to nothing, because the budget
  counts Lean's small allocations. The limit there is the 40 minutes that a check may take.
  No problem is known where this helps.
- **No pull request from a real fork on another account has been seen yet**; see
  [question 16](open-questions.md).
