# Implementation notes

How the code does what the [specification](specification.md) says, how to change it, and what its
limits are. What is here and in no [intent record](intent-records/) is a choice made while
building, and can be changed.

## Where the code is

| Path | What it is |
|---|---|
| `BetterBound/Language.lean` | Values, expressions, and `eval`, which runs a program and counts its steps. |
| `BetterBound/Scheme.lean` | The rules for programs (`Program.valid`) and their length (`Program.size`). |
| `BetterBound/Reader.lean`, `Text.lean` | Reading a program from its text and explaining a broken rule; printing it, and `prelude`, the R5RS definitions of the two conversions. |
| `BetterBound/Rules.lean` | The rules for proofs, and the tactics `enter` and `step`. |
| `BetterBound/Data.lean` | Inputs and answers as values. |
| `BetterBound/Prices/` | Why the prices are fair (`Digits.lean`), and that nothing useful is free (`Free.lean`). |
| `BetterBound/Machines/` | [How the steps compare to known machines](known-machines.md). |
| `BetterBound/EveryInput.lean` | Running a program on every input of a small problem. |
| `BetterBound/Behaves.lean` | What a problem can ask of a program beyond right answers. |
| `BetterBound/Problem.lean` | Problems, scores, and `Certified`, the statement that every submission proves. |
| `BetterBound/Certify.lean` and what it imports | From a bound on the steps to a bound on the average. |
| `BetterBound/Library/` | Lemmas that a submission can use. |
| `BetterBound/Ledger.lean` | The rule for records and points. |
| `BetterBound/Problems/` | The problems; see [adding a problem](adding-a-problem.md). |
| `BetterBoundTests/` | What single expressions cost, the conformance cases about points, and what the reader says about broken programs. `lake build` checks them. |
| `Tools/` | The checker `bb-check`; `bb-export`, which writes a compiled proof as text; `bb-ledger`, which records; `bb-steps`, which runs programs for the comparison with other interpreters. |
| `test-submissions/` | Submissions that the checker must accept or turn down. |
| `test-data/` | A few boards as the data branch has them, for the tests of the website. |
| `.github/workflows/` | `ci.yml` (tests), `submit.yml` (runs in a contributor's fork and calls `check.yml`), `submissions.yml` (records results), `pages.yml` (website), `wake.yml` (starts `submissions.yml` again if it stopped). |
| `scripts/` | `submit.sh` and `check-submission.sh` for contributors, `problem-facts.py`, the scripts of the workflows in `ci/`, and the tests. |
| `site/`, `scripts/site/` | The website and what builds it. |
| `config/` | The limits on taking in submissions, the pause switch, and whether the trial before the public launch is on. |

Everything that a proof about steps needs uses only Lean's core library. Mathlib is needed for the
averages.

There is no program for a problem here and no proof about one. They are all on the `data` branch,
where they came in as submissions. The library's own lemmas are of two kinds. Those in
`BetterBound/` and `Library/` are for submissions, and the check sends every one that a submission
uses through both kernels, along with the submission. `Machines/` and `Prices/` back up what the
design says, and nothing uses them. CI does not look at them. To check them:

    lake exe cache get && lake build BetterBound.Machines.Examples BetterBound.Prices.Digits BetterBound.Prices.Free

## Changing something

Run these before a pull request:

    lake build                                   the library and the checker
    lake build BetterBoundTests                  what expressions cost, and the points
    python3 scripts/problem-facts.py NAME        the facts about a problem that changed
    scripts/test-checker.sh                      the checker, on test-submissions/
    scripts/test-ledger.sh                       the recording tool
    node scripts/site/test.mjs                   the website

CI (`ci.yml`) tests the tools and the website, in four jobs that run side by side. It checks no
proof on a board: that is done in the contributor's fork. What a job builds is kept under a name
that is a hash of its sources, and used again until one of them changes:

- **Taking in submissions** needs only `bb-ledger`.
- **Website and language** compares the website's interpreter, ordinary R5RS Schemes and Lean, and
  needs only `bb-steps`. It also looks at fifty boards as they are on the `data` branch, the newest
  among them: whether each starting program does what the problem's page says.
- **Changed problems** compiles the problems whose files changed, and compares their entries in
  `site/problems.json`. Of the problems that build on a shared file that changed it takes ten.
- **Checker** runs `bb-check` on submissions made to test it. The whole job is skipped while
  everything that it reads is as it was when it last passed. `scripts/test-check-workflow.py`
  makes sure that its list of files is complete.

So a change to a text is through in about a minute, and a change to the language in about six. If
nothing is kept, everything is built again, and only the time differs. No job goes through all
problems or all boards, so this stays the same with thousands of them.

GitHub keeps what a pull request leaves behind apart from what `main` and other pull requests
read, so nobody can put a changed tool there for others. `check.yml` keeps nothing.

A change to the design changes the intent record, the specification, the conformance case that
shows it and the page that explains it, all together. [AGENTS.md](../AGENTS.md) has the rules.

A change to a problem or to the prices that could make a record untrue needs a new problem with a
new name. `scripts/close-problem.py` closes the old board: it moves the problem to
`site/closed.json`, with the date, the reason and the problem that takes its place. Its ledger and
submissions stay, and its page shows them.

On launch day, set `trial` to false in `config/site.json` and take the sentence about it out of
`README.md`, `CONTRIBUTING.md` and `docs/submitting.md`.

## How a submission is checked

The check runs in the contributor's own fork, on their GitHub account. Their `submit.yml` calls
`ottojung/BetterBound/.github/workflows/check.yml@main`. Because that is a workflow called by
name, GitHub's signature names our file and the commit of it that ran, and the caller can change
nothing inside it. It has three jobs:

- **Identify** finds the submission and the commit of the check.
- **Compile** compiles `proof.lean` and writes its declarations as text with `bb-export`. This is
  the only place where the contributor's code runs. The job may only read, and cannot sign.
- **Check and sign** runs on another machine, finds everything out for itself and takes nothing
  from the other jobs but the compiled text. It builds `bb-check` from our repository, runs it,
  and signs the verdict with `actions/attest`.

`bb-check` never loads a compiled file of the submission. It:

1. reads the text with an ordinary JSON reader and rebuilds every declaration from it. Anything
   out of order is refused;
2. loads only our own modules that the text names, from its own build;
3. reads `program.scm` with the same reader that Lean uses, and writes the statement
   `Certified <problem> <that program> NUM DEN` itself;
4. sends every declaration to Lean's kernel, within the problem's budget, and has it confirm that
   `Submission.certificate` proves this statement. A declaration that takes a name of our library
   is refused;
5. collects the axioms behind the statement and accepts only `propext`, `Classical.choice` and
   `Quot.sound`;
6. hands the statement and everything it uses, our library included, to the second kernel,
   con-ron, a Rust port of the verified kernel con-leche. It comes with the pinned Lean.

The text of the submission can give `5` or `Certified` another meaning, or prove something about
another program. None of that helps, because the statement that counts is written in step 3.

`scripts/test-hostile.py` feeds the checker broken and hostile texts, and
`scripts/test-second-checker.lean` shows that con-ron refuses a false theorem that never went
through Lean's kernel.

**The budget** counts kernel heartbeats, Lean's measure of the memory that the kernel asks for, in
thousands. It does not depend on the machine. It hardly sees arithmetic on huge numbers. What
stops a proof that lives on that is the time that the job may take.

**Small problems.** `everyInput.certify (by decide +kernel)` has the kernel run the program on
every input. It is a proof like any other: the same statement, both kernels, the three axioms.
`scripts/try-program.mjs --proof` and the problem's page only find out the average and write the
file, and the script refuses more than 300,000 steps over all inputs, because Lean needs minutes for
them. A mistake there could write a proof that is turned down, but never one that is false. A run stops when it goes `Listing.depth` deep, so a program that never ends
fails.

## Taking in submissions

`submissions.yml` runs every few minutes by the clock. No act of a stranger starts it. For each
open pull request, `scripts/ci/verify.py` accepts a signed result only if

- GitHub signed it, on one of its own machines, and the signer is our `check.yml` on `main`;
- the fork belongs to the account that opened the pull request, by its number and not by its name;
- the signed files are the pull request's, byte for byte, at the same path;
- everything that decides a verdict is the same at the signing commit as on `main` now: the checker,
  the library, and the problem's own files. A change to another problem does not matter.

Then `bb-ledger` works out the points, and the files, the verdict, GitHub's signature and the
ledger go to the `data` branch in one commit. The website is built again from there. Nobody writes
a record by hand.

A run fetches every ledger, but only the names of the submissions' files, and after a record it
checks the one board that changed. The website's build goes through all boards
(`scripts/ci/databranch.py`, `scripts/ci/records.py`).

One run does a fixed amount of work, however many pull requests there are: `looksPerSweep` looks,
for ten minutes at most. Every account's first pull request comes before anybody's second, and
otherwise the order is random. Every pull request ends with a comment, recorded or turned down,
and closed. Only these wait:

| Waits for | Until |
|---|---|
| Its check | There is a signed result. If the check never started or ended without a result, a comment says what to do, three times at most. After `waitDays` days the pull request is closed. |
| The daily limit | An account gets `mostPerAccountPerDay` recorded a day. Of those that lower the record by less than 1%, or have a bound with more than 100 digits, it gets `perAccountPerDay` a day. All together get `othersPerDay` a day that do not beat the record. Long fractions count because points are exact sums, which grow with every one. The owner has no limit. |
| Others that came first | A result that takes a record waits while another pull request for the problem was not looked at yet, or has a check that was started earlier and still runs. This ends an hour after the result was signed. |
| The pause | `paused` is true in `config/submissions.json`. |

When several accepted ones come together, the one whose check was started first is recorded first,
by the time at which GitHub created the run. A run that took more than three hours counts from its
signature.

`scripts/test-ci.py` plays all this against a stand-in for GitHub, with a crowd of 800 pull
requests among others.

GitHub turns off the clock of a repository that saw no change for 60 days. So every 20 days a run
renews it. `wake.yml` has a clock of its own and starts `submissions.yml` when that has not run
for a quarter of an hour.

## When the records are damaged

Every change to the records is a commit on the `data` branch, and a ruleset forbids deleting the
branch or rewriting it, so every earlier state is still there. Before the website is built,
`scripts/ci/check_data.py` plays every ledger again from its starting record and compares it with
the files. If something does not add up, the build stops and the site that is already published
stays.

To bring good records back, run `python3 scripts/ci/check_data.py DIR` on a checkout of `data` to
see what is wrong, `git revert` the commits that caused it, push, and start the Website workflow
by hand. A submission that such a revert takes out can be recorded again: reopen its pull request,
and the next run finds its signed result.

A record that turns out to be false is taken off with `scripts/ci/take_down.py`, which judges
every other result on that board again as if the false one had never been there. The commit says
why. Repair the checker first.

## Programs as Scheme files

Every program on the website can be downloaded as one R5RS file: a comment that says what it is
and how to call it, the definitions of the two conversions, and the program (`Program.file` in
`Text.lean`). CI runs these files and many small programs in chibi-scheme's strict R5RS mode and in Guile, and
compares the answers with those that Lean gives. One difference is known: R5RS does not promise
whole numbers of any size. The Schemes that people use have them.

## The website

The site is a set of static files that GitHub Pages serves. `scripts/site/build.py` puts all
records into it, so a visitor's browser asks GitHub for nothing. The records are in many files, and
a page is made from those that it shows (`site/js/data.js`): one with a line for each problem for the list,
one for each board, and one for each hundred programs. Pages that show long lists draw the first rows and
make the others when somebody asks for them (`site/js/long.js`).

Every problem and every other page has an address and a file of its own, such as `/problem/prime/`.
`site/js/pages.js` makes the pages, twice with the same code. The build writes each one down
(`scripts/site/pages.mjs`, with `scripts/site/page.html` around it), with its title and its description
for search engines and link previews, and lists them all in `sitemap.xml`. In the browser `site/js/main.js`
makes the page again and puts it in place only if it came out differently. That is so where the address
has a choice in it: a search (`/problems/?q=sort`), a problem on the pages Agents and Submit
(`/submit/?problem=prime`) or a submission (`/problem/prime/?submission=<id>`). Submissions have no files
of their own, because tens of thousands of them would bring the site near the limits of GitHub Pages.
All addresses are written in `site/js/address.js`. A link inside the site that leads nowhere fails the
website's test.

`scripts/scale/test.py` sees to it that this stays quick. It records submissions and builds the website
with 5,000 made-up problems and 50,000 made-up submissions, and fails when a step gets slow or a file
large. `.github/workflows/scale.yml` runs it every week, and after a merge that changes the scripts it tries
out. Before such a merge, run it yourself. `scripts/scale/test.py 500 5000` takes a quarter of a minute.

Its address is `url` in `config/site.json`, and the same in `scripts/submit.sh` and the guides. The
domain itself is set in the repository's settings (Settings, Pages, Custom domain), because GitHub
reads no `CNAME` file when a workflow publishes the site. The old address, on github.io, then sends
visitors on to it. It is left in one name only, that of the signed check results (`TYPE` in
`scripts/ci/verify.py`): the records so far are signed with it.

- **Facts about problems** come from `site/problems.json`, which `scripts/problem-facts.py`
  writes, and words from `site/words.json`. Every problem has every field in both, and no page
  asks which kind of problem it is.
- **Running a program** happens in the visitor's browser. The page has its own reader and
  evaluator in JavaScript, and one reader for the inputs of all problems, which works them out as
  expressions of the language. CI compares the JavaScript with Lean, on a few programs from
  the boards and on many small ones: every answer, step count and error has to agree. A run has a limit on time,
  because a program can call itself forever without a step. Until the problem's program is in the box,
  nothing can be typed or run there. The browser keeps only what the visitor wrote.
- **Right answers** come from a program that is proved right: the record's, or the one that the
  board started with. The page says that it can't tell if that takes too long, if there is no such
  program yet, or if the answers differ and the problem can have several right ones.
- **The agent and model** in the first lines of `program.scm` are read by `scripts/made_with.py`
  alone. They are untrusted text: 40 characters at most, from a set without markup, never made a
  link, and not repeated in the files for agents.
- **For agents** there are `agents.txt` and `agents/<id>.txt`, written from the same data by
  `scripts/site/agent_text.py`. With more than a hundred problems, `agents.txt` names a few to
  start with and a list for each topic, `agents/topic/<topic>.txt`.

## Known limits

- **The compiled text may come from another source** than the published `proof.lean`, because the
  compile runs the contributor's code. What it says is still proved about the published
  `program.scm`. `scripts/reproduce.sh` compiles a recorded submission again and compares.
- **A term that is nested millions of levels deep** could crash the checker. A crash gives no
  verdict, and nothing is recorded.
- **Proofs in one file.** A proof has to fit into one `proof.lean`, and the two files have at most
  200,000 bytes together.
- **Lean and Mathlib are pinned** to exact versions. Each verdict names them, and the commit of
  `main` that checked it, so an old check can be repeated. Moving to other versions leaves the
  records in place.
- **Speed.** Lean's kernel runs a few thousand steps a second, so all inputs of a small problem
  can take half a minute.
