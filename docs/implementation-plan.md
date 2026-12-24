# Implementation plan

This page proposes how to build Better Bound. Four things are
@ottojung's decisions, recorded in the
[website intent records](intent-records/website.md): GitHub Pages for
the front end, all data stored in the GitHub repository, CI that runs
Lean to verify submissions, and a website that only displays the
repository. He also chose to keep the records on a separate `data` branch, to
rebuild the site with the data after every change, to run the checks on
GitHub's machines, to credit points to the submitter's GitHub account,
and to leave point transfers out of the first version. Everything else
here is a proposal by Claude. The choices he made are listed at the end.

## The whole flow in one example

Alice has a faster sorting program and proofs about it.

1. **Alice submits.** She opens a pull request that adds one folder,
   `submissions/sort-bytes/alice-merge/`, with her program and proofs as
   Lean files.
2. **CI checks it, without any write access.** GitHub Actions compiles
   her files in one job. A second, separate job rechecks the compiled
   proofs with Lean's kernel, makes sure her theorems state exactly what
   the problem requires, lists the axioms they use and applies the
   problem's proof-checking budget. It produces a small verdict:
   accepted, with her certified bound S = 7.5.
3. **CI records it in the repository.** A third job, the only one allowed
   to write, reads the problem's ledger from the `data` branch, where
   the current record is 8. Since 7.5 is lower, it adds one commit to
   that branch: Alice's files go under `submissions/`, the ledger shows a
   record of 7.5, and Alice's GitHub account has 0.5 more points. It
   comments the verdict on her pull request and closes it.
4. **The website shows it.** That commit triggers a new build of the
   GitHub Pages site, which now lists the record of 7.5 and Alice's
   points.

The repository is the whole database. Every accepted submission is one
commit on the `data` branch, so Git history is the full, timestamped
record of who earned what and when. Anyone can clone the repository,
rerun the check on any submission, and recompute every ledger from the
history.

## Where everything lives

| Place | Holds | Who writes it |
|---|---|---|
| `main` branch | The Lean library, problem definitions, the CI workflows and the website's source | @ottojung, through reviewed pull requests |
| `data` branch | Accepted submissions, their verdicts and every problem's ledger | Only the recording job |
| Open pull requests | Incoming submissions, until they are checked | Anyone |
| GitHub Pages | The built website | Only the deploy job |

A proposed layout of the `data` branch:

| Path | Contents |
|---|---|
| `problems/<problem>/<version>/ledger.json` | Current record, point balances by GitHub account, list of accepted submissions |
| `submissions/<problem>/<version>/<id>/` | The submitted Lean files, exactly as checked |
| `submissions/<problem>/<version>/<id>/verdict.json` | Verdict, certified bound, points earned, the main commit whose checker accepted it, Lean and Mathlib versions, axioms used |
| `index.json` | List of problems and their current records, for the front page |

## The pieces

### 1. The Lean library, on main

A Lake project holds everything that defines the rules:

- **Machine:** registers, bit vectors, instructions, and a run function
  that counts steps.
- **Language:** the Scheme-like syntax and its translation into machine
  instructions, with reusable cost lemmas.
- **Ledger:** the record and points rule, with the conformance cases as
  checked examples.
- **Problems:** one folder per problem version, with its input type,
  correctness predicate, distribution, size cap P, proof-checking budget,
  reference program and starting record B₀.
- **Submission template:** for each problem, the exact statements a
  submission must prove: "this program is correct on every valid input"
  and "this program's score is at most S".

### 2. Submissions as pull requests

A submission is a folder of Lean files in a pull request against main.
The pull request is never merged. Once its verdict is recorded, the bot
comments and closes it, and the files live on in the `data` branch.

### 3. The verifier, in three jobs

**Running Lean on someone else's files runs their code.** Lean files can
contain macros and commands that execute arbitrary programs while the
file is being compiled. A submission could try to print a fake
"accepted", tamper with the checker, or push to the repository. The plan
keeps that code away from anything that matters:

| Job | Runs | Can write to the repository | Trusts |
|---|---|---|---|
| A. Build | Compiles the submission with Lake | No | Nothing it produces |
| B. Check | Rechecks job A's output with Lean's kernel using trusted tools, compares the statements with the template, lists axioms, applies the budget, writes the verdict | No | Only its own trusted tools |
| C. Record | Updates the ledger and commits to the `data` branch | Yes, the `data` branch only | Only job B's verdict |

Three details make this hold:

- **The workflow file must come from main, not from the pull request.**
  For an ordinary pull request from a fork, GitHub runs the workflow file
  as changed by the pull request itself, so a submitter could rewrite job
  B to say "accepted". The three jobs must therefore run under a trigger
  that always uses main's workflow file, such as `pull_request_target`.
  (GitHub has blocked that trigger on public repositories by default since
  December 2026, so the implementation uses `workflow_run` instead; see the
  [implementation notes](implementation-notes.md).)
  That trigger is safe only because jobs A and B get read-only access and
  no secrets.
- **Job B treats job A's output as plain data.** Job B rebuilds the
  trusted library itself and compares every definition the submission's
  statements rely on, such as `score` and the machine, against its own
  copy, so a submission cannot redefine what "score" means. It must load
  the compiled files without running any code from them, and step 2 of
  the order of work has to confirm that the chosen tools, such as
  lean4checker, behave that way. Job B does not reuse any cache that job A
  could have written.
- **Job C never looks at the submission as code.** It copies the
  submitted files byte for byte into the `data` branch, reads job B's
  verdict and runs the trusted ledger tool, the Lean function from the
  library compiled into a small program.

All three jobs run on GitHub's own machines, not on marceline-dev,
because they run code from strangers.

### 4. The ledger, one commit at a time

Git itself keeps the order. Job C fetches the `data` branch, computes the
new ledger and pushes one commit. If another submission was recorded in
between, GitHub refuses the push because the branch moved. Job C then
fetches again and recomputes from the newer record, so no record is ever
lost or applied twice. Submissions are recorded in the order their pushes
succeed, which is the strict order the design asks for.

GitHub's concurrency groups are not enough on their own: they keep only
one waiting run and cancel older waiting ones, which would silently drop
submissions in a burst.

A repository rule lets only the recording job push to the `data` branch,
and never with a force push, so the history cannot be rewritten.

### 5. The website on GitHub Pages

A static site in `site/` on main, plain HTML and a little JavaScript. A
deploy workflow builds it on every push to main or to the `data` branch:
it takes the site's source from main and the JSON files from `data`, and
publishes both together. The site shows:

- the list of problems, with each one's record and how many points are
  left;
- each problem's leaderboard and history;
- each submission's verdict, with links to its files on GitHub and to
  the commit that recorded it;
- a page on how to submit.

Because the data is built into the site, the browser never fetches
anything from another site, and nothing on vau.place is involved.

## Limits and risks

- **Repository size.** GitHub recommends keeping repositories well under
  a few gigabytes and refuses single files over 100 MB. Lean submissions
  are text, usually kilobytes, so even a hundred thousand submissions fit.
  Compiled files and build caches never go into the repository.
- **Busy periods.** Each submission costs a few minutes of a GitHub
  machine, mostly to fetch Mathlib's prebuilt files. Actions is free for
  public repositories, but a flood of pull requests would queue up.
  Recording takes seconds, so the push-and-retry loop rarely needs more
  than one retry.
- **Site rebuilds.** A burst of recorded submissions would trigger many
  deploys. The deploy workflow should cancel an older deploy that is still
  running, so the site catches up with one build.
- **Rate limits.** The recording job makes a handful of GitHub API calls
  per submission, far under the hourly limit of its built-in token.
- **Spam.** Anyone can open pull requests. GitHub's setting that asks a
  maintainer to approve workflow runs for first-time contributors does not
  apply to `pull_request_target`, so some limit on runs per account may be
  needed later.

## Order of work

1. **Library core.** Machine with bit vectors, step counting, the ledger
   and the conformance cases as checked examples.
2. **One toy problem end to end in CI.** Template, reference program,
   jobs A and B, verdicts kept as CI artifacts only. This is where the
   safety of job B gets tested.
3. **Recording.** Job C, the `data` branch, its repository rule and the
   push-and-retry loop.
4. **Website.** Problem pages, leaderboards, the submission guide and
   the deploy workflow.
5. **First real problem.** Sorting short lists, which also tests whether
   proofs of tight bounds are affordable.

## Steps only @ottojung can take

- Turn on GitHub Pages for the repository, served from GitHub Actions.
- Add the repository rule that only the recording job may push to the
  `data` branch, with no force pushes.

Keeping all data on GitHub removes the earlier steps of creating a
Skrynia grant, storing its key and allowing cross-site reads on
vau.place.

## Choices (all decided)

### 1. Where the data lives (decided)

@ottojung chose a separate `data` branch. Main stays code only, and only
the recording job can push to `data`. Every verdict records the main
commit whose checker accepted it, so a record always says which version
of the rules it was judged by.

### 2. How the website gets the data (decided)

@ottojung chose to rebuild the site with the data. Each recorded
submission triggers a fresh build that includes every record, so the
site is a minute or two behind the `data` branch and visitors' browsers
never call GitHub.

### 3. Where the checks run (decided)

@ottojung chose GitHub's machines. Each check runs on a fresh machine
that is thrown away afterwards, so code hidden in a submission cannot
reach his own machines.

### 4. Who a submitter is (decided)

@ottojung chose the GitHub account. Points go to the account that opened
the pull request, which GitHub itself vouches for.

### 5. Transfers of points (decided)

@ottojung chose to leave transfers out of the first version. The site
shows each account's points, and nobody can send points to another
account yet. The scoring design still allows transfers within a problem,
so a later version could add them, for example as a pull request that
the recording job accepts only from the sender's own account.
