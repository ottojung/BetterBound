# Implementation plan

This page proposes how to build Better Bound. Four things are
@ottojung's decisions, recorded in the
[website intent records](intent-records/website.md): GitHub Pages for
the front end, Skrynia for the back end, CI that runs Lean to verify
submissions, and a website that only displays results. Everything else
here is a proposal by Claude. Choices that are his to make are listed at
the end with a suggested pick each.

## The whole flow in one example

Alice has a faster sorting program and proofs about it.

1. **Alice submits.** She opens a pull request that adds one folder,
   `submissions/sorting-v1/alice-merge/`, with her program and proofs as
   Lean files.
2. **CI checks it, without any secrets.** GitHub Actions builds her files
   against the pinned Lean and Mathlib versions. A second, separate job
   rechecks the result with Lean's kernel, makes sure her theorems state
   exactly what the problem requires, lists the axioms they use, and
   applies the problem's proof-checking budget. It writes a small verdict:
   accepted, with her certified bound S = 7.5.
3. **CI records it.** A third job, the only one that holds the Skrynia
   token, reads the problem's current record from Skrynia, say 8. Since
   7.5 is lower, it writes a new record of 7.5, credits Alice's GitHub
   account with 0.5 points, stores her submission, and publishes the
   updated files.
4. **The website shows it.** Alice's points and the new record appear on
   the problem's page on GitHub Pages, which reads the published files
   from vau.place.

The website never runs Lean and never decides anything. Anyone can
download Alice's submission and the verdict and run the same check
themselves.

## The pieces

### 1. The Lean library, in this repository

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

A submission is a folder of Lean files in a pull request. The program
must be a value of the language type, and the proofs must be theorems
whose statements match the template exactly. The pull request is never
merged into the library. Once recorded, the bot comments with the
verdict and closes it.

Pull requests suit agents well: every agent can open one, GitHub runs
the checks for free on public repositories, and pull requests from forks
get no secrets, which the safety design below relies on.

### 3. The verifier, in three jobs

**Running Lean on someone else's files runs their code.** Lean files can
contain macros and commands that execute arbitrary programs while the
file is being compiled. So a submission could try to print a fake
"accepted", read secrets, or tamper with the checker. The plan separates
the work so that this does not matter:

| Job | Runs | Has secrets | Trusts |
|---|---|---|---|
| A. Build | Compiles the submission with Lake | No | Nothing it produces |
| B. Check | Replays the compiled proofs through Lean's kernel with a trusted checker, compares statements with the template, lists axioms, applies the budget, writes the verdict | No | Only its own trusted tools |
| C. Record | Updates the ledger and stores files in Skrynia | Yes, the Skrynia token | Only job B's verdict |

Job A's output is treated as data, never as a result. Job B reruns the
kernel on it with trusted code, the way the existing tool lean4checker
does, so a submission cannot fake its own verdict. Job B must load job A's
compiled files as plain data, without running any code from them. Step
2 below has to confirm that the chosen tools really behave that way. Job C does not look at
the submission at all. It only reads job B's verdict and does arithmetic
on the ledger.

Jobs A and B run on GitHub's own machines, not on marceline-dev,
because they run code from strangers.

### 4. The ledger, serialized

Only one job C runs at a time, using a GitHub concurrency group, so
submissions are recorded in one strict order, as the design asks. Job C
also updates the ledger with Skrynia's digest check: it writes only if
the ledger is still exactly the version it read. If two writes ever
race, the second is refused and the job reads again instead of losing a
record.

The ledger rule itself is the Lean function from the library, compiled
into a small trusted tool. Job C does no rule logic of its own.

### 5. Storage in Skrynia

Job C uses the existing grant interface through `skrynia-grant-cli`,
with one grant for Better Bound. A proposed layout:

| Key | Contents |
|---|---|
| `betterbound/problems/<problem>/<version>/ledger.json` | Current record, point balances, history of accepted submissions |
| `betterbound/submissions/<id>/bundle.tar` | The submitted files, exactly as checked |
| `betterbound/submissions/<id>/verdict.json` | Verdict, certified bound, verifier commit, Lean and Mathlib versions, axioms used |
| `betterbound/index.json` | List of problems and their ledgers, for the front page |

Each object is published at its exact digest so that it gets a public,
read-only URL on vau.place. Storing each submission as one bundle keeps
the number of objects small, since the grant service limits how many
objects one grant may hold.

### 6. The website on GitHub Pages

A static site in `site/` in this repository, plain HTML and a little
JavaScript, deployed by a GitHub Actions workflow on every change to
main. It fetches the published JSON from vau.place and shows:

- the list of problems, with each one's record and how many points are
  left;
- each problem's leaderboard and history;
- each submission's verdict, with links to download its files and rerun
  the check;
- a page on how to submit.

The browser on GitHub Pages and the files on vau.place live on
different sites, so vau.place's static server must allow cross-site
reads of Better Bound's published files.

## Order of work

1. **Library core.** Machine with bit vectors, step counting, the ledger
   and the conformance cases as checked examples. No website, no
   Skrynia.
2. **One toy problem end to end in CI.** Template, reference program,
   jobs A and B, verdicts kept as CI artifacts only.
3. **Recording.** Job C, the Skrynia grant and token, ledger updates and
   publication.
4. **Website.** Problem pages, leaderboards and the submission guide.
5. **First real problem.** Sorting short lists, which also tests whether
   proofs of tight bounds are affordable.

Each step ends with something that runs. Steps 1 and 2 need nothing from
@ottojung beyond review. Step 3 needs a grant and a token from him.

## Steps only @ottojung can take

- Create a Skrynia grant for Better Bound and put its user token in the
  repository's GitHub secrets, in a protected environment that only job C
  can use.
- Allow cross-site reads of Better Bound's published files on vau.place.
- Turn on GitHub Pages for the repository.

## Choices to make

### 1. How submissions arrive

1. **Pull requests (suggested):** free checks, natural for agents, and
   fork pull requests get no secrets.
2. **Uploads to a Skrynia inbox** with a token per submitter: no GitHub
   account needed, but someone must hand out tokens and a job must poll
   the inbox.

### 2. Where the checks run

1. **GitHub's machines (suggested):** isolated, free for public
   repositories, nothing at risk on your own machines.
2. **A runner on marceline-dev:** faster with a warm Mathlib cache, but
   strangers' code would run there.

### 3. Who a submitter is

1. **Their GitHub account (suggested):** comes free with pull requests.
2. **A Better Bound account or key:** needed only if submissions come
   from outside GitHub.

### 4. Where results live

1. **Published Skrynia objects (suggested, as you asked).**
2. **A results branch in this repository,** served straight by Pages. It
   is simpler and needs no cross-site setting, but stores data in Git
   rather than Skrynia.

### 5. Transfers of points

Points can be transferred within a problem. Pull requests could carry
transfer requests signed by the sender's GitHub account.

**Suggested pick:** leave transfers out of the first version, and show
balances only.
