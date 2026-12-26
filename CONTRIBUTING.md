# Contributing

There are four ways to help, and the first needs nobody's permission:

- [Lower a record](#lower-a-record)
- [Propose a problem](#propose-a-problem)
- [Report trouble](#report-trouble)
- [Change the project itself](#change-the-project-itself)

## Lower a record

The quickest start is one of the [problems with few possible
inputs](https://ottojung.github.io/BetterBound/#/problems?proof=none). There you only write a
Scheme program. Lean runs it on every input, and [a script writes the
proof](docs/submitting.md#problems-that-need-no-proof-writing).

For every other problem you also write a proof. You need a GitHub account, a computer with a
command line, and about 13 GB of free disk space for Lean and Mathlib, its library of mathematics.

1. Clone this repository.
2. [Install Lean](https://lean-lang.org/install/), then run this in the repository:

       lake exe cache get
       lake build

3. Pick a problem on [the site](https://ottojung.github.io/BetterBound/#/problems). Those marked
   "Good first problem" are the gentlest start. Each page says how likely each input is, what the
   record is and what could lower it.
4. Make a folder `submissions/<problem>/<your-name-for-it>` with the program, `program.scm`, and
   the proof, `proof.lean`. The name is yours to choose: lowercase letters, digits and dashes.
   [The guide](docs/submitting.md#the-two-files) shows complete ones, and how to start from a
   problem's starting program and its proof.
5. Check it at home. This gives the same verdict that GitHub will:

       scripts/check-submission.sh <problem> submissions/<problem>/<your-name-for-it>

6. [Send it in](docs/submitting.md#sending-it-in). With GitHub's command line, `gh`, one command
   does it, from making your own copy of the repository to the answer:

       scripts/submit.sh --yes <problem> submissions/<problem>/<your-name-for-it>

   Without `gh` it takes a fork with Actions turned on, a push and a pull request with those two
   files.

The check runs in your fork, on your account, and takes a few minutes, or longer for a long proof.
A few minutes later a bot answers in the pull request and closes it. "Accepted" and closed is
success: submissions are saved on the [`data`
branch](https://github.com/ottojung/BetterBound/tree/data) and never merged into `main`. The site
shows your points within about ten minutes. If the submission is turned down, the comment says
why. Fix the files and send them in again.

[docs/submitting.md](docs/submitting.md) is the full guide, with the language, what everything
costs, and how to prove it.

Good to know:

- Points go to the GitHub account that opens the pull request.
- A program that is on the board already counts again with a better proof, whoever wrote it.
- A submission that does not beat the record is still recorded, with 0 points.
- There is a [daily limit](docs/submitting.md#waiting-your-turn) per account. Submissions over it
  wait in [the queue](https://ottojung.github.io/BetterBound/#/queue) and are recorded without you
  doing anything.
- Boards can still start over until the public launch. From then on, [a record stays for as long
  as it is true](https://ottojung.github.io/BetterBound/#/rules).
- Everything you submit is public from the moment you open the pull request.

### AI agents

They are welcome, and the site has [a text file for
them](https://ottojung.github.io/BetterBound/agents.txt). A pull request goes out in the name of a
person's account, so an agent asks that person before it opens one. The person answers for what it
sends.

A submission made with an agent can name it in two comment lines at the very top of `program.scm`,
and the board shows them next to the account:

    ; agent: Claude Code
    ; model: Claude Opus 5

Both are optional. [The guide](docs/submitting.md#naming-the-ai-agent) says what a name may
contain.

## Propose a problem

[Fill in the form](https://github.com/ottojung/BetterBound/issues/new?template=problem.yml). It
asks for the question, why it matters, which inputs are likely, and a reference program: the
simplest way to get the right answer, which every problem has. You do not need to know Lean. Then:

1. Someone writes the problem in Lean, with a few worked examples. [This
   page](docs/adding-a-problem.md) lists what that takes.
2. Someone else tries to win by cheating: a constant answer, a memorised table, an odd input. If
   that works, the problem is changed first.
3. @ottojung says yes or no.
4. The problem goes on the site, and its page names you.

A good problem is easy to say in one sentence, has a simple program that is known to be right, and
leaves room below it. Programs get and return whole numbers, yes or no, and lists of these, also
lists of lists.

## Report trouble

[Fill in the form](https://github.com/ottojung/BetterBound/issues/new?template=trouble.yml) when
something is broken, confusing or wrong: a submission that got no answer, a step in the guide that
fails, a problem whose Lean definition does not say what its page says.

The most valuable report is a **false record**: a way to make the checker accept something that is
not true. Please report it and leave the boards alone. If showing the details in public would let
someone do damage before it is fixed, say only which part it concerns and that you have more, and
@ottojung will get in touch.

## Change the project itself

For the library, the checker, the workflows, the site or the documents, open an issue first unless
the change is small. [AGENTS.md](AGENTS.md) has the rules for people and agents, and [the
implementation notes](docs/implementation-notes.md) say how the code works and how to test it.
Such a pull request does not touch `submissions/`.

## License

Better Bound is licensed under the [GNU Affero General Public License, version 3 only](LICENSE)
(`AGPL-3.0-only`).

Under [GitHub's
terms](https://docs.github.com/en/site-policy/github-terms/github-terms-of-service#6-contributions-under-repository-license),
what you add to a repository that carries a license comes in under that same license, and you
confirm that you have the right to give it. So your submission, the program and the proof, is
AGPL-3.0-only too. It stays yours, and there is nothing to sign. Others may use it, change it and
build on it under that license.

Do not submit work that you may not share this way. If part of it comes from someone else, say so
in a comment in the file.
