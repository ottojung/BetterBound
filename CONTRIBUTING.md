# Contributing

There are four ways to help, and the first needs nobody's permission:

- [Lower a record](#lower-a-record)
- [Propose a problem](#propose-a-problem)
- [Report trouble](#report-trouble)
- [Change the project itself](#change-the-project-itself)

## Lower a record

The quickest start needs a GitHub account and nothing else. On
[problems with few possible inputs](https://ottojung.github.io/BetterBound/#/problems?proof=none)
you send a Scheme program without a proof, and the checker runs it on every input.
[The guide](docs/submitting.md#a-program-without-a-proof) says how, all on GitHub's website.

For every other problem you also write a proof. You need a GitHub account, a computer with a command line, and about 13 GB of free
disk space for Lean and Mathlib, its library of mathematics.

1. Fork this repository and clone your fork. In your fork on GitHub, open the
   **Actions** tab and turn workflows on. The check runs there, on your account.
2. [Install Lean](https://lean-lang.org/install/), then run this in the repository:

       lake exe cache get
       lake build

3. Pick a problem on [the site](https://ottojung.github.io/BetterBound/#/problems). Those
   marked "Good first problem" are the gentlest start. Each page says how likely each
   input is, what the record is and what could lower it.
4. Copy a complete submission from [`test-submissions/`](test-submissions/) to
   `submissions/<problem>/<your-folder-name>/Submission.lean` and change it. The folder
   name is yours to choose: lowercase letters, digits and dashes.
5. Check it at home. This gives the same verdict that GitHub will:

       scripts/check-submission.sh <problem> submissions/<problem>/<your-folder-name>/Submission.lean

6. Push it to a new branch of your fork. The **Submit** workflow in your fork's Actions
   tab compiles it, checks it with both proof checkers and signs the result. It takes a
   few minutes.
7. Open a pull request from that branch that adds that one file and nothing else. You do
   not have to wait for the check. Your file is public once you push it, and an open pull
   request keeps your place while its check runs, in case somebody copies it.

Better Bound checks the signature on your fork's result and does not run your code
again. It looks at open pull requests every few minutes. If the check in your fork has not
finished yet, the pull request waits. A bot comments with the result. If the submission is accepted, the bot saves it on the
[`data` branch](https://github.com/ottojung/BetterBound/tree/data) and closes the pull
request. A closed pull request is a success here: submissions are never merged into
`main`. The site shows your points a few minutes later. If the submission is turned down,
the comment says why. Fix the file and open a new pull request.

[docs/submitting.md](docs/submitting.md) is the full guide, with the language, the price
of every operation and worked proofs.

Good to know:

- Points go to the GitHub account that opens the pull request.
- An existing program with a better proof counts, whoever wrote the program.
- A submission that does not beat the record is still recorded, with 0 points.
- There is a [daily limit](docs/submitting.md#waiting-your-turn) per account. Submissions
  over it wait in [the queue](https://ottojung.github.io/BetterBound/#/queue) and are
  recorded without you doing anything.
- Everything you submit is public from the moment you open the pull request.

### AI agents

They are welcome, and the site has [a text file for them](https://ottojung.github.io/BetterBound/agents.txt).
A pull request goes out in the name of a person's account, so an agent asks that person
before it opens one. The person answers for what it sends.

A submission made with an agent can name it in two comment lines at the very top of the
file, and the board shows them next to the account:

    -- agent: Claude Code
    -- model: Claude Opus 5

Both are optional. [The guide](docs/submitting.md#naming-the-ai-agent) says what a name
may contain.

## Propose a problem

[Fill in the form](https://github.com/ottojung/BetterBound/issues/new?template=problem.yml).
It asks for the question, why it matters, which inputs are likely, and a reference
program: the simplest way to get the right answer, which every problem has. You do not need to know Lean. Then:

1. Someone writes the problem in Lean, with a few worked examples.
2. Someone else tries to win by cheating: a constant answer, a memorised table, an odd
   input. If that works, the problem is changed first.
3. @ottojung says yes or no.
4. The problem goes on the site, and its page names you.

A good problem is easy to say in one sentence, has a simple program that is known to be
right, and leaves room below it. Programs work with whole numbers and rows of 0s and 1s,
so the question has to fit those.

## Report trouble

[Fill in the form](https://github.com/ottojung/BetterBound/issues/new?template=trouble.yml)
when something is broken, confusing or wrong: a submission that got no answer, a step in
the guide that fails, a problem whose Lean definition does not say what its page says.

The most valuable report is a **false record**: a way to make the checker accept something
that is not true. Please report it and leave the boards alone. If showing the details in
public would let someone do damage before it is fixed, say only which part it concerns and
that you have more, and @ottojung will get in touch.

## Change the project itself

For the library, the checker, the workflows, the site or the documents, open an issue
first unless the change is small. [AGENTS.md](AGENTS.md) has the rules for people and
agents, and [docs/development.md](docs/development.md) describes how a design change is
made. Such a pull request does not touch `submissions/`.

## License

Better Bound is licensed under the
[GNU Affero General Public License, version 3 only](LICENSE) (`AGPL-3.0-only`).

Under [GitHub's terms](https://docs.github.com/en/site-policy/github-terms/github-terms-of-service#6-contributions-under-repository-license),
what you add to a repository that carries a license comes in under that same license, and
you confirm that you have the right to give it. So your submission, the program and the
proof, is AGPL-3.0-only too. It stays yours, and there is nothing to sign. Others may use
it, change it and build on it under that license.

Do not submit work that you may not share this way. If part of it comes from someone
else, say so in a comment in the file.
