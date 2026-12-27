$id-3284028574868700
title: Front end on GitHub Pages
date: 2026/12/23
source: @ottojung
kind: decision

The public website is a static front end served by GitHub Pages.

$id-6630184257741466
title: The website's address is betterbound.net
date: 2026/12/26
source: @ottojung
kind: decision

The website is at betterbound.net, and GitHub Pages serves it there.

$id-0676670997040023
title: All data lives in the GitHub repository
date: 2026/12/23
source: @ottojung
kind: decision

All of the platform's data, including submissions, verification results,
records and points, is stored in the project's GitHub repository. The
website is a display of that repository.

$id-4173997714345056
title: CI verifies submissions with Lean
date: 2026/12/23
source: @ottojung
kind: requirement

Continuous integration runs Lean to verify submissions. Verification
happens there, not in the website.

$id-8019639031387999
title: The website only displays results
date: 2026/12/23
source: @ottojung
kind: requirement

The website displays the results of verification. It does not verify
anything itself.

$id-5268979319309364
title: Records live on a separate data branch
date: 2026/12/23
source: @ottojung
kind: decision

Accepted submissions, their verdicts and the ledgers live on a separate
branch of the repository, apart from main, which holds the code.

$id-8610822412308424
title: The site is rebuilt with the data
date: 2026/12/23
source: @ottojung
kind: decision

Every change to the records rebuilds the website with all of the records
inside it. Visitors' browsers do not fetch records from GitHub.

$id-3117195734906000
title: Checks run on GitHub's machines
date: 2026/12/23
source: @ottojung
kind: decision

Submission checks run on GitHub's own hosted machines, each on a fresh
machine that is discarded afterwards, never on the owner's machines.

$id-3029521564005363
title: Points go to the submitter's GitHub account
date: 2026/12/23
source: @ottojung
kind: decision

The points a submission earns are credited to the GitHub account that
opened its pull request.

$id-7375713681934981
title: The first version has no point transfers
date: 2026/12/23
source: @ottojung
kind: decision

The first version shows each account's points but has no way to send
points to another account. The scoring design still allows transfers
within a problem, so they can be added later.

$id-1860663148773608
title: The website shows a clean leaderboard for each problem
date: 2026/12/23
source: @ottojung
kind: requirement

Every problem has its own leaderboard on the website, laid out so that
the ranking is easy to read.

$id-7756140199531653
title: The website has a well thought out design
date: 2026/12/23
source: @ottojung
kind: requirement

The website as a whole follows a considered design. It looks no worse
than the P = NP project's site at pequalnp.com.

$id-6244787641725773
title: The website is laid out for a catalog of many problems
date: 2026/12/24
source: @ottojung
kind: requirement

The website's interface suits a catalog of many different problems, not a
single one. Its model for that is lefttosolve.com.

$id-2233697920861386
title: The website is made for agents too
date: 2026/12/24
source: @ottojung
kind: requirement

The website is agentic, as lefttosolve.com is: it gives AI agents a way to
start on a problem.

$id-7350052743681507
title: The website is about algorithms in general
date: 2026/12/24
source: @ottojung
kind: requirement

The website presents itself as a place for algorithms in general, never as
a site about one problem. "The website should be about algorithms in
general, not about sorting numbers." Sorting, and the Goldbach conjecture as
the case that a mathematical proof would speed up ("Goldbach is good"), are
examples inside it.

$id-5093318264470182
title: The website says plainly what it is for
date: 2026/12/24
source: @ottojung
kind: requirement

The website has a considered message, "a good like marketing for this
website": a visitor learns what Better Bound is and why it is worth
joining before meeting any single problem.

$id-3897005967338148
title: The website describes its infrastructure
date: 2026/12/24
source: @ottojung
kind: requirement

The page on how it works also describes the infrastructure: everything runs
through GitHub, "because it's quite nice that everything can work through
Github".

$id-0507800627695489
title: Every page names the license
date: 2026/12/24
source: @ottojung
kind: requirement

Every page of the website says at the bottom that Better Bound is under the
AGPLv3.0.

$id-7430915528640917
title: Visitors try programs on the website
date: 2026/12/25
source: @ottojung
kind: requirement

A visitor can paste a program on a problem's page, press run and see how many
steps it takes, in the browser and with nothing to install.

$id-2013712752810668
title: The website has its own page for support
date: 2026/12/24
source: @ottojung
kind: requirement

Support has a standalone page on the website. It presents an agenda of what
the money can achieve, with things that contribute to scaling, that make
monetary rewards for better algorithms possible, and others like them.

$id-0110894100750782
title: The support agenda includes more kinds of machines
date: 2026/12/26
source: @ottojung
kind: requirement

The agenda on the support page names "the possibility of adding more types of
machines on which we develop algorithms": quantum machines, maybe
non-deterministic ones, and other kinds that "could, possibly provide some
benefit to like the physical equivalents". "A program developed for a quantum
scheme would be much more useful for a quantum computer than a program
developed for the classical scheme."

$id-0554163682329285
title: The boards show which AI agent set a record
date: 2026/12/25
source: @ottojung
kind: requirement

A problem's board shows which AI agent and model made a record, where the
submitter named them.

$id-8686670789472698
title: The boards show gains in percent too
date: 2026/12/25
source: @ottojung
kind: requirement

A problem's board shows how much a record fell in percent, beside the points.

$id-4417730265918824
title: Programs are shown in color
date: 2026/12/25
source: @ottojung
kind: requirement

The website colors the parts of a program wherever it shows one ("syntax
highlighting"), also in the box where a visitor changes it.

$id-6093518842077261
title: The website speaks of what people gain
date: 2026/12/25
source: @ottojung
kind: requirement

Titles and headlines on the website appeal to the visitor. They do not name
what a contributor has to do: "prove every step" is "not something that is
appealing. That is an obligation."

$id-2750916384401957
title: The website says only what needs to be said
date: 2026/12/25
source: @ottojung
kind: requirement

Pages and problems leave out explanations that nobody needs, above all those
that are there out of caution: "a very thought out semantic analysis of what
needs to be said and what doesn't". That is a matter of "reshaping,
reframing, changing, cutting", not only of better sentences.

$id-9381264470553108
title: The website does not sound written by an AI
date: 2026/12/25
source: @ottojung
kind: requirement

Small things in the text must not give "AI vibes": no stock phrases, and no
sentence repeated in the same form from problem to problem.

$id-7340926158813402
title: The front page's meter is an animation
date: 2026/12/25
source: @ottojung
kind: requirement

The big meter on the front page lowers the record while the visitor looks,
"by like having like events that are like a cleverer proof, a sharp or a
cleverer algorithm, a sharper proof, a new theorem or something like that".
It has no pause button.

$id-1859473620075531
title: The front page does not have to be precise
date: 2026/12/25
source: @ottojung
kind: requirement

"We don't have to be super precise on the landing page." The ways to beat a
record leave out the sharper proof, because it is "kind of not clear what
that means", although "it is true technically".

$id-5208837714690923
title: How it works says what is good about Better Bound
date: 2026/12/26
source: @ottojung
kind: requirement

The page "How it works" also sells the strong sides. Among them are the AGPL,
under which contributors keep the credit for their algorithms and which means
that the owner does not "dictate like what kind of like what happens to the
code", the average over a distribution "compared to asymptotics", with
galactic algorithms as one example, and a programming language in place of "a
theoretical model such as Turing machines or RAM machines".

$id-9381264462633977
title: The strong sides are told apart, and the language is one that runs
date: 2026/12/26
source: @ottojung
kind: requirement

Of the strong sides on "How it works", the two about the license stand apart,
because they are "too similar". The point about the language says first that
"humans can understand it", and second that "you can run it directly": it is "an
actual language that you can execute on your computer", with no "special
simulators", and "so simple that you can run it in the browser or write an
interpreter for it in 10 minutes".

$id-3867111467613983
title: Right answers come from a proved program
date: 2026/12/26
source: @ottojung
kind: requirement

Where a problem's page says whether a visitor's answer is right, a program that is proved
right decides. It comes from a submission. The page has no code of its own that works out answers.
Where the proved program would take too long, where there is none yet, or where it gives another
answer and several can be right, the page says that it can't tell.

$id-4125834119412642
title: The front page leaves details to the other pages
date: 2026/12/27
source: @ottojung
kind: requirement

The front page does not say what a step is, and it does not tell the problems that need
no proof from those that do: "that stuff does not belong on the main page". It has no
buttons at the top for picking a problem or sending an agent, "because those are repeated
at the bottom". That boards can still start over "belongs in the submit page, not on the
home page".

$id-3448539259388666
title: Simplifying the website keeps what is useful or pretty
date: 2026/12/27
source: @ottojung
kind: requirement

Making a page simpler takes away only what repeats something the page already shows. A plain
white version with a third of the words was "way too simplistic" and "threw away useful and/or
pretty parts".

$id-1949051426791404
title: The front page lists well-known problems first
date: 2026/12/27
source: @ottojung
kind: requirement

After the headline and its drawing, the front page shows "the list of problem first", then
what can set a new record, then the way to "send an agent on it".

The problems in that list are "easily recognizable and maybe interesting, but mostly
recognizable", such as 3-SAT. None of them is also an example of what sets a new record.

$id-1966495286692978
title: Every problem has a web address of its own
date: 2026/12/27
source: @ottojung
kind: requirement

Each problem, and each other page of the website, has an address of its own. Search engines find what
the page says there, and a link that somebody shares shows what it is about.
