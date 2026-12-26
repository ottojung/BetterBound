# Better Bound Project Rules

## Submitting a program or a proof?

Then none of the rules below are for you, and you do not need the documents they name. Read
the text file for your problem, `https://ottojung.github.io/BetterBound/agents/<problem>.txt`,
and [docs/submitting.md](docs/submitting.md). The rest of this file is about changing the
project itself.

## Orientation

Better Bound has a first implementation: a Lean library, a submission checker,
a recording tool, GitHub workflows and a static website; see
[docs/implementation-notes.md](docs/implementation-notes.md). Before any work, read the
[intent records](docs/intent-records/), the
[design specification](docs/specification.md) and the
[scoring conformance cases](docs/SCORING_CONFORMANCE.md).
[docs/overview.md](docs/overview.md) explains the design in plain words,
and [docs/development.md](docs/development.md) describes how the project
is developed.

## Authority

- Intent records state the current desired properties. Where the
  specification or another page disagrees with an intent record, the intent record
  wins. Surface the conflict instead of silently choosing.
- Distinguish @ottojung's requirements from proposals. Proposals live in
  [docs/open-questions.md](docs/open-questions.md) and
  [docs/ideas.md](docs/ideas.md) until he adopts them.
- If satisfying a requirement would change its meaning, surface the
  conflict instead of changing it.

## Design changes

- Keep the intent records, the specification, the conformance
  cases and the explanatory pages consistent in the same change.
- When an idea is removed, record it and its reason in
  [docs/rejected-alternatives.md](docs/rejected-alternatives.md).
- Implement only what was asked. Report other findings separately.

## Intent Records

Intent Records under `docs/intent-records/*.md` describe the current
desired properties of Better Bound. They are not a history of superseded
requirements; Git history carries that history. When intent changes,
update or remove the live record so it states only current intent.

Every independently referenceable current intent has a stable opaque ID
of the form `$id-<16 random decimal digits>`. Generate the digits
randomly, give them no mnemonic or sequential meaning, and check existing
records for collisions before use. Keep the same ID while it denotes the
same intent.

Each record holds exactly one concept and no default values. Its header
lines are `title`, `date`, `source` and `kind`, where `kind` is one of
`requirement`, `decision` or `accepted-trade-off`. Group related records
into scoped files.

## Git Practice

- Commit frequently with small conceptual changes.
- Write helpful commit messages.
- Never squash conceptually unrelated changes.
