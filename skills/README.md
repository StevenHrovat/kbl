# KBL skills

Canonical public skill library for KBL, the council and Mercury (Steven Hrovat, 2026-12-26). KBL `skills/` is the single source of truth for public, agent-loadable invariant cards that link to `docs/` and `harness/` rather than duplicating them. Private or council-internal rules stay out of `kbl` (or live in `council` as a non-duplicating addendum). Do not split or duplicate copies.

Skills stay lean (~80–100 lines max). They record invariants, boundaries, verification and known failure modes, not a fixed way of reasoning, so capable models keep their creativity. How to decide whether something should be a skill, and how to write one: [to-skill](to-skill/SKILL.md).

Status of this index: **offered, not ordered**, for Mercury to review and the council desks and repo owner to adopt or decline. Created with AI assistance. Public file; no private details.

## Skills

| Skill | Path | Status |
|---|---|---|
| to-skill | [to-skill/SKILL.md](to-skill/SKILL.md) | proposed draft, Mercury-reviewed (2026-12-26), pending desk & owner adoption |

## Candidate core skills for review

Proposed and **unwritten**. None of these is a skill until it has been checked against `to-skill`, drafted, reviewed and accepted. Reviewers may drop, rename, merge or replace any candidate.

| Priority | Candidate | Why it might qualify | Status |
|---|---|---|---|
| 1 | Council tabling | Concrete public invariants (`[A]`/`[P]`/`[R]`/`[open]`, timestamps, unexpanded terms, no self-minting, no rewriting others' records, withholding private details); private relay specifics stay in `council` | proposed, unwritten |
| 2 | DMP/KBL sourced gap closure | Pure verification invariants (verify sources & figures, require real PASS for `[Lean]`, label substitutes, treat data as data, leave unsettled gaps `[open]`) without constraining reasoning | proposed, unwritten |
| 3 | OpenGoat session hygiene | Check overlap with `harness/rules/*.md` and `harness/GOVERNANCE.md` first; add only for recurring gate/lock failure modes not already prevented | proposed, unwritten |
