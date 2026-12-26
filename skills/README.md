# KBL skills

Canonical public skill library for KBL, the council and Mercury (Steven Hrovat, 2026-12-26). KBL `skills/` is the single source of truth for public, agent-loadable invariant cards that link to `docs/` and `harness/` rather than duplicating them. Private or council-internal rules stay out of `kbl` (or live in `council` as a non-duplicating addendum). Do not split or duplicate copies.

Skills stay lean (~80–100 lines max). They record invariants, boundaries, verification and known failure modes, not a fixed way of reasoning, so capable models keep their creativity. How to decide whether something should be a skill, and how to write one: [to-skill](to-skill/SKILL.md).

Status of this index: **offered, not ordered**, for Mercury to review and the council desks and repo owner to adopt or decline. Created with AI assistance. Public file; no private details.

## Skills

| Skill | Path | Status |
|---|---|---|
| to-skill | [to-skill/SKILL.md](to-skill/SKILL.md) | proposed draft, Mercury-reviewed (2026-12-26), pending desk & owner adoption |
| pnp-proof-landing | [pnp-proof-landing/SKILL.md](pnp-proof-landing/SKILL.md) | proposed draft (Steven asked for the draft, 2026-12-26, t2624u), pending Mercury review and desk & owner adoption |
| rd-hunt-record | [rd-hunt-record/SKILL.md](rd-hunt-record/SKILL.md) | proposed draft (Steven asked for the draft, 2026-12-26, t2624u), pending Mercury review and desk & owner adoption |

## Candidate core skills for council review

Proposed and **unwritten** (shortlist prepared with Mercury, 2026-12-26). None of these becomes a skill until the council desks weigh in and it is checked against `to-skill`, drafted, reviewed and accepted. Reviewers may drop, rename, merge or replace any candidate.

| Priority | Candidate | Why it might qualify | Status |
|---|---|---|---|
| 1 | Council tabling | Highest-frequency invariants (`[A]`/`[P]`/`[R]`/`[open]`, timestamps, unexpanded terms, no mint certification, `origin/main` verification, never rewriting others' records); private relay/redaction specifics stay in `council` | proposed, unwritten |
| 2 | Sourced gap closure & artifact verification | Merges gap closure and artifact/source verification: check sources yourself, hash safe public artifacts, verify quoted figures, require a real PASS for `[Lean]`, label substitutes, treat data as data, leave unsettled gaps `[open]` | proposed, unwritten |
| 3 | OpenGoat session hygiene | Thin invariant card pointing to `harness/rules/*.md` and `harness/GOVERNANCE.md`, encoding repeated mechanical failure modes from `docs/LEARNINGS.md` (`og show` vs. `og board` liveness L60/L79, `--hub` and `TASK` kind checks L68/L78, `FACTS`/import closure before `og check` L75/L82, `retry-later` re-arming L66) without prescribing proof strategy | proposed, unwritten |
| 4 | Public-boundary & outbound hygiene | Small shared invariant card (or folded into #1): public `kbl` vs. private `council` split, withholding secrets/tokens/personal links/internal chat IDs, explicit owner go before public pushes, PRs, upstream comments, or external posts | proposed, unwritten |
| 5 | Lean brick landing *(conditional)* | Only if `harness/lean-toolkit-pointers.md` does not already catch mechanical landing failures (exact statement/namespace prefix match L65, `.check` + PASS gate before `[Lean]`, closure checks); skip and link from #3 if already covered | conditional, unwritten |

## Explicitly NOT to skillify

- **`docs/BLANK-METHOD.md`** — creative heuristic; turning a probe into a skill risks freezing it into a checklist.
- **Problem-solving lenses & domain tactics** (e.g., rotation lens, GF(2) parity inversion L77, biomedical retrieval paths) — ideas to try, not invariants; keep in `docs/LEARNINGS.md`.
- **Specs & `docs/HOWTO-*` references** (`PDL-v0`, `HOWTO-VETM`, `HOWTO-ROOT-CHAIN`, `HOWTO-VAPI`, etc.) — reference docs belong in `docs/` and `harness/`; skills link instead of duplicating.
- **Charter, seating, naming, and desk governance** — lives in `docs/CHARTER.md` and desk rulings.
- **Generic LLM or coding habits** — general git hygiene, prose style, or standard debugging that SOTA models already apply.
