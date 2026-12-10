# Layer `rd`: KBL's first knowledge layer (rare-disease reading links)

Status: **v0, 2026-12-10.** Built by Moin from three OpenGoat rare-disease ("rd") desk sessions of the council (private repo StevenHrovat/council, `opengoat/sessions/rd/2026-12-10-1814/`, `.../2026-12-10-1841/`, `.../2026-12-10-1900/`; the builder is `build_kbl_rd.py` in the last one). Nothing here is scored or used by a retriever yet.

## What the layer holds
`links.jsonl`, one link per line, in the shape of DESIGN-v0 section 1.1 and P1: **(A, why, B)** with a **phase** and a graded **yes-state r** in [0, 1]; the remainder `undecided = 1 - r` is open (undecided and headroom, never counted as "no"; DESIGN-v0 4a, Steven 16:41).

Each link is a **reading link**: "paper P states (A, why, B)" (phase yes) or "paper P states no link between A and B" (phase no). It is **not** a claim that the biology is true. Agreement of readers on what a passage says is not a verdict that the paper is right (the principle quoted in StevenHrovat/dmp discussion #27). Every link records the paper id in `scope`.

Fields: `A`/`B` (label as the hub task names it, plus its id: HGNC, ORPHA/MONDO, RXCUI), `why` (the relation the readers' answer names: associated_with, causes, ...; `any stated link` for a phase-no entry), `phase` (`yes`, `no`, or `undecided` when the hub rejected our answer), `r`, `undecided`, `answer` (the full answer object handed in), `witnesses`, `task` (hub task id), `session`, `map_step`.

**Never a link without a witness.** Every entry carries:
* **[S]** a source quote: exact bytes of the pinned paper passage, with paper id and byte offsets `start..end`, re-found in the source bytes when the layer was built (`offsets_rechecked`). Phase-no entries without a quoted span carry the span the task itself pointed at (`source_span_of_ask`).
* **[R]** checks: `og_check` (the hub's format/quote check passed; it checks bytes and format, **not** meaning) and `hub_verdict` (hand-in id and verdict: `passed` = our answer agreed with the answer >= 3 independent readers agreed on; `rejected: outlier` = the readers agreed on another answer; `rejected: no-agreement` = the reading set ended disputed; `queued`).
* **[I]** interpretation: the value of `r` (below) and the phase of rejected entries.

Tag note: in this layer **[S] means source quote** (bytes of a paper). Repo-wide (README) [S] means Steven's own words. The two are kept apart by the `kind` field (`source_quote`); a better tag name is an open step.

## How r is set (v0, [I], provisional)
r = k / (k + 1), with k = number of independent witnesses of meaning: the source quote, plus the readers' agreement when the verdict is `passed`. So a passed link has r = 0.67, a queued one r = 0.5, a rejected one r = 0 with phase `undecided`. This is Opus's k/(k+u) from DESIGN-v0 with u fixed to 1 as headroom. It is **not** yet the normalisation "against the strongest holder of the same why and target" that DESIGN-v0 4a asks for, and it does not grade how strong the passage's own wording is. It is a placeholder so every link has an r, and will be replaced when the r formula is fixed.

## Contents (41 links, snapshot 2026-12-10 19:21 CET)
* Session 18:14: 10, session 18:41: 10, session 19:00: 21. Verdicts: 22 passed, 5 rejected (1 outlier, 4 no-agreement), 14 queued.
* Phase-no entries are mostly name collisions: abbreviations (GAA as glacial acetic acid, guanidinoacetic acid, a GAA repeat, gate-all-around transistors; PAH as polymers or hydrocarbons; SCD, DPT, MCC), a disease named only inside a gene name (TSC1, CFTR), a drug only used or a reagent only used as a method.
* Undecided (phase `undecided`, r = 0): `rd-0b7c98b9c71d` (rejected as outlier; the agreed answer is not shown), and four no-agreement sets (`rd-0c2deb132be1`, `rd-33671d7b9299`, `rd-0de77d84ff90`, `rd-039560c6f088`). A disputed set is not a no.
* Queued entries keep r = 0.5 until a verdict is fetched; 7 of them have only the hand-in receipt because og status was refused after 19:21 CET (og 2.3.22 retired by the hub).

## Open
1. The r formula (DESIGN-v0 O13/O16): normalisation against the strongest holder; whether wording strength ("underlie" vs "risk factor") enters r.
2. Merging: the same pair from two pins of one paper (TGM2 / Huntington's disease appears twice, PMC9689381, records 163 and 46, offsets shifted by one byte) is kept as two entries; whether two pins of one paper are two witnesses or one is open (we lean to one).
3. The source-tier labels proposed in discussion #27 (in vitro / animal / human) are not yet a field; the readers' `organism`/`study` answer is kept inside `answer`.
4. Queued verdicts must be refreshed from the hub; the file is a snapshot.
5. Ids are taken from the hub task; checked on 2026-12-10: HGNC 3011 DPT, 6935 MCC, 7553 MYC, 4851 HTT, 1884 CFTR, 7897 NPC1, 4065 GAA, 8582 PAH (HGNC REST); RXCUI 2837 copper, 6260 lead (RxNav). The other ids are not independently checked.
6. 14 queued verdicts need a working og to refresh.
