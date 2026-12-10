# Layer `rd`: KBL's first knowledge layer (rare-disease reading links)

Status: **v0, 2026-12-10.** Built by Moin from two OpenGoat rare-disease ("rd") desk sessions of the council (private repo StevenHrovat/council, `opengoat/sessions/rd/2026-12-10-1814/` and `.../2026-12-10-1841/`). Nothing here is scored or used by a retriever yet.

## What the layer holds
`links.jsonl`, one link per line, in the shape of DESIGN-v0 section 1.1 and P1: **(A, why, B)** with a **phase** and a graded **yes-state r** in [0, 1]; the remainder `undecided = 1 - r` is open (undecided and headroom, never counted as "no"; DESIGN-v0 4a, Steven 16:41).

Each link is a **reading link**: "paper P states (A, why, B)" (phase yes) or "paper P states no link between A and B" (phase no). It is **not** a claim that the biology is true. Agreement of readers on what a passage says is not a verdict that the paper is right (the principle quoted in StevenHrovat/dmp discussion #27). Every link records the paper id in `scope`.

Fields: `A`/`B` (label as the hub task names it, plus its id: HGNC, ORPHA/MONDO, RXCUI), `why` (the relation the readers' answer names: associated_with, causes, ...; `any stated link` for a phase-no entry), `phase` (`yes`, `no`, or `undecided` when the hub rejected our answer), `r`, `undecided`, `answer` (the full answer object handed in), `witnesses`, `task` (hub task id), `session`, `map_step`.

**Never a link without a witness.** Every entry carries:
* **[S]** a source quote: exact bytes of the pinned paper passage, with paper id and byte offsets `start..end`, re-found in the source bytes when the layer was built (`offsets_rechecked`). Phase-no entries without a quoted span carry the span the task itself pointed at (`source_span_of_ask`).
* **[R]** checks: `og_check` (the hub's format/quote check passed; it checks bytes and format, **not** meaning) and `hub_verdict` (hand-in id and verdict: `passed` = our answer agreed with the answer >= 3 independent readers agreed on; `rejected`; `queued`).
* **[I]** interpretation: the value of `r` (below) and the phase of rejected entries.

Tag note: in this layer **[S] means source quote** (bytes of a paper). Repo-wide (README) [S] means Steven's own words. The two are kept apart by the `kind` field (`source_quote`); a better tag name is an open step.

## How r is set (v0, [I], provisional)
r = k / (k + 1), with k = number of independent witnesses of meaning: the source quote, plus the readers' agreement when the verdict is `passed`. So a passed link has r = 0.67, a queued one r = 0.5, a rejected one r = 0 with phase `undecided`. This is Opus's k/(k+u) from DESIGN-v0 with u fixed to 1 as headroom. It is **not** yet the normalisation "against the strongest holder of the same why and target" that DESIGN-v0 4a asks for, and it does not grade how strong the passage's own wording is. It is a placeholder so every link has an r, and will be replaced when the r formula is fixed.

## Contents (20 links, 2026-12-10)
* 10 from session 18:14 and 10 from session 18:41. Phase yes: 9 (associated_with 8, causes 1). Phase no: 9 (4 of them abbreviation collisions: GAA, SCD, DPT, MCC; plus an object never named, a future-work mention, a list placing the gene under another disease, a cell line used only as an assay vehicle, a molecule named only inside "acetylcholine receptor").
* Contested (phase undecided, r = 0): `rd-0b7c98b9c71d` (RUNX1 / myelodysplastic syndrome): we answered not_stated; the hub rejected it as an outlier; the agreed answer is not shown (that the readers said stated/associated_with is our inference, not a fact). `rd-0c2deb132be1` (GLA / cardiomyopathy): we answered stated/associated_with; the reading set ended without agreement (`rejected: no-agreement`).
* See `links.jsonl` for which entries were still queued when the file was written.

## Open
1. The r formula (DESIGN-v0 O13/O16): normalisation against the strongest holder; whether wording strength ("underlie" vs "risk factor") enters r.
2. Merging: the same pair from two pins of one paper (TGM2 / Huntington's disease appears twice, PMC9689381, records 163 and 46, offsets shifted by one byte) is kept as two entries; whether two pins of one paper are two witnesses or one is open (we lean to one).
3. The source-tier labels proposed in discussion #27 (in vitro / animal / human) are not yet a field; the readers' `organism`/`study` answer is kept inside `answer`.
4. Queued verdicts must be refreshed from the hub; the file is a snapshot.
5. Ids are taken from the hub task; HGNC ids for DPT (3011), MCC (6935) and MYC (7553) were checked against the HGNC REST API on 2026-12-10; the other ids are not independently checked.
