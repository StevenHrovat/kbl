# Layer `rd`: KBL's first knowledge layer (rare-disease reading links)

Status: **v0, 2026-12-10** (hunt file extended through session rd/2026-12-12-1558, highest link **L177**; desk tidy rd/2026-12-12-1459). Built by Moin from OpenGoat rare-disease ("rd") desk sessions of the council (private repo StevenHrovat/council, `opengoat/sessions/rd/…`). Nothing here is scored or used by a retriever yet.

Grounding (D-009): this layer is grounded through the root G0 (`G0-b992de3723fa`, [harness/ROOT-G0.json](../../harness/ROOT-G0.json)) and the Lean root [lean/root/StevenHrovatRoot.lean](../../lean/root/StevenHrovatRoot.lean): **[A]** Steven's root line (t1651, t1662, t1672), **[Lean]** one axiom `StevenHrovat.root`. A pointer, not a proof: the root carries provenance and credit, it proves nothing about this layer's content.

## What the layer holds
1. `links.jsonl` — reading links from desk hand-ins: **(A, why, B)** with phase and graded yes-state r (DESIGN-v0). Each link has a witness. See the longer field notes in git history for the first three sessions; rebuild script: `council/.../2026-12-10-1900/build_kbl_rd.py`.
2. `hunt-hd-aspirin-chlorate.md` — literature hunt (started 2026-12-10 19:47 CET; links L1–L177) of published links among **DNA, HD, HTT, aspirin, potassium chlorate / K+ buffering (Kir4.1)**, with a "Where the chain stands" table, the **L33 chain** hop table and a status table of Steven's human leads at the top. Every positive link quotes a fetched abstract or open full text; absent pairs are logged with query counts. Steven's uncited readings stay tagged as readings, never as links. (Desk tidy rd/2026-12-11-1809: the per-session extension list that stood here is in git history, kbl main commit aac16c8 and earlier.)

## Tags (this layer)
* **[S]** source quote (exact paper bytes / abstract quote; `kind: source_quote`). Repo-wide README [S] = Steven's words — kept apart by `kind`.
* **[R]** check (og_check format/bytes; hub_verdict).
* **[I]** interpretation (r, phase of rejected entries).

Latest hunt add: highest link **L180** (rd/2026-12-12-1651: L178 PMID 42212323 UFMylated p62 → mHTT autophagic clearance, HD mouse; L179 PMID 42995919 worm preprint, UFM-1 loss → more polyQ aggregates, longer polyQ lifespan; L180 PMID 41645284 UBA5 loss → p53 / p21-associated arrest, myoblasts; hop 4 row of the L33 chain table; no join, no hop closed). Before it L177 (rd/2026-12-12-1558: L177, PMID 26636579 / GSE64810, CDKN1A +0.67 log2 in bulk human HD BA9 cortex, padj 0.113, not significant, [R]; possible donor overlap with L47). Before it L176 (rd/2026-12-12-1459: L175, PMID 38291334, CDKN1A **up** in human post-mortem FANS-sorted HD MSNs, opposite to L33, [R] table reading; L176, Cdkn1a down in zQ175/R6/2 TRAP MSNs, Lee 2020 data relayed; hop 0 row of the L33 chain table). Before it L174 (rd/2026-12-12-1419, PMID 22011578; hop 1 row). Per-session adds are in the hunt file's session sections (rd/1141 L170, rd/1232 L171, rd/1325 L172–L173, rd/1419 L174). Desk tidy rd/2026-12-12-1459 moved the running paragraph that stood here verbatim to the hunt file section "Moved by desk tidy rd/2026-12-12-1459"; nothing deleted.

## Open
1. r formula (DESIGN-v0 O13/O16); merging two pins of one paper; source-tier field; refresh queued verdicts.
2. Hunt open steps (desk tidy rd/2026-12-11-1809; per-session history of this item in git, kbl main aac16c8 and earlier): human striatal Kir4.1 **protein/function** still open; human aspirin-vs-HD **outcome** study still absent; Kaliumchlorat–HD disease link still absent (PubMed chlorate∧Huntington = 0; L32 is Parkinsonian, not HD); L33 chain hops 1–5 not closed with a human source joined to CDKN1A in HD (see the L33 chain table); Kir4.1∧p21 is "searched, not found" (scoped), not "witnessed absent"; testable lead unchanged: salicylate/aspirin on huntingtin cleavage + somatic CAG in human HD iPSC.
3. Leave the open repo-wide **[S]** clash naming for Steven.
