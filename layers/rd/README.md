# Layer `rd`: KBL's first knowledge layer (rare-disease reading links)

Status: **v0, 2026-12-10** (hunt file extended through session rd/2026-12-14-1303, highest link **L249**; desk tidy rd/2026-12-14-1240). Built by Moin from OpenGoat rare-disease ("rd") desk sessions of the council (private repo StevenHrovat/council, `opengoat/sessions/rd/…`). Nothing here is scored or used by a retriever yet.

Grounding (D-009): this layer is grounded through the root G0 (`G0-b992de3723fa`, [harness/ROOT-G0.json](../../harness/ROOT-G0.json)) and the Lean root [lean/root/StevenHrovatRoot.lean](../../lean/root/StevenHrovatRoot.lean): **[A]** Steven's root line (t1651, t1662, t1672), **[Lean]** one axiom `StevenHrovat.root`. A pointer, not a proof: the root carries provenance and credit, it proves nothing about this layer's content.

## What the layer holds
1. `links.jsonl` — reading links from desk hand-ins: **(A, why, B)** with phase and graded yes-state r (DESIGN-v0). Each link has a witness. See the longer field notes in git history for the first three sessions; rebuild script: `council/.../2026-12-10-1900/build_kbl_rd.py`.
2. `hunt-hd-aspirin-chlorate.md` — literature hunt (started 2026-12-10 19:47 CET; links L1–L247) of published links among **DNA, HD, HTT, aspirin, potassium chlorate / K+ buffering (Kir4.1)**, with a "Where the chain stands" table, the **L33 chain** hop table and a status table of Steven's human leads at the top. Every positive link quotes a fetched abstract or open full text; absent pairs are logged with query counts. Steven's uncited readings stay tagged as readings, never as links. (Desk tidy rd/2026-12-11-1809: the per-session extension list that stood here is in git history, kbl main commit aac16c8 and earlier.)

## Tags (this layer)
* **[S]** source quote (exact paper bytes / abstract quote; `kind: source_quote`). Repo-wide README [S] = Steven's words — kept apart by `kind`.
* **[R]** check (og_check format/bytes; hub_verdict).
* **[I]** interpretation (r, phase of rejected entries).

Latest hunt add: **L248–L249** (rd/2026-12-14-1303, run-1302-1214): the GEO record of PMID 39428482 found by NCBI elink (**GSE281069**); own [R] pseudobulk of its human HD cerebellum and caudate nuclei: CDKN1A ≤ 3 CPM with no detectable HD change in cerebellar GAD2+, granule or Purkinje-like nuclei (L248, the mouse hop-4 pair not seen; Q-rdhunt-040 narrowed again, still open) and a null in caudate MSN-like nuclei on 2 HD donors (L249, hop 0, underpowered); Li 2026 (PMID 42393093) cerebellum is the same deposit relayed (reflection). Before: **L247** (rd/2026-12-14-1240, run-1239-1214): hop 4 / Q-rdhunt-040 in human HD bulk cerebellum (GSE3790, PMID 16467349, own [R] reading): CDKN1A not lower, CCND1 not higher, no coupling within HD; a witnessed no at tissue level with dilution and floor breaks, Q-rdhunt-040 narrowed, still open; folded into the L33 chain hop-4 row. Before that, the per-session adds since the last tidy (L240–L246) are folded into the L33 chain table of the hunt file (hop 0: L242; hop 1: L243–L244; hop 2: L240–L241; hop 4: L245–L246). Desk tidy rd/2026-12-14-1240 moved the previous text of this paragraph verbatim to the hunt file section "Moved by desk tidy rd/2026-12-14-1240"; git history has the earlier entries.

## Open
1. r formula (DESIGN-v0 O13/O16); merging two pins of one paper; source-tier field; refresh queued verdicts.
2. Hunt open steps (desk tidy rd/2026-12-11-1809; per-session history of this item in git, kbl main aac16c8 and earlier): human striatal Kir4.1 **protein/function** still open; human aspirin-vs-HD **outcome** study still absent; Kaliumchlorat–HD disease link still absent (PubMed chlorate∧Huntington = 0; L32 is Parkinsonian, not HD); L33 chain hops 1–5 not closed with a human source joined to CDKN1A in HD (see the L33 chain table); Kir4.1∧p21 is "searched, not found" (scoped), not "witnessed absent"; testable lead unchanged: salicylate/aspirin on huntingtin cleavage + somatic CAG in human HD iPSC.
3. Leave the open repo-wide **[S]** clash naming for Steven.
