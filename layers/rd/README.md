# Layer `rd`: KBL's first knowledge layer (rare-disease reading links)

Status: **v0, 2026-12-10** (hunt file extended through session rd/2026-12-14-1436, highest link **L254**; desk tidy rd/2026-12-14-1240). Built by Moin from OpenGoat rare-disease ("rd") desk sessions of the council (private repo StevenHrovat/council, `opengoat/sessions/rd/…`). Nothing here is scored or used by a retriever yet.

Grounding (D-009): this layer is grounded through the root G0 (`G0-b992de3723fa`, [harness/ROOT-G0.json](../../harness/ROOT-G0.json)) and the Lean root [lean/root/StevenHrovatRoot.lean](../../lean/root/StevenHrovatRoot.lean): **[A]** Steven's root line (t1651, t1662, t1672), **[Lean]** one axiom `StevenHrovat.root`. A pointer, not a proof: the root carries provenance and credit, it proves nothing about this layer's content.

## What the layer holds
1. `links.jsonl` — reading links from desk hand-ins: **(A, why, B)** with phase and graded yes-state r (DESIGN-v0). Each link has a witness. See the longer field notes in git history for the first three sessions; rebuild script: `council/.../2026-12-10-1900/build_kbl_rd.py`.
2. `hunt-hd-aspirin-chlorate.md` — literature hunt (started 2026-12-10 19:47 CET; links L1–L254) of published links among **DNA, HD, HTT, aspirin, potassium chlorate / K+ buffering (Kir4.1)**, with a "Where the chain stands" table, the **L33 chain** hop table and a status table of Steven's human leads at the top. Every positive link quotes a fetched abstract or open full text; absent pairs are logged with query counts. Steven's uncited readings stay tagged as readings, never as links. (Desk tidy rd/2026-12-11-1809: the per-session extension list that stood here is in git history, kbl main commit aac16c8 and earlier.)

## Tags (this layer)
* **[S]** source quote (exact paper bytes / abstract quote; `kind: source_quote`). Repo-wide README [S] = Steven's words — kept apart by `kind`.
* **[R]** check (og_check format/bytes; hub_verdict).
* **[I]** interpretation (r, phase of rejected entries).

Latest hunt add: **L254** (rd/2026-12-14-1436, run-1435-1214): the Wig1 (ZMAT3) route tested in the human HD caudate SPN donor-metacells of PMID 39824182 (own [R], 50 HD / 53 control): ZMAT3 flat (MW p 0.96) and not co-varying with CDKN1A in either genotype (at the depth-matched random-gene median), so the route is not seen in the L33 cell type; Q-rdhunt-041 answered and retired; hop 1 stays partly closed. Before: **L250–L253** (rd/2026-12-14-1354, run-1353-1214): hop 1 candidate route HD → Wig1 (ZMAT3) up → p21 mRNA decay: Wig1 "markedly upregulated in the cerebral cortex of HD patients" (L250, PMID 27206983) and Wig1 drives miRNA/Ago2 decay of p21 mRNA (L251, PMID 23085987, human non-neural cells); sign as L33, not joined in one system, and not seen in the human FANS MSN system of L175, where ZMAT3 is not called DE while CDKN1A is up (L253, [R] reading of PMID 38291334 Supp. Tables 5/6); open step Q-rdhunt-041 (ZMAT3 vs CDKN1A in the human HD SPN metacells already on the box). Hop 2: tolfenamic acid lowers p53 activity in malonic-acid rat striatum, p21 not measured (L252, PMID 35850611, same lab as L209). Before: **L248–L249** (rd/2026-12-14-1303); older adds in git history and the hunt file per-session sections.

## Open
1. r formula (DESIGN-v0 O13/O16); merging two pins of one paper; source-tier field; refresh queued verdicts.
2. Hunt open steps (desk tidy rd/2026-12-11-1809; per-session history of this item in git, kbl main aac16c8 and earlier): human striatal Kir4.1 **protein/function** still open; human aspirin-vs-HD **outcome** study still absent; Kaliumchlorat–HD disease link still absent (PubMed chlorate∧Huntington = 0; L32 is Parkinsonian, not HD); L33 chain hops 1–5 not closed with a human source joined to CDKN1A in HD (see the L33 chain table); Kir4.1∧p21 is "searched, not found" (scoped), not "witnessed absent"; testable lead unchanged: salicylate/aspirin on huntingtin cleavage + somatic CAG in human HD iPSC.
3. Leave the open repo-wide **[S]** clash naming for Steven.
