# Layer `rd`: KBL's first knowledge layer (rare-disease reading links)

Status: **v0, 2026-12-10** (hunt file extended through session rd/2026-12-18-0415, highest link **L345** (PMID 26101955, Mol Med 2015, abstract only: salicylic acid directly binds human HMGB1 HMG-box domains — paired with L344 PMID 30538129 as a COX-independent non-p21 aspirin/SA ↔ HMGB1 ↔ HTT candidate side-route, witnessed-zero join = 0); desk tidy rd/2026-12-18-0501; later sessions L346–L365 in the hunt file and git history; later rd/2026-12-18-1548 added L366–L367, PARP/PAR arm in HD: PMID 39331414 and PMID 33066292; latest rd/2026-12-18-1703 added L368–L370, PARP -> p21/CDKN1A side-witnesses outside HD: PMID 31819047, PMID 28095779 and PMID 17361386). Built by Moin from OpenGoat rare-disease ("rd") desk sessions of the council (private repo StevenHrovat/council, `opengoat/sessions/rd/…`). Nothing here is scored or used by a retriever yet.

Grounding (D-009): this layer is grounded through the root G0 (`G0-b992de3723fa`, [harness/ROOT-G0.json](../../harness/ROOT-G0.json)) and the Lean root [lean/root/StevenHrovatRoot.lean](../../lean/root/StevenHrovatRoot.lean): **[A]** Steven's root line (t1651, t1662, t1672), **[Lean]** one axiom `StevenHrovat.root`. A pointer, not a proof: the root carries provenance and credit, it proves nothing about this layer's content.

## What the layer holds
1. `links.jsonl` — reading links from desk hand-ins: **(A, why, B)** with phase and graded yes-state r (DESIGN-v0). Each link has a witness. See the longer field notes in git history for the first three sessions; rebuild script: `council/.../2026-12-10-1900/build_kbl_rd.py`.
2. `hunt-hd-aspirin-chlorate.md` — literature hunt (started 2026-12-10 19:47 CET; links L1–L370) of published links among **DNA, HD, HTT, aspirin, potassium chlorate / K+ buffering (Kir4.1)**, with a "Where the chain stands" table, the **L33 chain** hop table and a status table of Steven's human leads at the top. Every positive link quotes a fetched abstract or open full text; absent pairs are logged with query counts. Steven's uncited readings stay tagged as readings, never as links. (Desk tidy rd/2026-12-11-1809: the per-session extension list that stood here is in git history, kbl main commit aac16c8 and earlier.)

## Tags (this layer)
* **[S]** source quote (exact paper bytes / abstract quote; `kind: source_quote`). Repo-wide README [S] = Steven's words — kept apart by `kind`.
* **[R]** check (og_check format/bytes; hub_verdict).
* **[I]** interpretation (r, phase of rejected entries).

Latest hunt add: **L564** (rd/2026-12-27-0617, PMID:42864685 / PMC13660197: human ALS spinal cord capillary BBB integrity loss & LAMA1low perivascular fibroblast remodeling, with L561 PMID:43226619 human HD Phase I IV ER2001 EV-delivered HTT-siRNA n=10 NCT06024265 [3/10 Grade 1 elevated CSF opening pressures], L562 PMID:43087054 / PMC13810681 human n=437 8-group CSF synaptic biomarkers elevated in AD vs lowest/below-control in HD especially beta-synuclein, and L563 PMID:43180131 SOD1G93A ALS & SMA mouse perineuronal AQP4 enrichment; all 0 prior hits, echo-marked independent of L33; links.jsonl = 603 rows, known gap L85-L87; no L33 hop closed). Latest desk tidy: **rd/2026-12-27-0410** (folded L545-L560; previous README paragraph moved verbatim to the end of hunt-hd-aspirin-chlorate.md under "### Moved by desk tidy rd/2026-12-27-0410").

## Open
1. r formula (DESIGN-v0 O13/O16); merging two pins of one paper; source-tier field; refresh queued verdicts.
2. Hunt open steps (desk tidy rd/2026-12-11-1809; per-session history of this item in git, kbl main aac16c8 and earlier): human striatal Kir4.1 **protein/function** still open; human aspirin-vs-HD **outcome** study still absent; Kaliumchlorat–HD disease link still absent (PubMed chlorate∧Huntington = 0; L32 is Parkinsonian, not HD); L33 chain hops 1–5 not closed with a human source joined to CDKN1A in HD (see the L33 chain table); Kir4.1∧p21 is "searched, not found" (scoped), not "witnessed absent"; testable lead unchanged: salicylate/aspirin on huntingtin cleavage + somatic CAG in human HD iPSC.
3. Leave the open repo-wide **[S]** clash naming for Steven.
