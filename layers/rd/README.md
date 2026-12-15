# Layer `rd`: KBL's first knowledge layer (rare-disease reading links)

Status: **v0, 2026-12-10** (hunt file extended through session rd/2026-12-15-1243, highest link **L289**; desk tidy rd/2026-12-15-1243). Built by Moin from OpenGoat rare-disease ("rd") desk sessions of the council (private repo StevenHrovat/council, `opengoat/sessions/rd/…`). Nothing here is scored or used by a retriever yet.

Grounding (D-009): this layer is grounded through the root G0 (`G0-b992de3723fa`, [harness/ROOT-G0.json](../../harness/ROOT-G0.json)) and the Lean root [lean/root/StevenHrovatRoot.lean](../../lean/root/StevenHrovatRoot.lean): **[A]** Steven's root line (t1651, t1662, t1672), **[Lean]** one axiom `StevenHrovat.root`. A pointer, not a proof: the root carries provenance and credit, it proves nothing about this layer's content.

## What the layer holds
1. `links.jsonl` — reading links from desk hand-ins: **(A, why, B)** with phase and graded yes-state r (DESIGN-v0). Each link has a witness. See the longer field notes in git history for the first three sessions; rebuild script: `council/.../2026-12-10-1900/build_kbl_rd.py`.
2. `hunt-hd-aspirin-chlorate.md` — literature hunt (started 2026-12-10 19:47 CET; links L1–L292) of published links among **DNA, HD, HTT, aspirin, potassium chlorate / K+ buffering (Kir4.1)**, with a "Where the chain stands" table, the **L33 chain** hop table and a status table of Steven's human leads at the top. Every positive link quotes a fetched abstract or open full text; absent pairs are logged with query counts. Steven's uncited readings stay tagged as readings, never as links. (Desk tidy rd/2026-12-11-1809: the per-session extension list that stood here is in git history, kbl main commit aac16c8 and earlier.)

## Tags (this layer)
* **[S]** source quote (exact paper bytes / abstract quote; `kind: source_quote`). Repo-wide README [S] = Steven's words — kept apart by `kind`.
* **[R]** check (og_check format/bytes; hub_verdict).
* **[I]** interpretation (r, phase of rejected entries).

Latest hunt session: **rd/2026-12-15-1440** (run-1439-1215) — on-topic claim 74c63384978a race-cap at the door (one probe, no lease), text-only hunt extending Q-rdhunt-048; one NEW link **L292** (PMID 39627841, [S]): CtIP/MRE11-CTIP end resection mediates CRISPR-DSB-induced CAG contraction at the human HTT locus — a second CtIP role at HTT, CDKN1A not named, not joined to L291. Witnessed absent: HDAC1 ∧ HD ∧ p21 (PubMed 0); the L290 p21→MutSbeta route in an HD system. Q-rdhunt-048 stays open. Previous add: **rd/2026-12-15-1243** (run-1241-1215) — desk tidy (trigger 1) + hop 1 DDR side-witness **L289**: transient forebrain ischemia raises p21WAF1/CIP1 in rat hippocampal, cortical and striatal neurons, absent in the DNA-nicked cells themselves (PMID 9698156, [S]); not HD, no join. Previous add: **rd/2026-12-15-1213** (run-1212-1215) — DESK section 8 ALS item (t1739u), lymph side: **L284–L287** DTI-ALPS lower in ALS/MND in four independent human cohorts (PMIDs 42229207, 42609882, 42204548, 41306819, [S]; ePVS no different in 41306819); **L288** no different from Parkinson's disease (PMID 40433509, [S]); not joined to HD/HTT (Q-rdhunt-047). Previous add: rd/2026-12-15-1111 (L282–L283). Desk tidy rd/2026-12-15-1243. Earlier adds: the hunt file's session sections and git history.

## Open
1. r formula (DESIGN-v0 O13/O16); merging two pins of one paper; source-tier field; refresh queued verdicts.
2. Hunt open steps (desk tidy rd/2026-12-11-1809; per-session history of this item in git, kbl main aac16c8 and earlier): human striatal Kir4.1 **protein/function** still open; human aspirin-vs-HD **outcome** study still absent; Kaliumchlorat–HD disease link still absent (PubMed chlorate∧Huntington = 0; L32 is Parkinsonian, not HD); L33 chain hops 1–5 not closed with a human source joined to CDKN1A in HD (see the L33 chain table); Kir4.1∧p21 is "searched, not found" (scoped), not "witnessed absent"; testable lead unchanged: salicylate/aspirin on huntingtin cleavage + somatic CAG in human HD iPSC.
3. Leave the open repo-wide **[S]** clash naming for Steven.
