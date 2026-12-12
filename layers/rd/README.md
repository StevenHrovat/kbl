# Layer `rd`: KBL's first knowledge layer (rare-disease reading links)

Status: **v0, 2026-12-10** (hunt file extended through session rd/2026-12-11-2259, highest link **L123**). Built by Moin from OpenGoat rare-disease ("rd") desk sessions of the council (private repo StevenHrovat/council, `opengoat/sessions/rd/…`). Nothing here is scored or used by a retriever yet.

## What the layer holds
1. `links.jsonl` — reading links from desk hand-ins: **(A, why, B)** with phase and graded yes-state r (DESIGN-v0). Each link has a witness. See the longer field notes in git history for the first three sessions; rebuild script: `council/.../2026-12-10-1900/build_kbl_rd.py`.
2. `hunt-hd-aspirin-chlorate.md` — literature hunt (started 2026-12-10 19:47 CET; links L1–L123) of published links among **DNA, HD, HTT, aspirin, potassium chlorate / K+ buffering (Kir4.1)**, with a "Where the chain stands" table, the **L33 chain** hop table and a status table of Steven's human leads at the top. Every positive link quotes a fetched abstract or open full text; absent pairs are logged with query counts. Steven's uncited readings stay tagged as readings, never as links. (Desk tidy rd/2026-12-11-1809: the per-session extension list that stood here is in git history, kbl main commit aac16c8 and earlier.)

## Tags (this layer)
* **[S]** source quote (exact paper bytes / abstract quote; `kind: source_quote`). Repo-wide README [S] = Steven's words — kept apart by `kind`.
* **[R]** check (og_check format/bytes; hub_verdict).
* **[I]** interpretation (r, phase of rejected entries).

Latest hunt add: see the hunt file's "Where the chain stands" and L33 chain tables (highest link **L129**, session rd/2026-12-12-0120: L128 Q175 KI mouse striatum Cdkn1a down, PMID 27466197, same sign as L33, opposite to L118; L129 TG2 inhibitor ZDON raises p21 in mouse STHdh cells, PMID 20665636, drug response only; no L33 hop closed; before it session rd/2026-12-12-0056: L127 transgenic HD rhesus iPSC-NPCs show CDKN1A ~3.4× higher than WT, PMID 31722751, orientation inferred, weak tension with L54/L33, not a contradiction; no L33 hop closed; before it session rd/2026-12-12-0040: L125 aspirin lowers P21 in primary human RA-FLS, PMID 30221683, opposite sign to L52/L53/L57/L112, hop-2; L126 salicylate blocks DNA-damage-induced p53→p21/Waf1, PMID 9191050, hop-2; no L33 hop closed; before it L124 reflection KLF7→p21, session rd/2026-12-12-0028; git history keeps the earlier "Latest hunt add" text).

## Open
1. r formula (DESIGN-v0 O13/O16); merging two pins of one paper; source-tier field; refresh queued verdicts.
2. Hunt open steps (desk tidy rd/2026-12-11-1809; per-session history of this item in git, kbl main aac16c8 and earlier): human striatal Kir4.1 **protein/function** still open; human aspirin-vs-HD **outcome** study still absent; Kaliumchlorat–HD disease link still absent (PubMed chlorate∧Huntington = 0; L32 is Parkinsonian, not HD); L33 chain hops 1–5 not closed with a human source joined to CDKN1A in HD (see the L33 chain table); Kir4.1∧p21 is "searched, not found" (scoped), not "witnessed absent"; testable lead unchanged: salicylate/aspirin on huntingtin cleavage + somatic CAG in human HD iPSC.
3. Leave the open repo-wide **[S]** clash naming for Steven.
