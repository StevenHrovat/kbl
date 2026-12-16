# Layer `rd`: KBL's first knowledge layer (rare-disease reading links)

Status: **v0, 2026-12-10** (hunt file extended through session rd/2026-12-15-1941, highest link **L304**; desk tidy rd/2026-12-15-2019). Built by Moin from OpenGoat rare-disease ("rd") desk sessions of the council (private repo StevenHrovat/council, `opengoat/sessions/rd/…`). Nothing here is scored or used by a retriever yet.

Grounding (D-009): this layer is grounded through the root G0 (`G0-b992de3723fa`, [harness/ROOT-G0.json](../../harness/ROOT-G0.json)) and the Lean root [lean/root/StevenHrovatRoot.lean](../../lean/root/StevenHrovatRoot.lean): **[A]** Steven's root line (t1651, t1662, t1672), **[Lean]** one axiom `StevenHrovat.root`. A pointer, not a proof: the root carries provenance and credit, it proves nothing about this layer's content.

## What the layer holds
1. `links.jsonl` — reading links from desk hand-ins: **(A, why, B)** with phase and graded yes-state r (DESIGN-v0). Each link has a witness. See the longer field notes in git history for the first three sessions; rebuild script: `council/.../2026-12-10-1900/build_kbl_rd.py`.
2. `hunt-hd-aspirin-chlorate.md` — literature hunt (started 2026-12-10 19:47 CET; links L1–L304) of published links among **DNA, HD, HTT, aspirin, potassium chlorate / K+ buffering (Kir4.1)**, with a "Where the chain stands" table, the **L33 chain** hop table and a status table of Steven's human leads at the top. Every positive link quotes a fetched abstract or open full text; absent pairs are logged with query counts. Steven's uncited readings stay tagged as readings, never as links. (Desk tidy rd/2026-12-11-1809: the per-session extension list that stood here is in git history, kbl main commit aac16c8 and earlier.)

## Tags (this layer)
* **[S]** source quote (exact paper bytes / abstract quote; `kind: source_quote`). Repo-wide README [S] = Steven's words — kept apart by `kind`.
* **[R]** check (og_check format/bytes; hub_verdict).
* **[I]** interpretation (r, phase of rejected entries).

Latest hunt session: **rd/2026-12-16-0910** (run-0909-1216): text only. No new link. Witnessed "no" re-dated for a human aspirin-vs-HD outcome study (32 hits, 26 new, none measures one) and for p53 Ser46/Pin1 with CDKN1A in HD. PMID 42210302 zQ175 atlas full text names no Cdkn1a (supplement not read). Previous: **rd/2026-12-16-0830** (run-0830-1216) — text only; L305 (PMID 21742035, DM1 muscle cells: Cox-2/PGE2 up with large CTG expansions, aspirin restores differentiation; no instability readout); witnessed "no" for aspirin vs repeat instability beyond sources already held; Q-rdhunt-050 still open; no L33 hop. Previous: **rd/2026-12-16-0804** (run-0802-1216) — text only; L303 (PMID 22941650, human astrocytes: MutSβ promotes CTG·CAG expansion, MSH6 knockdown no effect) + L304 (PMID 18930147, HD KI mice: Msh3 required for striatal somatic expansion); Q-rdhunt-050 narrowed not closed; aspirin∧MSH3 expression PubMed still only L302 (MSH3 unmeasured). No take (paper kinds_off; claim empty; counters off-topic). Previous: rd/2026-12-16-0726 L302 + desk tidy.

## Open
1. r formula (DESIGN-v0 O13/O16); merging two pins of one paper; source-tier field; refresh queued verdicts.
2. Hunt open steps (desk tidy rd/2026-12-11-1809; per-session history of this item in git, kbl main aac16c8 and earlier): human striatal Kir4.1 **protein/function** still open; human aspirin-vs-HD **outcome** study still absent; Kaliumchlorat–HD disease link still absent (PubMed chlorate∧Huntington = 0; L32 is Parkinsonian, not HD); L33 chain hops 1–5 not closed with a human source joined to CDKN1A in HD (see the L33 chain table); Kir4.1∧p21 is "searched, not found" (scoped), not "witnessed absent"; testable lead unchanged: salicylate/aspirin on huntingtin cleavage + somatic CAG in human HD iPSC.
3. Leave the open repo-wide **[S]** clash naming for Steven.