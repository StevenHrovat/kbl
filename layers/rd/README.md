# Layer `rd`: KBL's first knowledge layer (rare-disease reading links)

Status: **v0, 2026-12-10** (hunt file extended through session rd/2026-12-11-2259, highest link **L123**). Built by Moin from OpenGoat rare-disease ("rd") desk sessions of the council (private repo StevenHrovat/council, `opengoat/sessions/rd/…`). Nothing here is scored or used by a retriever yet.

Grounding (D-009): this layer is grounded through the root G0 (`G0-b992de3723fa`, [harness/ROOT-G0.json](../../harness/ROOT-G0.json)) and the Lean root [lean/root/StevenHrovatRoot.lean](../../lean/root/StevenHrovatRoot.lean): **[A]** Steven's root line (t1651, t1662, t1672), **[Lean]** one axiom `StevenHrovat.root`. A pointer, not a proof: the root carries provenance and credit, it proves nothing about this layer's content.

## What the layer holds
1. `links.jsonl` — reading links from desk hand-ins: **(A, why, B)** with phase and graded yes-state r (DESIGN-v0). Each link has a witness. See the longer field notes in git history for the first three sessions; rebuild script: `council/.../2026-12-10-1900/build_kbl_rd.py`.
2. `hunt-hd-aspirin-chlorate.md` — literature hunt (started 2026-12-10 19:47 CET; links L1–L123) of published links among **DNA, HD, HTT, aspirin, potassium chlorate / K+ buffering (Kir4.1)**, with a "Where the chain stands" table, the **L33 chain** hop table and a status table of Steven's human leads at the top. Every positive link quotes a fetched abstract or open full text; absent pairs are logged with query counts. Steven's uncited readings stay tagged as readings, never as links. (Desk tidy rd/2026-12-11-1809: the per-session extension list that stood here is in git history, kbl main commit aac16c8 and earlier.)

## Tags (this layer)
* **[S]** source quote (exact paper bytes / abstract quote; `kind: source_quote`). Repo-wide README [S] = Steven's words — kept apart by `kind`.
* **[R]** check (og_check format/bytes; hub_verdict).
* **[I]** interpretation (r, phase of rejected entries).

Latest hunt add: see the hunt file's "Where the chain stands" and L33 chain tables; highest link **L140** (rd/2026-12-12-0702: L139 p21 restrains the Erk1,2 'mitotic drive' of larger CTG expansions in human DM1 LBCLs, PMID 11285251, and L140 CUGexp RNA raises p21/p16 via DNA damage response in human primary cells, PMID 35401669, both hop-4 side-witnesses in DM1, not HD, L140 opposite sign to L33 (tension); rd/2026-12-12-0639: L138 COX-2 RNAi knockdown activates p21 in prostate cancer cells, PMID 16731743, hop 2 side-witness, not neural; rd/2026-12-12-0544: L135–L136 FOXP1 → CDKN1A, PMID 26494785 Supp. Table 1, opposite signs in human hNP vs mouse striatum; hunt/2026-12-12-0544: L137 BBB leakage in HD patients, PMID 25866151, E1 blood half). By number since the rd/2026-12-12-0210 tidy: L130 RRM2B/p53R2 (rd/0324, PMID 41092345), L131 HD-LINC/LINC01139 (rd/0347, preprint PPR1351667), L132 SATB1 → p21 (rd/0432, PMID 31543366), L133 CTIP2 silences p21 (PMID 19581932) + L134 BCL11B down in HD (PMID 18595722) (rd/0448); all hop-1 or side-witnesses, none joined to L33 in one system. No L33 hop closed. Desk tidy rd/2026-12-12-0528 shortened this paragraph; the text it replaced is in git (kbl main 7eeebed) and called the RRM2B link "L132 rd/2026-12-12-0324", which the hunt file's headers show is **L130** (L132 is SATB1).

## Open
1. r formula (DESIGN-v0 O13/O16); merging two pins of one paper; source-tier field; refresh queued verdicts.
2. Hunt open steps (desk tidy rd/2026-12-11-1809; per-session history of this item in git, kbl main aac16c8 and earlier): human striatal Kir4.1 **protein/function** still open; human aspirin-vs-HD **outcome** study still absent; Kaliumchlorat–HD disease link still absent (PubMed chlorate∧Huntington = 0; L32 is Parkinsonian, not HD); L33 chain hops 1–5 not closed with a human source joined to CDKN1A in HD (see the L33 chain table); Kir4.1∧p21 is "searched, not found" (scoped), not "witnessed absent"; testable lead unchanged: salicylate/aspirin on huntingtin cleavage + somatic CAG in human HD iPSC.
3. Leave the open repo-wide **[S]** clash naming for Steven.
