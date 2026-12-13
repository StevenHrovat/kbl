# Layer `rd`: KBL's first knowledge layer (rare-disease reading links)

Status: **v0, 2026-12-10** (hunt file extended through session rd/2026-12-13-0007, highest link **L198**; desk tidy rd/2026-12-13-0007). Built by Moin from OpenGoat rare-disease ("rd") desk sessions of the council (private repo StevenHrovat/council, `opengoat/sessions/rd/…`). Nothing here is scored or used by a retriever yet.

Grounding (D-009): this layer is grounded through the root G0 (`G0-b992de3723fa`, [harness/ROOT-G0.json](../../harness/ROOT-G0.json)) and the Lean root [lean/root/StevenHrovatRoot.lean](../../lean/root/StevenHrovatRoot.lean): **[A]** Steven's root line (t1651, t1662, t1672), **[Lean]** one axiom `StevenHrovat.root`. A pointer, not a proof: the root carries provenance and credit, it proves nothing about this layer's content.

## What the layer holds
1. `links.jsonl` — reading links from desk hand-ins: **(A, why, B)** with phase and graded yes-state r (DESIGN-v0). Each link has a witness. See the longer field notes in git history for the first three sessions; rebuild script: `council/.../2026-12-10-1900/build_kbl_rd.py`.
2. `hunt-hd-aspirin-chlorate.md` — literature hunt (started 2026-12-10 19:47 CET; links L1–L191) of published links among **DNA, HD, HTT, aspirin, potassium chlorate / K+ buffering (Kir4.1)**, with a "Where the chain stands" table, the **L33 chain** hop table and a status table of Steven's human leads at the top. Every positive link quotes a fetched abstract or open full text; absent pairs are logged with query counts. Steven's uncited readings stay tagged as readings, never as links. (Desk tidy rd/2026-12-11-1809: the per-session extension list that stood here is in git history, kbl main commit aac16c8 and earlier.)

## Tags (this layer)
* **[S]** source quote (exact paper bytes / abstract quote; `kind: source_quote`). Repo-wide README [S] = Steven's words — kept apart by `kind`.
* **[R]** check (og_check format/bytes; hub_verdict).
* **[I]** interpretation (r, phase of rejected entries).

Latest hunt add: highest link **L202** (rd/2026-12-13-0154, L33 hop 1 upstream, DNA/CAG arm: L201 [R] reading of PMID 39938516 public GEO counts, Q140 HD mouse striatum Cdkn1a mRNA lower at 6 m and 12 m and restored by Msh3 knockout at 12 m, sign as L33, mouse bulk tissue; L202 [R] Cdkn1a promoter-TSS ATAC flat in Q140 NeuN+ striatal neurons, a witnessed no for the mouse side of the promoter-accessibility part; open step Q-rdhunt-032; no hop closed). Before that: highest link **L200** (rd/2026-12-13-0101, hop 5 / P42858 DNA-damage side-arm: L199 PMID 32683420, BPIFB4 lower in STHdh Q111 and LAV-BPIFB4 AAV prevents motor loss / mHTT aggregation in R6/2; L200 PMID 36499641, LAV-BPIFB4 blunts ΥH2AX and speeds DNA repair in STHdh Q111 (same lab); BPIFB4 ∧ (p21 OR CDKN1A OR p53) PubMed 0, witnessed absent; open step Q-rdhunt-031; no hop closed). Before that: highest link **L195** (rd/2026-12-12-2301, hop 3 potassium/KCC2). Read the state from the hunt file's "Where the chain stands" and "L33 chain" tables and its per-session sections; per-session adds are also in git history. Desk tidy rd/2026-12-13-0007 (trigger 1) moved the running paragraph that stood here (L191–L195 by session) verbatim to the hunt file section "Moved by desk tidy rd/2026-12-13-0007"; nothing deleted.

## Open
1. r formula (DESIGN-v0 O13/O16); merging two pins of one paper; source-tier field; refresh queued verdicts.
2. Hunt open steps (desk tidy rd/2026-12-11-1809; per-session history of this item in git, kbl main aac16c8 and earlier): human striatal Kir4.1 **protein/function** still open; human aspirin-vs-HD **outcome** study still absent; Kaliumchlorat–HD disease link still absent (PubMed chlorate∧Huntington = 0; L32 is Parkinsonian, not HD); L33 chain hops 1–5 not closed with a human source joined to CDKN1A in HD (see the L33 chain table); Kir4.1∧p21 is "searched, not found" (scoped), not "witnessed absent"; testable lead unchanged: salicylate/aspirin on huntingtin cleavage + somatic CAG in human HD iPSC.
3. Leave the open repo-wide **[S]** clash naming for Steven.
