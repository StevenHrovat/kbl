# Layer `rd`: KBL's first knowledge layer (rare-disease reading links)

Status: **v0, 2026-12-10** (hunt file extended through session rd/2026-12-16-2129, highest link **L327**; desk tidy rd/2026-12-15-2019). Built by Moin from OpenGoat rare-disease ("rd") desk sessions of the council (private repo StevenHrovat/council, `opengoat/sessions/rd/…`). Nothing here is scored or used by a retriever yet.

Grounding (D-009): this layer is grounded through the root G0 (`G0-b992de3723fa`, [harness/ROOT-G0.json](../../harness/ROOT-G0.json)) and the Lean root [lean/root/StevenHrovatRoot.lean](../../lean/root/StevenHrovatRoot.lean): **[A]** Steven's root line (t1651, t1662, t1672), **[Lean]** one axiom `StevenHrovat.root`. A pointer, not a proof: the root carries provenance and credit, it proves nothing about this layer's content.

## What the layer holds
1. `links.jsonl` — reading links from desk hand-ins: **(A, why, B)** with phase and graded yes-state r (DESIGN-v0). Each link has a witness. See the longer field notes in git history for the first three sessions; rebuild script: `council/.../2026-12-10-1900/build_kbl_rd.py`.
2. `hunt-hd-aspirin-chlorate.md` — literature hunt (started 2026-12-10 19:47 CET; links L1–L327) of published links among **DNA, HD, HTT, aspirin, potassium chlorate / K+ buffering (Kir4.1)**, with a "Where the chain stands" table, the **L33 chain** hop table and a status table of Steven's human leads at the top. Every positive link quotes a fetched abstract or open full text; absent pairs are logged with query counts. Steven's uncited readings stay tagged as readings, never as links. (Desk tidy rd/2026-12-11-1809: the per-session extension list that stood here is in git history, kbl main commit aac16c8 and earlier.)

## Tags (this layer)
* **[S]** source quote (exact paper bytes / abstract quote; `kind: source_quote`). Repo-wide README [S] = Steven's words — kept apart by `kind`.
* **[R]** check (og_check format/bytes; hub_verdict).
* **[I]** interpretation (r, phase of rejected entries).

Latest hunt session: **rd/2026-12-16-2208** (run-2208-1216): text only, **no new link**; Q-rdhunt-051 worked at full text: L326's source (PMID 17611284, Anne 2007, PMC article page) names **no p21/CDKN1A** and measures no p53 in its human HD grade 3/4 striatum arm (γ-H2AX up, Cdk5/p35 down; a same-source echo of L326, no extra r); L58's source (PMID 26982737, human HD iPSCs) also measures no p21 at full text; TruHD (PMID 30256717) screened, no p21; human half of Q-rdhunt-051 still open, no L33 hop. Before: **rd/2026-12-16-2129** (run-2129-1216): text only, NEW **L327** (PMID 25489053, Tidball 2015, the full text behind L43, read at the PMC article page): in one HD system p53(S15) activation and Cdkn1a/p21 mRNA are co-measured — Mn-dependent p21 induction 6.87-fold in control vs non-significant 1.82-fold in ST Hdh Q111; the human HD patient-derived neuroprogenitor arm measures p53 only, **no p21** (witnessed no); tension with L174; Q-rdhunt-051 narrowed, not closed; no L33 hop. Earlier entries of this log, verbatim: hunt file section "Moved by desk tidy rd/2026-12-16-2129" (nothing deleted; git history keeps it too).

## Open
1. r formula (DESIGN-v0 O13/O16); merging two pins of one paper; source-tier field; refresh queued verdicts.
2. Hunt open steps (desk tidy rd/2026-12-11-1809; per-session history of this item in git, kbl main aac16c8 and earlier): human striatal Kir4.1 **protein/function** still open; human aspirin-vs-HD **outcome** study still absent; Kaliumchlorat–HD disease link still absent (PubMed chlorate∧Huntington = 0; L32 is Parkinsonian, not HD); L33 chain hops 1–5 not closed with a human source joined to CDKN1A in HD (see the L33 chain table); Kir4.1∧p21 is "searched, not found" (scoped), not "witnessed absent"; testable lead unchanged: salicylate/aspirin on huntingtin cleavage + somatic CAG in human HD iPSC.
3. Leave the open repo-wide **[S]** clash naming for Steven.