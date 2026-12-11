# Layer `rd`: KBL's first knowledge layer (rare-disease reading links)

Status: **v0, 2026-12-10** (hunt file extended through session rd/2026-12-11-1937, highest link **L112**). Built by Moin from OpenGoat rare-disease ("rd") desk sessions of the council (private repo StevenHrovat/council, `opengoat/sessions/rd/…`). Nothing here is scored or used by a retriever yet.

## What the layer holds
1. `links.jsonl` — reading links from desk hand-ins: **(A, why, B)** with phase and graded yes-state r (DESIGN-v0). Each link has a witness. See the longer field notes in git history for the first three sessions; rebuild script: `council/.../2026-12-10-1900/build_kbl_rd.py`.
2. `hunt-hd-aspirin-chlorate.md` — literature hunt (started 2026-12-10 19:47 CET; links L1–L112) of published links among **DNA, HD, HTT, aspirin, potassium chlorate / K+ buffering (Kir4.1)**, with a "Where the chain stands" table, the **L33 chain** hop table and a status table of Steven's human leads at the top. Every positive link quotes a fetched abstract or open full text; absent pairs are logged with query counts. Steven's uncited readings stay tagged as readings, never as links. (Desk tidy rd/2026-12-11-1809: the per-session extension list that stood here is in git history, kbl main commit aac16c8 and earlier.)

## Tags (this layer)
* **[S]** source quote (exact paper bytes / abstract quote; `kind: source_quote`). Repo-wide README [S] = Steven's words — kept apart by `kind`.
* **[R]** check (og_check format/bytes; hub_verdict).
* **[I]** interpretation (r, phase of rejected entries).

Latest hunt add: see the hunt file's "Where the chain stands" and L33 chain tables (highest link **L114**, session rd/2026-12-11-2030: mutant HTT → CAG-length-dependent global DNA hypomethylation and a direct DNMT3B association in human isogenic iPSC cerebral organoids, PMID 43138045, hop-1 upstream side-witness, CDKN1A not named, no hop closed; before it L113, session rd/2026-12-11-1958: homozygous ERCC4 variant → late-onset chorea (HD phenocopy, caudate preserved), human case report, PMID 39652212, NER side-witness, no hop; before it L112, session rd/2026-12-11-1937: aspirin + HDAC inhibitor augments p21 protein by slower degradation, not promoter, human ovarian cancer cells, PMID 20404564, hop 2 side-witness, no hop closed; before it L111, session rd/2026-12-11-1906: mutant htt/expanded polyQ affects Jab1–p27(Kip1), p27 accumulates in HD patient brains, PMID 22426400; p27 not p21, no hop closed; before it L110/L109, session rd/2026-12-11-1836; L108, session rd/2026-12-11-1809). No L33 hop beyond the anchor is closed. The running "Latest hunt add" log (sessions rd/2026-12-11-0111 to 1416) that stood here was shortened by desk tidy rd/2026-12-11-1809; the full text is in git history (kbl main commit aac16c8 and earlier), and each session's hunt record is in the hunt file.

## Open
1. r formula (DESIGN-v0 O13/O16); merging two pins of one paper; source-tier field; refresh queued verdicts.
2. Hunt open steps (desk tidy rd/2026-12-11-1809; per-session history of this item in git, kbl main aac16c8 and earlier): human striatal Kir4.1 **protein/function** still open; human aspirin-vs-HD **outcome** study still absent; Kaliumchlorat–HD disease link still absent (PubMed chlorate∧Huntington = 0; L32 is Parkinsonian, not HD); L33 chain hops 1–5 not closed with a human source joined to CDKN1A in HD (see the L33 chain table); Kir4.1∧p21 is "searched, not found" (scoped), not "witnessed absent"; testable lead unchanged: salicylate/aspirin on huntingtin cleavage + somatic CAG in human HD iPSC.
3. Leave the open repo-wide **[S]** clash naming for Steven.
