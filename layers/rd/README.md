# Layer `rd`: KBL's first knowledge layer (rare-disease reading links)

Status: **v0, 2026-12-10.** Built by Moin from OpenGoat rare-disease ("rd") desk sessions of the council (private repo StevenHrovat/council, `opengoat/sessions/rd/…`). Nothing here is scored or used by a retriever yet.

## What the layer holds
1. `links.jsonl` — reading links from desk hand-ins: **(A, why, B)** with phase and graded yes-state r (DESIGN-v0). Each link has a witness. See the longer field notes in git history for the first three sessions; rebuild script: `council/.../2026-12-10-1900/build_kbl_rd.py`.
2. `hunt-hd-aspirin-chlorate.md` — literature hunt (2026-12-10 19:47 CET, extended 20:19 CET: +L17-L21 and a GSE3790 Kir4.1 re-analysis); extended 20:45 CET: +L22-L29 IKK/NF-κB + human 8OHdG contradiction; extended 21:06 CET session 2102: +L30–L31; extended 21:33 CET session 2124: +L32 chlorate ClO₃⁻→human iPSC DA neuron senescence / Parkinsonian zebrafish, chlorate∧HD = 0; later sessions +L33–L35; session 2220 (22:35 CET): +L36/L37 and an 'L33 chain' hop table under 'Where the chain stands'; session 2026-12-10-2300 (23:03 CET): +L38–L42, Foxp1/iPSC upstream pieces, aspirin-senescence, COX-pathway PGJ2 → proteasome-assembly lens) of published links among **DNA, HD, HTT, aspirin, potassium chlorate / K+ buffering (Kir4.1)**, with a "Where the chain stands" table. Every positive link quotes a fetched abstract or open full text; absent pairs are logged with query counts. Steven's uncited readings stay tagged as readings, never as links.

## Tags (this layer)
* **[S]** source quote (exact paper bytes / abstract quote; `kind: source_quote`). Repo-wide README [S] = Steven's words — kept apart by `kind`.
* **[R]** check (og_check format/bytes; hub_verdict).
* **[I]** interpretation (r, phase of rejected entries).

## Open
1. r formula (DESIGN-v0 O13/O16); merging two pins of one paper; source-tier field; refresh queued verdicts.
2. Hunt open steps: human striatal Kir4.1 **protein/function** still open (human snRNA-seq HD papers cite Tong, no primary KCNJ10); human aspirin-vs-HD **outcome** study still absent; Kaliumchlorat–HD disease link still absent (PubMed chlorate∧Huntington = 0) though L32 now shows chlorate ClO₃⁻ neurotoxicity in human iPSC DA neurons (Parkinsonian, not HD). L33 chain: hop 1 (mHTT represses p21 promoter, L36) and hop 4 (p21 needed for neuroprotection, L37) are model-only; hops 2 (aspirin) and 3 (chlorate/K+) open. Session 2026-12-10-2300: hop 1 gained human pieces (L38 Foxp1 loss in HD striatum, L39 CDKN1A in human HD iPSC, sign differs by line) but is not closed; hop 5 (Steven's COX-2 lens) has sources for COX products acting on proteasome assembly (L41/L42), none in HD. Testable lead unchanged: salicylate/aspirin on huntingtin cleavage + somatic CAG in human HD iPSC. Session 2026-12-10-2347: hop 1 gained L47 (HES4 promoter epigenetic loss in human HD cortex, P21 dysregulated — reported up, opposite to L33's MSN drop; HES4 represses P21 in human neuroblastoma) and L48 (p53 up in HD patient brains); still not closed. Kir4.1∧p21 is 'searched, not found' (scoped), not 'witnessed absent'. Session 2026-12-11-0001: +L49 (PMID 39963753) tumour PGE2→neuronal senescence with CDKN1A as marker in human glioblastoma single-cell — hop 5 side-witness, not HD, COX-2 not named.
3. Leave the open repo-wide **[S]** clash naming for Steven.
