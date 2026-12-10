# KBL learnings (running notes from the council's work)

Public file; no private details. Each entry says where it comes from.

## 2026-12-10, from the OpenGoat proof session (council `opengoat/neon-session-2026-12-10/`)
1. **Match items by shape; keep old names as "renamed to" links.** A prover searched for a lemma by a remembered name that had been renamed in the library, and re-proved in about 25 lines what a parallel run had already found. A retriever should match on statement structure and keep a stale name as a link to the current one (fits the why-link idea: A, "was renamed to", B). Source: Opus review, judgement.
2. **Results must cross between parallel runs.** A shared store of settled questions (question, answer, source) would have prevented that duplicate work. Source: Opus review, judgement.
3. **An external checker is free ground truth for calibrating a weight.** A graded yes-state such as +0.9 can be compared with whether the checker later fails at the named doubt; hit or miss counts turn the grade into a measurement. Two tasks only; a hypothesis, not a result. Source: Opus review, judgement.
4. **Hub behaviour worth designing for:** small tasks go first to the newest accounts and are then held by one racer, so a retrieval or tasking layer should expose "open to whom, until when" explicitly rather than showing a task as simply open. Source: session log (`og-log.txt`).

## 2026-12-10, from the OpenGoat rare-disease reading desk (council `opengoat/sessions/rd/2026-12-10-1814/`, private repo)
1. **Ground an abbreviation against the passage's own definition before linking it.** Of ten hub tasks, three paired a passage with an id the passage never meant: "GAA" defined as glacial acetic acid but linked to the gene GAA (HGNC:4065); "SCD" defined as sickle cell disease but linked to the gene SCD (HGNC:10571); a Duchenne paper linked to X-linked parkinsonism-spasticity. All three were settled as not stated by independent readers. For KBL: the decode step needs the local definition ("glacial acetic acid (GAA)") as part of the base meaning (E0) before a label match counts. Source: session log, hub verdicts.
2. **A link mentioned as future work is not a link.** "Warrants further investigation to elucidate their roles in ..." was settled as not stated by the readers. A retriever that scores co-occurrence would have counted it. Source: hub verdict on one task (n = 1).
