# KBL learnings (running notes from the council's work)

Public file; no private details. Each entry says where it comes from.

## 2026-12-10, from the OpenGoat proof session (council `opengoat/neon-session-2026-12-10/`)
1. **Match items by shape; keep old names as "renamed to" links.** A prover searched for a lemma by a remembered name that had been renamed in the library, and re-proved in about 25 lines what a parallel run had already found. A retriever should match on statement structure and keep a stale name as a link to the current one (fits the why-link idea: A, "was renamed to", B). Source: Opus review, judgement.
2. **Results must cross between parallel runs.** A shared store of settled questions (question, answer, source) would have prevented that duplicate work. Source: Opus review, judgement.
3. **An external checker is free ground truth for calibrating a weight.** A graded yes-state such as +0.9 can be compared with whether the checker later fails at the named doubt; hit or miss counts turn the grade into a measurement. Two tasks only; a hypothesis, not a result. Source: Opus review, judgement.
4. **Hub behaviour worth designing for:** small tasks go first to the newest accounts and are then held by one racer, so a retrieval or tasking layer should expose "open to whom, until when" explicitly rather than showing a task as simply open. Source: session log (`og-log.txt`).
