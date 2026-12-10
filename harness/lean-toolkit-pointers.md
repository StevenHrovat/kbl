=== LEAN TOOLKIT POINTERS (auto-appended for Lean fronts pnp/hunt) ===

Canonical folder: `kbl/lean/toolkit/` (all compile on the OpenGoat judge image).
Pinned-Mathlib name table + full file list: see the toolkit README part that follows (or `kbl/lean/toolkit/README.md`).

Brick files (paste whole; if pasting BlockLookup and PairIndex together, delete the duplicate `getD_flatMap_block`):
- `vETM/VETM.lean` — `computableWithin_comp`, `decidableWithin_comp`, `*_mono`, `computableWithin_congr`, `computableWithin_id` + loop bricks
- `BlockLookup.lean`
- `PairIndex.lean`
- `TickBudget.lean`
- `DmpBridge.lean`

If the task needs ComputableWithin / DecidableWithin / TM2 / reduction / poly-time machine: use the vETM bricks BY NAME and paste them inline with names+docstrings visible.
If the statement has getD / finRange / flatMap / n*(n-1)/2: point to BlockLookup or PairIndex.
For plain TM2 composition see hub rests b57c9517ba32, 8ce749992af7, d90ab36b7b86.
Fleet findings in hub shape: English sentence then Lean over hub defs; no DMP words unless glossed via DmpBridge.
