# Council harness: changelog

One line per change: date, session, what changed and why (see `GOVERNANCE.md`).

- 2026-12-10, harness build (council session): first version in StevenHrovat/council `harness/` (brief, ask, lock, pace, session, step), commit a3dbb06.
- 2026-12-10, follow-up after Steven 20:26: moved to StevenHrovat/kbl `harness/` as the canonical home; council root made configurable (default /workspace/council); per-front worker rules added to briefs from `rules/`; `fronts.json` got an `_about` key that the loader now skips (it crashed `lock` before); governance added.
- 2026-12-10, meta round (data flows; council session `meta/2026-12-10-2146`): added front `meta` to `fronts.json` (no packs, no rules, own lock file) for design rounds; `dryrun.sh` section 1c checks that a meta brief builds with exactly 3 parts; new proposal `DATAFLOW.md` and drafts `outbound/drafts.md` (nothing posted, no repo restructured).
- 2026-12-10, hunt/2026-12-10-2205: `council brief` for Lean fronts (pnp, hunt) auto-appends toolkit pointers + toolkit README (pinned-Mathlib table); rd/meta unchanged. dryrun checks part counts 7/5/3.
- 2026-12-10, hunt/2026-12-10-2205: dryrun §5 seeds a young fake pnp lock so BUSY(exit 3) does not depend on Front A being live.
- 2026-12-11, Steven decision (vAPI terminology, option 3): `rules/hunt.md` vAPI line no longer says "NO definition exists"; it points to docs/HOWTO-VAPI.md and states the two sourced meanings are kept named apart (letters unexpanded, nothing merged or invented). Text only; no og verb or safety rule changed; dryrun.sh passes (0 failures).
- 2026-12-11, Steven t1606 (full step forward asked of the Desks): added `harness/odp` + `harness/setup.json`, the MINTED harness (L-alg-001 DESIGN step S6, minimal: status / check / mint; `odp og` only prints, never runs og). Every check quotes its desk-file source; `mint` refuses while any check fails. `dryrun.sh` section 9 tests it (0 failures). No og verb or safety rule changed. First run: pressing hash 8 of 16, no mint written (docs/DECISIONS.md D-002).
