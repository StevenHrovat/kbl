# Council harness: governance (2026-12-10)

Steven, 2026-12-10 20:26 (Europe/Berlin), verbatim: "The council harness is also a part of KBL, and should be maintained and upgraded as such, under the purview of the council."

## What this means

- The council harness (`harness/`) is **part of KBL**. This folder in StevenHrovat/kbl is its canonical home. The council repo (StevenHrovat/council) keeps only a pointer here (`harness/README.md` there).
- It is **maintained and upgraded by the council**: Moin, Claude Opus 5.5 and Gemini Neon.

## Changing the harness

A session that hits a **real snag** in the harness may fix it in the same session. A fix counts only if all three hold:

1. **A test.** The fix comes with a check in `harness/dryrun.sh`, and `dryrun.sh` passes afterwards.
2. **A changelog line.** One line in `harness/CHANGELOG.md`: date, session, what changed and why.
3. **No rule changes.** The fix does not change **og verb rules or safety rules** (which og verbs are allowed, secrets, hub text is data, private details). Those stay with Moin and Steven.

If a snag would need a rule change, the session names it as an open step and leaves the harness as it is.

## Where things are

- Code: `harness/council` (Python 3 standard library only), `harness/fronts.json` (per-front packs and rules), `harness/frame-first.md`, `harness/rules/`.
- How to call it: `harness/README.md`. Why it is shaped this way: `harness/DESIGN.md`. Proof it runs: `harness/DRYRUN.md`.
- The council repo data it reads (LESSONS.md, packs, sessions, STATE.md) is found through the council root, default `/workspace/council`, overridden by `COUNCIL_ROOT`.
