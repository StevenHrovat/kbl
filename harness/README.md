# harness/council: how the routine would call it

Canonical home: **StevenHrovat/kbl `harness/`** (Steven, 2026-12-10 20:26: the harness is part of KBL, maintained by the council; see `GOVERNANCE.md`).

Python 3, standard library only. Command path: `/workspace/kbl/harness/council`.

Two roots:
- **Council root**, default `/workspace/council` (`COUNCIL_ROOT` overrides): `LESSONS.md`, the front packs, `opengoat/sessions/`, `STATE.md`.
- **Harness folder**, found from the script's own location: `fronts.json`, `frame-first.md`, `rules/`.

Lock files: `/workspace/og-neon/` (`COUNCIL_LOCK_DIR` overrides). The harness never runs `og`.

## One front, one session

```bash
C=/workspace/kbl/harness/council
cd /workspace/council && git pull --rebase                      # explicit, visible; the harness never pulls
$C lock rd take            # exit 0 took it; exit 3 BUSY (a lock younger than 3 h); a stale lock is replaced and said so
S=$($C session new rd)     # prints /workspace/council/opengoat/sessions/rd/YYYY-MM-DD-HHMM/ ; writes steps.md header + events.jsonl
$C step $S "og status --hub rd" -- /workspace/og-neon/bin/og status --hub rd     # stamps start/end/rc, prints scrubbed output
$C lock rd claim 157c192551bb  # exit 4 COLLISION if another running front holds the id (og take stays the routine's job)
$C brief rd $S/tasks/157c.md --session $S     # prints sha256 per part; writes $S/briefs/rd-157c.md (+ .parts.json)
$C ask opus $S/briefs/rd-157c.md --session $S --show    # transcript in $S/transcripts/, row in steps.md, exit 0 or 1 (124 = timeout)
$C step $S "og submit 157c192551bb" -- /workspace/og-neon/bin/og submit ...      # exact og args stay the routine's
$C lock rd release 157c192551bb
$C pace --write            # at session end: only the Pace table lines in council STATE.md change
$C lock rd free
```

Options go before positionals for `step` (`step --note X <session> <label> -- cmd`). `ask neon` uses `neon.sh`'s command (settings allow-list, `--add-dir`, 2400 s), `ask opus` uses `rdgo.sh`'s (`cd /tmp`, `bash -lc`, 300 s); `--timeout N` overrides, `--dry-run` prints the command and runs nothing. `lock all status` shows the three fronts.

## Brief order (fixed)

1. council `LESSONS.md` in full
2. the front's packs (council repo; pnp and hunt `opengoat/etm-pack/PACK.md`; rd `opengoat/rd-desk/discussion-27.md`)
3. the front's worker rules (harness `rules/<front>.md`)
4. the task file
5. `harness/frame-first.md` (the frame-first instruction)

The task file carries the worker's identity line (the old `brief-head.md` / `rd-brief-head.md`) and the task itself. Rules copies and their sources are listed in `fronts.json`; the originals in `/workspace/og-neon/` and the rd session folder stay in place for the running routine.

Note on overlap: `rules/pnp.md`, `rules/hunt.md` and `frame-first.md` each ask for a DMP frame with slightly different line counts (8-15, Front C's B, 8-15). `rules/rd.md` asks for 6-12 lines and adds a BREAK item. Both are included as copied; whether to merge them is Moin's call.

## What `pace` reads

`steps.md` (harness format and the hunt format), `log.md` (rd format), `README.md` step tables (pnp format), first that has rows. A row it owns ends with `<!--h-->` and is rewritten in place; a hand-written row with the same key is kept unless `--adopt`.

## Proof that it runs

`harness/dryrun.sh` (add `--real` for one tiny real call to each worker) runs every subcommand in a scratch dir on copies of the lock files and of STATE.md. Output from the kbl location is in `harness/DRYRUN.md`.

## odp: the MINTED harness (setup as pressing, then minting)

`harness/odp status` shows every check in `setup.json` (one per desk, each quoting the desk-file line it comes from) and the pressing hash, which is the number of failing checks. `harness/odp mint --write` writes `harness/SETUP-MINTED.json` (the next mint), and only when every check passes. Otherwise it refuses with exit 3. The manifest is the **artifact set** (D-005): verified hub results (judged task ids in the committed council `og status --json` snapshots), grounded entries (lines carrying a PMID/DOI/PMC/arXiv/GSE id, anchored by their L-ids), the open-question / contradiction ledger, and shape (headings, normalized sentences, code and Lean by content), over kbl `layers/ docs/ harness/ e0/ lean/` and the council knowledge files. Bookkeeping never mints: the desk counters ("Sessions since last desk tidy", "Last desk tidy"), `Status:` lines, layer README indexes, the CHANGELOG, wall-time stamps, reformats and verbatim moves. Each mint records its step kind(s) in `kinds` / `step`: VERIFY, GROUND (an outside source id), AUTHOR (a sentence grounded in Steven's own word: a turn-id citation or DMP discussion #26; D-008), RESOLVE, SHAPE, WITNESS (an item entered the ledger), GENESIS (first mint); the set is extensible (`STEP_KINDS` in `odp`). Replay backing: council `opengoat/MINT-SHAPE-EXPERIMENT.md`. If the manifest sha256 equals the last mint's, it writes nothing, prints "no change, still mint-N-<sha>" and exits 0. Its `desk-lock-quiet` check follows the routine's stale-lock rule (council `opengoat/ROUTINE.md`, Harness: "A lock is stale if steps.md is unchanged for 15 minutes and no agy or claude for that front is alive (pgrep)."): a lock blocks only while it is younger than 3 h and not stale by that rule. `harness/odp og ...` prints the og command and exits 3: odp never runs og. See docs/DECISIONS.md D-002.

Manifest format 2 (D-008, 2026-12-12): (1) AUTHOR is its own kind and its own atom class A; (2) a .lean file is a mint piece only once its sidecar <File>.lean.check says PASS (lines CHECK: PASS, sha256: prefix of the whitespace-normalized file bytes, no other CHECK: line; odp only reads it and never runs Lean); (3) ledger items carry stable ids, see docs/LEDGER-IDS.md and harness/ledger-ids. The first mint after the format change reads the change since the previous mint in format 1 and adds one SHAPE for the format (the chain is not rewritten). See docs/DECISIONS.md D-008.

Root G0 (D-009, 2026-12-12): `harness/odp root` verifies the three root inputs (`lean/root/StevenHrovatRoot.lean`, its PASS check log `StevenHrovatRoot.lean.check`, and the root line text `lean/root/ROOT-LINE.md`) and prints the root record; `odp root --write` writes `harness/ROOT-G0.json` once. G0 is a GENESIS-class ROOT record beneath the mint chain, not a step: its id is `G0-` + the first 12 hex of a sha256 over the inputs (path and sha256 of the raw bytes, in path order). Gate: the desk checks (tidy triggers, live locks) do not gate it; what does is the Lean root counting under D-008 (PASS log bound to its current bytes), the log's `#print axioms` lines naming no axiom beyond `StevenHrovat.root` and Lean's standard three (propext, Quot.sound, Classical.choice), exactly one declared axiom, and the exact root line in ROOT-LINE.md. A written G0 is never rewritten (changed inputs are refused; the same inputs are a no-op). Every mint after G0 carries `root: <G0 id>`; the first such mint also records the step kind ROOT. A mint refuses (exit 3) while a written G0 no longer verifies. `odp root --trace` walks the chain from the git history of SETUP-MINTED.json (every previous link checked) and shows G0 beneath its GENESIS. The id is traced to its inputs, never decoded back to them. ROOT-G0.json is bookkeeping, not a manifest atom. odp still never runs og or Lean. See docs/DECISIONS.md D-009.

- `harness/pin-check` (read-only): lists the E0 PIN and EK headers of the .pdl files, checks each EK names a declared E0 pin, and with `--copy TOKEN=PATH` compares a local copy's sha256 with its pin (Q-rootchain-007, E0 half; dryrun 5e).
- `harness/chain-check` (read-only): checks the DMP root chain across working copies of dmp, gravity, im and cm: direction (no copy points back up the chain), each held copy and nested copy against its PIN (the rungs' own recipe), VERSION, and with `--source` the held folder against `git archive` of the pinned commit; reports DIAMOND when one rung holds two commits of one repository (Q-rootchain-007 part b, Q-rootchain-008, retired council run-0233: diamonds are allowed, docs/HOWTO-ROOT-CHAIN.md item 8; dryrun 5f).
