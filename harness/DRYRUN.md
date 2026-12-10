# Dry run output from the kbl location, 2026-12-10 (Europe/Berlin, CET)

Command: `harness/dryrun.sh --real`, run from `/workspace/kbl-harness-work/harness` (a separate clone of StevenHrovat/kbl). The council root defaulted to `/workspace/council`. Scratch dirs live under /tmp and differ per run. One tiny real call to each worker ("Reply with exactly one line: the word OK").

```
scratch dir: /tmp/SCRATCH (sessions and locks live only there)

## 1. session new + brief (hashed parts)
session: /tmp/SCRATCH/sessions/hunt/2026-12-10-2028
front hunt, 5 parts, in this order:
  1  LESSONS.md (full text)                     21325 B  sha256 9a7d459b40c9  LESSONS.md
  2  ETM knowledge pack                         12721 B  sha256 bcaedb112cad  opengoat/etm-pack/PACK.md
  3  DMP BLOCK SOURCES + HOW TO WORK, Front C    2784 B  sha256 e3fbdcc7d12c  kbl harness/rules/hunt.md
  4  TASK                                          54 B  sha256 ac475535c0b6  /tmp/SCRATCH/task.md
  5  REQUIRED FRAME-FIRST INSTRUCTION            1335 B  sha256 445417b6be91  kbl harness/frame-first.md
BRIEF /tmp/SCRATCH/sessions/hunt/2026-12-10-2028/briefs/hunt-task.md  38591 bytes  sha256 01caf57289c1

## 1b. per-front worker rules are in the brief, after the packs and before the task
rules-listed pnp 1
rules-present pnp True
rules-listed rd 1
rules-present rd True
rules-listed hunt 1
rules-present hunt True
pnp order: LESSONS.md (fu>ETM knowledge >WORKER RULES, >TASK >
PASS pnp brief has its rules part
rd order: LESSONS.md (fu>DISCUSSION #27>WORKER RULES, >TASK >
PASS rd brief has its rules part
hunt order: LESSONS.md (fu>ETM knowledge >DMP BLOCK SOUR>TASK >
PASS hunt brief has its rules part
PASS task is part 4 of 5
PASS frame-first is last
council root: /workspace/council ; harness dir: /workspace/kbl-harness-work/harness

## 2. ask --dry-run (exact commands, nothing executed)
DRY RUN, nothing executed.
worker neon model gemini-4-neon timeout 2400s
brief /tmp/SCRATCH/sessions/hunt/2026-12-10-2028/briefs/hunt-task.md  38591 bytes sha256 01caf57289c1
command:
  cd /workspace/council && source dbus.env && export PATH=/workspace/og-neon/bin:$HOME/.local/bin:$PATH && cd /workspace/og-neon && timeout "$COUNCIL_TIMEOUT" agy -p "$(cat "$COUNCIL_BRIEF")" --model gemini-4-neon --output-format text --settings /workspace/og-neon/neon-settings.json --add-dir /workspace/og-neon
DRY RUN, nothing executed.
worker opus model claude-opus-5-5 timeout 300s
brief /tmp/SCRATCH/sessions/hunt/2026-12-10-2028/briefs/hunt-task.md  38591 bytes sha256 01caf57289c1
command:
  cd /tmp && timeout "$COUNCIL_TIMEOUT" bash -lc 'claude -p --model claude-opus-5-5 "$(cat "$COUNCIL_BRIEF")"'

## 3. ask with a fake worker: exit code, timeout, secret scrubbing
ask opus: exit 3, 0.0s, 73 chars, transcript /tmp/SCRATCH/sessions/hunt/2026-12-10-2028/transcripts/opus-202848.md
PASS ask returns 1 on worker failure
ask neon: exit 124, 1.0s, 0 chars, transcript /tmp/SCRATCH/sessions/hunt/2026-12-10-2028/transcripts/neon-202848.md
PASS timeout recorded
PASS no secret in any session file
PASS step passes exit code

## 4. step log written by the harness
# hunt session 2026-12-10-2028 (Front C; wall clock, box-local, CET)

Stamp format: `HH:MM:SS.mmm` 24h box-local time, one row per step: start, end, step, rc (exit code, `-` if none), note.
Rows are appended by `council step` and `council ask`; do not rewrite them.

| start | end | step | rc | note |
|---|---|---|---|---|
| 20:28:48.548 | 20:28:48.550 | ask opus (brief 01caf57289c1) | 3 | opus-202848.md |
| 20:28:48.592 | 20:28:49.595 | ask neon (brief 01caf57289c1) | 124 | timeout |
| 20:28:49.637 | 20:28:49.638 | og submit (fake, stands in for a hand-in) | 0 | stamped |

## 5. lock registry on COPIES of the real lock files (real ones are not touched)
pnp   running  age 48m, since 19:40:45 CET | routine run 2026-12-10T19:40:45+01:00 front A | tasks: -
rd    running  age 25m, since 20:03:04 CET | routine run 2026-12-10T20:03:04+01:00 front B | tasks: -
hunt  running  age 25m, since 20:03:04 CET | routine run 2026-12-10T20:03:04+01:00 front C (task ids below) | tasks: -
PASS take refused while a young lock exists
freed rd
took rd
freed hunt
took hunt
claimed 96571b6ccbf7 for hunt
PASS claim a task
PASS same task claimed by another front: COLLISION
stale lock (age 240m >= 180m) replaced
took pnp
PASS stale lock (>3h) is taken over

## 6. pace from the real logs, onto a COPY of STATE.md (the real STATE.md is not touched)
rd/2026-12-10-1814: no parseable step rows, skipped
add    rd/2026-12-10-1841 (from log.md)
add    pnp/2026-12-10-1900 (from README.md)
add    rd/2026-12-10-1900 (from log.md)
add    pnp/2026-12-10-1919 (from README.md)
keep   pnp/2026-12-10-1941: hand-written row exists (use --adopt to replace)
keep   rd/2026-12-10-1941: hand-written row exists (use --adopt to replace)
add    hunt/2026-12-10-2003 (from steps.md)
keep   rd/2026-12-10-2003: hand-written row exists (use --adopt to replace)
--- STATE.md
+++ STATE.md (pace)
@@ -46,0 +47,5 @@
+| rd/2026-12-10-1841 | 18:41:21–18:58:00 CET (16m39s) | 64 steps (take attempts 13, refused 3; worker calls 10) | submit steps 10, drops 0 <!--h--> |
+| pnp/2026-12-10-1900 | 19:00:20–19:25:00 CET (24m40s) | 24 steps (take attempts 6, refused 6; worker calls 3) | submit steps 0, drops 0 <!--h--> |
+| rd/2026-12-10-1900 | 19:00:36–19:21:24 CET (20m48s) | 173 steps (take attempts 60, refused 39; worker calls 21) | submit steps 21, drops 0 <!--h--> |
+| pnp/2026-12-10-1919 | 19:19:59–19:20:23 CET (0m24s) | 3 steps (take attempts 1, refused 1; worker calls 0) | submit steps 0, drops 0 <!--h--> |
+| hunt/2026-12-10-2003 | 20:03:38–20:26:34 CET (22m56s) | 73 steps (take attempts 11, refused 11; worker calls 4) | submit steps 0, drops 0 <!--h--> |
(dry: use --write to apply; only the Pace table lines change)

## 7. pace --write twice on the copy is idempotent
Pace table already current.

## 8. one tiny real call to each worker
ask opus: exit 0, 1.6s, 3 chars, transcript /tmp/SCRATCH/sessions/hunt/2026-12-10-2028/transcripts/opus-202850.md
OK

ask neon: exit 0, 4.5s, 3 chars, transcript /tmp/SCRATCH/sessions/hunt/2026-12-10-2028/transcripts/neon-202851.md
OK


failures: 0
```
