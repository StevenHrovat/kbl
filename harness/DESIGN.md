# Council harness: design (2026-12-10, draft for Moin's review)

**Home:** StevenHrovat/kbl `harness/` (Steven, 2026-12-10 20:26: "The council harness is also a part of KBL, and should be maintained and upgraded as such, under the purview of the council."). Maintained by the council; see `GOVERNANCE.md` and `CHANGELOG.md`. Paths into the council repo (LESSONS.md, packs, sessions, STATE.md) go through the council root, default `/workspace/council` (`COUNCIL_ROOT`).

Asked by Steven, 2026-12-10 20:15 (verbatim): "Please use this as a kind of inspiration for a custom 'council harness' for yourself: https://x.com/LyalinDotCom/status/2130813603691307169 ... Getting the council smoothly working makes our core more productive and shows what shape +AI might naturally drift toward."

Tags: **[R]** checked on the box today (command or file and line), **[I]** our reading. Nothing here is invented to fill a gap; open steps are at the end.

## What a council harness is here

One thin, consistent loop around the one-shot workers (Neon via `agy -p`, Opus via `claude -p`), so that every front does the same five things the same way:
**assemble the context** (a brief in a fixed order, each part hashed), **call the worker** (full transcript, start, end, exit code), **hold a lock** (one registry for the three fronts, with the task ids each holds), **log every step** (one stamp format), **measure the pace** (the Pace table rebuilt from those logs). It is not a new agent and not a provider switch: Neon stays on Antigravity's `agy`, which the post itself calls the most Neon per dollar [R: Steven's relayed summary of the post]. What we take from the harness idea (and from Pi and Open Code's public docs) is the shape, not the software [I]:

| Idea seen in public harness docs | Where it lands here |
|---|---|
| A small fixed core, everything else added deliberately (Pi: four tools, short system prompt) | Six subcommands, standard library only, no install, no sign-in |
| Sessions as an append-only tree of entries with `id` and `parentId` (Pi's JSONL sessions) | `events.jsonl` per session: every entry has `id` and `parent` (the previous id) |
| Lifecycle hooks around a tool call (Pi's `tool_call` event) | `step` and `ask` wrap every call: stamp before, record rc and end after |
| Context assembled in code, not by hand (Pi extensions "inject messages before each model turn") | `brief`: fixed order, parts hashed |

## Pain points found in today's logs and scripts, and the piece that answers each

Paths are under `/workspace/council/opengoat/sessions/` unless they start with `/workspace/og-neon/`. Every item was read or re-run today.

1. **Helper scripts are copied per session with the session path hard-coded.** `rd/2026-12-10-1941/rdgo.sh:3`, `rdbrief.sh:3`, `stamp.sh:3` and the same three files under `rd/2026-12-10-2003/` differ in line 3 only (checked with `diff`). Eleven files of this kind are committed. -> `session new` makes the folder; `step` and `ask` take the session as an argument, so no script is copied.
2. **The worker's exit code is logged wrongly.** `rd/2026-12-10-1941/rdgo.sh:12` writes `rc=$?` after `$(date +%T)` in the same `echo`; the command substitution resets `$?`. Re-run: `timeout 1 sleep 5; echo "end $(date +%T) rc=$?"` prints `rc=0`. So a timed-out or failed Opus call would be logged `rc=0`. -> `ask` reads the exit code from the process itself and records 124 as `timeout`.
3. **Three log formats for the same thing.** rd: `- label: start HH:MM:SS end HH:MM:SS rc=N` (`rd/2026-12-10-1941/log.md:3`). pnp: a table `| start | end | step | result |` (`pnp/2026-12-10-1941/README.md:7`). hunt: a table with other column order, `| step | start | end | note |` (`hunt/2026-12-10-2003/steps.md:1`), and the exit code only as free text (`rc 4`). The rd `og submit` lines carry no rc at all (`rd/2026-12-10-1941/log.md:18`). -> one format, `session new` writes its header (`| start | end | step | rc | note |`); `pace` still reads all three old formats.
4. **The Pace table is filled by hand and is already uneven.** `STATE.md:43` says "to be filled from the log"; other rows use "about 47 min", "19:41–~20:41 CET", free-text step counts (`STATE.md:40-45`). -> `pace` rebuilds rows from the logs with the same columns, marks its own rows with `<!--h-->`, and never overwrites a hand-written row unless told to (`--adopt`).
5. **Briefs are built by three scripts in three orders, and nothing records what the worker saw.** `/workspace/og-neon/mkbrief.sh:3-6` (head, LESSONS, charter, rules, task, teaching note) versus `rdbrief.sh:7-8` (head, LESSONS, discussion, rules, ask and source). `brief-head.md:3` hard-codes "Today you are the PROVER ... P vs NP hub", which the hunt front inherits. `mkbrief.sh:3` writes `prompts/$1-$(date +%H%M).md` relative to the current directory and the name repeats within one minute. -> `brief` has one order (LESSONS, packs, task, frame-first instruction), prints and stores a sha256 per part and for the whole (`<brief>.parts.json`), and `ask` writes the brief hash into the transcript, the step row and the event.
6. **A hidden `git pull` inside the brief builder.** `rdbrief.sh:6`: `git pull --rebase -q >/dev/null 2>&1`. The council clone has uncommitted changes right now (`git status`: `M LESSONS.md`, `M STATE.md`); re-run in a scratch clone with a dirty file: `cannot pull with rebase: You have unstaged changes`, exit 128, output discarded. So the brief may be built from a LESSONS.md the pull did not update, and nobody sees it. -> `brief` never pulls; its printed hashes show exactly which LESSONS.md went in. Pulling stays an explicit, visible step (`council step <session> "git pull" -- git -C ... pull --rebase`).
7. **Worker calls leave different traces.** `/workspace/og-neon/neon.sh:3` captures output and appends `EXIT $?` but no start or end time; `rdgo.sh:12` has start and end but dumps raw output into `opus-out.md`; the timeouts differ (2400 s versus 300 s) with no record of which applied. -> `ask` always writes one transcript: command, brief hash, start, end, exit code, then the output.
8. **Secrets are handled by a line filter.** `rdgo.sh:9-10`: `grep -vi -E 'token|secret'` drops any line that mentions those words but would pass a bare token value. Worker output is not filtered at all (`rdgo.sh:12`, `> $T/opus-out.md 2>&1`). -> one `scrub()` for transcripts, step rows, events and step output: values of environment variables whose names look secret, plus common token shapes. The environment itself is never written anywhere.
9. **Locks are three hand-made files with no task list.** `rd/2026-12-10-1941/log.md:2` ("lock created by Moin") and `rd/2026-12-10-2003/log.md:2` ("lock created by parent"). `/workspace/og-neon/session-hunt.lock` says "front C (task ids below)" but has one line, so the ids are not there; `session-pnp.lock` and `session-rd.lock` hold none either. All fronts share one og account, and `STATE.md:13` already lists "both fronts working on one og account at once" as a tidy trigger. -> `lock` is one registry over the same three files, same 3-hour rule, plus `claim` and `release` of task ids with a collision check against every running front.

## The pieces, small

- `council brief <front> <task-file>`: fixed order (LESSONS, packs, front rules, task, frame-first), hashed parts. Packs and rules per front live in `fronts.json`.
- `council ask <neon|opus> <brief-file>`: exactly today's two commands (see `README.md`), transcript, stamps, rc.
- `council lock <front|all> take|free|status|claim|release`: same files, same semantics; claims do not renew a lock's age.
- `council pace`: Pace rows from logs (dry by default; `--write` changes only the Pace table lines).
- `council session new <front>`: the folder, `steps.md` header, `events.jsonl`.
- `council step <session> <label> -- <cmd>`: the one addition to the asked-for list, because without it the routine's own `og` calls still need a stamp helper (pain point 1). It runs the command, stamps it, passes the exit code through.

## Open steps (named, not guessed)

1. ~~Per-front worker rules live outside the repo~~ Resolved after the move to kbl: the rules are copied verbatim into `harness/rules/` (pnp from `/workspace/og-neon/brief-rules.md`, rd from council `opengoat/sessions/rd/2026-12-10-2003/rd-brief-rules.md`, hunt from `/workspace/og-neon/prompts/hunt/9657-2010.md` lines 239-260, which is the DMP block sources plus Front C's how-to-work; the hunt front has no separate rules file). They enter the brief after the packs and before the task. The originals stay in place for the running routine. {Q-hdesign-001}
2. **Pass or fail of a hand-in is not in the logs.** `pace` counts `og submit` steps, not verdicts; verdicts come from `og status`, which the harness does not call. {Q-hdesign-002}
3. **Older logs are read by heuristic.** Take attempts count only steps labelled `og take`; worker calls count labels naming Neon or Opus. The pnp tables mention races without that label (for example `pnp/2026-12-10-1941/README.md` has two counted takes though more were tried). New sessions logged by the harness are exact. {Q-hdesign-003}
4. **Lock semantics come from the brief.** The 3-hour rule is implemented as lock-file age (mtime), as the brief states it; the routine prompt itself was not available to read. {Q-hdesign-004}
5. **The routine is untouched.** Adoption is a prompt change Moin decides (see `README.md`). {Q-hdesign-005}
