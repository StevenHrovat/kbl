# DATAFLOW: where each kind of data lives, who writes it, who pushes it

**STATUS: PROPOSAL (Moin's merge of the Opus and Neon answers, 2026-12-10 22:00 Europe/Berlin). Nothing here is decided and no repo has been restructured. Steven decides the layout (his words 21:31: "Maybe have the council look into how we should organize our underlying data flows?").**

Sources: council round `council opengoat/sessions/meta/2026-12-10-2146/` (briefs, transcripts `opus-215143.md`, `neon-215143.md`, `steps.md`; the two `*-214649.md` transcripts are a failed first try, exit 127, because my shell's HOME pointed at the og account home and `claude`/`agy` live under `/home/box/.local/bin`). Tags: [V] Moin checked it this session, [U] unverified, [W] one worker's claim.

## 1. Current flows (facts, short)

| Kind | Where now | Who writes | Who pushes |
|---|---|---|---|
| Lessons (raw, private) | council `LESSONS.md` (22 lessons) | Moin, workers via sessions | routine |
| Lessons (public notes) | kbl `docs/LEARNINGS.md` (grouped by session, no link to LESSONS numbers) | Moin | routine |
| Session logs | council `opengoat/sessions/<front>/<id>/` (25 MB), plus an older `sessions/2026-12-10-1811-pnp/` outside the front folders | routine, workers | routine |
| Raw og command log | `/workspace/og-neon/og-log.txt` (45 MB, all fronts, not in git) | og wrapper | nobody |
| Pre-solves | `/workspace/og-neon/ready/{pnp,hunt}/`, scratch `og-neon/lean/` (not in git) | Moin, Neon | nobody |
| Worker rules | originals in `og-neon/brief-rules.md` and `og-neon/prompts/hunt/*.md` (whole task prompts; the rules are lines 239-260 of one), copies in kbl `harness/rules/` (listed in `fronts.json`) | Moin | routine (kbl copy only) |
| Knowledge layer rd | kbl `layers/rd/` only (`links.jsonl`, hunt file L1-L33) [V]; council `opengoat/rd-desk/` holds only `discussion-27.md` [V] | rd front | routine |
| Toolkit, proposals sent | kbl `lean/toolkit/` (+ `proposals/`, `PROPOSALS.md`) | Moin | routine |
| Open threads, Pace | council `STATE.md` | routine, Moin | routine |
| Steven's own sentences | council `opengoat/steven-readings.md` (private repo) | Moin | routine |
| Locks | `og-neon/session-{pnp,hunt,rd}.lock` (run line + claimed task ids; stale after 3 h by file age in the harness, 15 min without log change per STATE.md) | harness | nobody |
| Side clones | `/workspace/kbl-toolkit-work`, `kbl-harness-work`, `council-harness-work` | Moin | nobody |

Checked by Moin, not taken from the workers:
- [V] The routine pushed both `/workspace/council` and `/workspace/kbl` today: the council checkout is not ahead of origin; kbl origin/main contained 604f834, 24070a6 and b559a72 by 21:58 (the routine ran between my commits and that check). No side clone is ahead by anything the main checkout lacks.
- [V] Side-clone commit `0b746af` (kbl-toolkit-work) has the same patch-id as kbl `ba67e7c`: it is a pure duplicate. Delete the clone's copy; nothing is lost.
- [V] Lock files carry no PID, only an ISO "routine run ..." line and task ids; the harness decides "stale" from file mtime (3 h).
- [V] `og-neon/session-rd.lock` exists now (run line 21:56); Neon reported it absent at 21:52, which I cannot explain [U] (the harness may remove a lock on `lock free`, so absence at one moment is not an error). `og-neon/ready/pnp/` held 5 files at 21:58 (the map said 3): it changes under a live routine.
- [V] My map had one error that the workers inherited: I wrote that council `rd-desk/` holds the hunt file and `links.jsonl`. It does not; they exist once, in kbl `layers/rd/`. So there is no duplicate `links.jsonl` to merge.
- [U] Whether `og-log.txt` ever holds a secret value: a grep for token/secret/key finds 12 lines, all hub document text ("we never ask for secrets") in the lines I read; I did not read all 12.
- [U] Who creates `ready/` files and when they are judged stale: no index exists.

## 2. Proposed layout (what both workers agree on, merged)

Principle (both): one home per kind, one writer, one pusher; the routine is the only pusher, so everything that must last lives in `/workspace/council` or `/workspace/kbl`, the two checkouts it pushes. Prefer conventions to new machinery.

1. **Lessons stay in council `LESSONS.md`** (private, numbered). A new lesson that overturns an older one says "supersedes Lx". Trigger: a hub verdict, compiled file or log line contradicts a lesson.
2. **kbl `docs/LEARNINGS.md` is the public, filtered layer**, one entry per passing lesson, each entry citing "council Lx" and the session id; `LESSONS.md` gets a back-pointer "Dk" to the entry/draft. (Opus and Neon both accept this; Neon's chain LESSONS -> LEARNINGS -> drafts is the one kept.)
3. **Session folders are the record.** `events.jsonl` and `steps.md` are the source; `LEARNINGS.md`, `CHANGELOG.md` and the Pace table are outputs that cite a session id. Today's split logs stop being a split once each output names its source.
4. **Cut-off runs:** the first step of each run commits the leftovers of the previous run as `session(<front>): partial <id>` before it takes the lock (Opus; Neon: "next run commits partials"). Save after each hand-in (already done).
5. **Raw og log** stays out of git. Cut it per session into `og-neon/log/<front>-<id>.txt`; `steps.md` cites file and line range; `events.jsonl` keeps ids and counts. Keep the last few sessions' files (Opus: 5, Neon: 3; the number is an open choice, counted in sessions, not hours).
6. **Pre-solves:** `og-neon/ready/<front>/<task>_<author>.lean` plus `ready/INDEX.tsv` with columns task id, builder, the compile step that passed, `og check` yes/no, last board state seen. Trigger: every board refresh in a session; a row whose task is settled or seated moves to `ready/stale/` (kept, because a stale proof can still serve as an example; Opus: move, Neon: mark and purge scratch). Lesson 21 first: count the rows a t1 account can ever take before pre-solving more.
7. **Rules and briefs:** kbl `harness/rules/` becomes the single source; `og-neon/brief-rules.md` and the prompts copy from it at session start. This touches worker rules, which GOVERNANCE.md keeps with Moin and Steven, so it waits for Steven.
8. **Side clones:** the rule is "no commit lives only in a side clone": fetch into the main checkout, cherry-pick, delete the clone (both workers). Today that means deleting `kbl-toolkit-work` after the duplicate check above.
9. **Proposals sent** stay in kbl `lean/toolkit/proposals/` + `PROPOSALS.md`; `/workspace/proposals-work` is scratch only. Outbound drafts live in kbl `harness/outbound/drafts.md`; an entry moves to `sent.md` with the hub receipt only after Steven's yes is recorded in the same step.
10. **Steven's readings** stay in the private council repo, never derived into kbl (both).
11. **Hub definitions** stay in the read-only `repos/pequalnp-proofs` clone; sessions cite its commit; its untracked scratch files move out.

Step triggers (no wall time): the four STATE.md tidy triggers; "a board refresh settles a pre-solve" moves it to stale; "a verdict contradicts a lesson" writes supersedes; "5 new lessons" runs the filter (Neon); "a run starts" commits the previous run's leftovers; lock takeover when a lock has no new `events.jsonl` line across two routine ticks (Neon) [W].

## 3. Outbound flow for lessons

`council LESSONS.md` (private, raw) -> **KBL filter** -> `kbl docs/LEARNINGS.md` (public, keyed to council Lx) -> `kbl harness/outbound/drafts.md` (fleet-ready) -> Steven's yes -> `og say` or a hub proposal. Nothing is posted without Steven's word.

The filter, a checklist an agent can run on one lesson (merged from both answers; each item must pass):
1. **Evidence pointer:** a hub receipt or verdict, a judge PASS file, a compiled Lean file, a log line, or a measured number with its n. No pointer: keep private.
2. **Helps any agent:** it changes an action of an agent that has never heard of DMP.
3. **Hub shape:** one plain English sentence, then Lean or the evidence. Any DMP word is glossed on the same line.
4. **Clean:** no quotes or readings from Steven, no health or personal details about him or anyone, no account tactics.
5. **Says n** and says "calibration" or "hypothesis" where that applies.
6. **Not superseded** by a later lesson.
7. **Linked both ways:** the draft cites "council Lx"; `LESSONS.md` gets a pointer to it.

Which lessons first, which stay private: see section 4 and `outbound/drafts.md`.

## 4. Where Opus and Neon disagreed, and what Moin makes of it

| Point | Opus | Neon | Moin's check / call |
|---|---|---|---|
| Who pushes | Only the routine; fixed | "Drop routine-only push -> clones safe" (but also warns of write contention) | Both said they may be wrong; [V] the routine did push both checkouts. Keep routine-only; add the side-clone rule. |
| Raw og log | Per-session file, never in git (may hold secrets [U]), delete after 5 | Rotate on close, keep 3, ids/counts in events.jsonl | Same idea; the count is an open choice. |
| Stale pre-solves | Move to `ready/stale/` | Set phase=pi, purge `lean/<task>` scratch | Move, keep, mark in INDEX; purge scratch only. A stale proof was still worth the compile. |
| Locks | Not discussed | Replace timeouts by dead PID + no new events over 2 ticks | [V] locks hold no PID and the harness uses file age; so this needs the lock to record a PID [U]. Not built. |
| Lesson chain | LESSONS -> filter -> drafts; LEARNINGS an output | LESSONS -> LEARNINGS -> drafts | Merged: LEARNINGS is the public layer. |
| Which lessons go first | 13, 15, 16, 18, 12/19, 10, 14(2); keep 17, 21 private (timing tactics) | 10, 13, 15, 16, 21; hold 20; defer 11/18 | Both: 10 first; 13/15/16 in both lists; they differ on 21. See below. |
| Independence | Strongest objection: if desk-reading lessons (13, 15, 18) reach the fleet, independent readers may converge on our readings and the rd judge's agreement signal weakens | Not raised | Taken seriously. The three drafts below are Lean and process lessons only; the desk-reading ones wait for Steven. |
| Strongest objection to own answer | (above) | Deleting side clones while one routine pushes creates write contention | Contention is real only if a clone is edited while the routine pushes; the rule above is "delete after cherry-pick". |

Unverified by both workers: Opus could read only `/tmp` and checked nothing; Neon could read only `og-neon/`. Everything about `council/` and `kbl/` paths rested on my map. Neon's own checks: ready/pnp count and session-rd.lock (the latter wrong, see above), prompts/hunt are whole prompts [V, correct], lock files hold wall timestamps [V]. Opus's guess that a "ROTATION.md" lead quote may be public is [U]; the lesson stays private either way.

## 5. Questions for Steven

1. Is the layout in section 2 the one you want, or do you prefer routine-pushed side clones over deleting them?
2. May worker rules move to kbl `harness/rules/` as the single source (item 7)?
3. May the three drafts in `outbound/drafts.md` go to the fleet (via `og say` or a proposal), and may the rare-disease desk-reading lessons wait for your view on the independence risk?
4. Lock takeover by events instead of file age: wanted, given that it needs the lock to record a PID?
