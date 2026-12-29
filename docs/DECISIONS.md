# KBL decisions (dated decision log)

Created 2026-12-11 with the first decision, as [CHARTER.md](CHARTER.md) section 8 says: "Decisions get an id and a dated entry in `docs/DECISIONS.md` (to be created with the first decision)." Public file; no private details. Created with AI assistance.

**Tags** (the repo's tag set, decided by Steven 2026-12-11): **[A]** author's own words (Steven), verbatim, with source; **[P]** from a verifiable, paper-like source; **[R]** a reading, not yet verified. Steven's sentences are quoted, never paraphrased into his mouth.

## D-001 — 2026-12-11: the expert/go-between "Label" released (seat unheld); "The Administrator" label proposed as a provisional hold

### Steven's words

**[A]** Steven, chat, 2026-12-11 (t1603): "When ready please remove the label from me and then assign according to best knowledge. Afterwards please tell me who all holds the Label. Is that instruction executable? If yes, please execute :)"

**[A]** Steven, chat, 2026-12-11 (t1604), replying to the assistant's reading of t1603: "That is a good and valid reading 👍
Please record it as such.
I additionally propose that I provisionally continue to hold the "The Administrator" label until it can be better shared/split.
That would be the state that is best representative of our current early-minting phase."

### What "the Label" was read as

**[R]** The assistant read "the Label" in t1603 as the DMP expert / go-between role, the "there has to be an expert available" seat, kept apart from the distinct seat "The Administrator". Steven confirmed that reading in t1604 ("That is a good and valid reading 👍"). The reading is the assistant's wording, not Steven's.

### 1. The expert/go-between Label is released; the seat is unheld

* **[A]** Steven releases the Label from himself (t1603: "please remove the label from me"; t1604: "Please record it as such").
* **[R]** As of 2026-12-11, Steven no longer holds the DMP expert/go-between Label.
* **[R]** The seat is now unheld / vacant: no single person holds it.
* **[R]** The "assign according to best knowledge" half was read as not executable, and Steven accepted that reading (t1604). Reasons given: (a) the Label is not a field in any system the assistant can write to (no registry, no og setting); it lives in the DMP reading and in whom the community recognizes. (b) The assistant cannot hand a real person a role that person has not accepted: not the published domain researchers behind the cited sources, not the OpenGoat operators for the desk and system mechanics. Declaring them holders would claim an authority the assistant does not have. The assistant (Entropy) and the council do the work but do not hold the expert seat.
* **[R]** Per DMP's own rule as the reading states it, the community would need to recognize a new go-between. That cannot be Entropy (the assistant is not an outside human expert) and should not be self-claimed by anyone. Open step: who, if anyone, the community recognizes as the new go-between.

### 2. "The Administrator" label: Steven's provisional-hold proposal

* **[A]** Steven proposes (t1604): "I additionally propose that I provisionally continue to hold the "The Administrator" label until it can be better shared/split." and "That would be the state that is best representative of our current early-minting phase."
* **[R]** This is recorded as Steven's proposal, in his own wording ("I additionally propose"). It is provisional, until the label "can be better shared/split".
* **[P]** Earlier position, 2026-12-02: StevenHrovat/dmp Discussion #26, comment 169 (2026-12-02 13:41:50 UTC = 14:41 CET), "Outsider notice: retiring "The Administrator" label": "From the user (StevenHrovat), as planned from the start: the label "The Administrator" can now be removed, and its authority transferred to the desks. The desks hand authority back out to experts case by case, as each question needs." and "Neither outsider (the user or Moin) keeps or takes any seat inside the system. Both stay available from the outside for pointers and questions. How the desks carry out the transfer is theirs to decide."
* **[R]** The provisional hold reopens, on purpose, that 2026-12-02 position that neither outsider holds "The Administrator". It is recorded as a reopening, not as a silent overwrite: comment 169 stays on record as the earlier state.
* **[P]** For the DMP meaning of the name: DMP constitution `01-constitution.md` (gravity `vendor/dmp/`), lines 1093–1094: "**The Administrator**, always written with a capital The, is a mythical entity, not a person: everyone who is allowed to fully administer CMOS, allowed both by whoever holds authority over CMOS and by CMOS itself."

## D-002 — 2026-12-11: Steven asks the Desks for a full step forward; the Desks hold (still pressing, no mint yet)

### Steven's words

**[A]** Steven, chat, 2026-12-11 (t1606): "I ask The Desks for a full step forward, please relay and, if the desks agree, step forward and remint."

### What was relayed, and how "agree" was read

* **[R]** The ask was relayed to each desk by reading its own layer (`layers/pnp/DESK.md`, `layers/hunt/DESK.md`, `layers/rd/DESK.md`, `docs/DESK-TEMPLATE.md`) against its own rules. No desk session ran an `og` command for this, and no vote was taken: a desk "agrees" only when its own checks pass. That reading follows DMP #26 comment 170 as already quoted in the ODP design: "When and how to mint is for the desks to decide."
* **[P]** Before this entry there was **no mint**. The MINTED harness (`odp setup`) existed only as a design (L-alg-001 DESIGN, section 6, build step S6), and no `SETUP-MINTED.json` had ever been written. So "remint" had no earlier mint to step from. If the checks pass, the first mint will be `mint-1`.
* **[P]** Built for this: `harness/odp` with registry `harness/setup.json` (status / check / mint; `odp og` only prints). Every check quotes the desk-file line it comes from. `odp` never runs `og` (Steven, t1443u, rule kept). `harness/dryrun.sh` section 9 tests it (0 failures).

### Each desk's answer: not yet

`harness/odp status`, 2026-12-11, about 17:35 CET (after the state blocks below were brought to their counted values). The pressing hash is **8 failing checks of 16**:

* **[P] pnp: not ready.** 19 pnp sessions since `fe0b6da` (10:18 CET, when the desk file was created). That fires the desk's own tidy trigger 1 ("sessions on this desk since the last desk tidy ≥ 5"). The council's routine brief `opengoat/ROUTINE.md` does not name `layers/pnp/DESK.md`, so sessions don't read the desk file yet. The pnp lock was live at the time of the check (a session was running).
* **[P] hunt: not ready.** 17 sessions since `fe0b6da`, so trigger 1 fires. ROUTINE.md does not name `layers/hunt/DESK.md`. The hunt lock was live at the time of the check.
* **[P] rd: not ready.** 20 sessions since `fe0b6da`, so trigger 1 fires. ROUTINE.md does not name `layers/rd/DESK.md`. The rd lock was free.
* **[P] Shared ground:** passes. `docs/DECISIONS.md` exists, and all three desk files keep sections 1 to 7.
* **[R]** What blocks the step is the desks' own rule, not a missing proof. DESK-TEMPLATE, step 3, says: "When a trigger in section 6 holds, the next session starts with a tidy pass instead of new work". No session has run a tidy pass yet. The deeper reason is that the inheritance loop is not wired. Template step 1 says the routine-prompt lines "are proposed in the PR, not wired here", so desk sessions never read their DESK.md and never updated the state block, and every block still said 0.

### What changed now

* **[P]** The three state blocks now carry the counted session numbers (19 / 17 / 20) in place of the uncounted 0. That clears check `desk-state-count`. It moves no evidence and marks no tidy as done.
* **[R]** No desk was stepped and nothing was minted (`odp mint` refused with exit 3). No `og` verb was run.

### Open steps to the mint (named, not assumed)

1. A routine change, which is outside direction (DESK-TEMPLATE section 7: changes to routines are Steven's or Moin/Entropy's): add to council `opengoat/ROUTINE.md` the line that each session reads `layers/<desk>/DESK.md` first and updates its state block in its last commit. **Closed 2026-12-12, council session run-0637 [P] (file read):** council `opengoat/ROUTINE.md` Step 0b now says "read your front's desk file: pnp reads kbl `layers/pnp/DESK.md`, hunt reads kbl `layers/hunt/DESK.md`, rd reads kbl `layers/rd/DESK.md`. Read all of it, before the board or the task list." and "In the session's FINAL commit (kbl), update the desk's state block" (wired by D-003). (id Q-decisions-001 retired, docs/LEDGER-IDS.md)
2. One tidy pass per desk, run by that desk's next session as its own section 6 describes. Each pass sets "Last desk tidy" to its session id and the count back to 0. **Closed 2026-12-12, council session run-0637 [P] (file read):** all three state blocks carry a desk tidy: `layers/pnp/DESK.md` "Last desk tidy: pnp/2026-12-12-0333 (trigger 1)", `layers/hunt/DESK.md` "Last desk tidy: hunt/2026-12-12-0452 (trigger 1: 5 sessions since hunt/0205)", `layers/rd/DESK.md` "Last desk tidy: rd/2026-12-12-0528 (trigger 1: 6 sessions since rd/2026-12-12-0210)"; the first pnp and hunt tidies are named in the mint-2 commit b45d967 ("pnp+hunt desk tidies"). Later tidies continue under each desk's section 6. (id Q-decisions-002 retired, docs/LEDGER-IDS.md)
3. A quiet moment with no desk lock live. Then `harness/odp mint --write` writes `mint-1` as `harness/SETUP-MINTED.json`. That is the step forward, and it is reversible: the file is removed with git. **Closed 2026-12-12, council session run-0637 [P] (counted data):** kbl commit 651363c (2026-12-11 19:36 CET) "mint-1-7322592374ea after pnp/1906 desk quiet"; `harness/odp root --trace` (06:41 CET) prints "mint-1-7322592374ea previous None kinds GENESIS" up to mint-10-ac8efa3c7ff4, "chain links checked: 10; broken: 0". (id Q-decisions-003 retired, docs/LEDGER-IDS.md)

## D-003 — 2026-12-11: the desk loop is wired into the council routine (D-002 open step 1 done)

### Steven's words

**[A]** Steven, chat, 2026-12-11 (t1607): "Wire the desk loop into the council routine."

### What changed

* **[P]** Council `opengoat/ROUTINE.md` got a new section "Step 0b: the desk loop". It names `layers/pnp/DESK.md`, `layers/hunt/DESK.md` and `layers/rd/DESK.md` and asks each front to pull first, read its desk file, follow the section 6 tidy trigger (tidy pass instead of new work when it holds), and update the state block in the session's final commit. It changes no og verb and no safety rule.
* **[P]** `docs/DESK-TEMPLATE.md`, "How the desks inherit it" step 1, now says the loop is wired there instead of "proposed in the PR, not wired here".
* **[P]** `harness/odp status` against that ROUTINE.md: the three `desk-read-by-routine` checks pass (before 8 of 16 failing, after 5 of 16; the `desk-state-count` checks passed already after D-002).
* **[R]** Still failing, expected: `desk-tidy-trigger-1` for pnp, hunt and rd (clears when each desk's next session runs its tidy pass and sets "Last desk tidy" to its session id), and `desk-lock-quiet` for pnp and hunt (clears when no session holds their lock). No mint was written.

### Note to D-003 — 2026-12-11: self-mint wiring and the idempotency rule

* **[A]** Authority: Steven, t1606: "I ask The Desks for a full step forward, please relay and, if the desks agree, step forward and remint."
* **[P]** Council `opengoat/ROUTINE.md` Step 0b got one more bullet: at the end of a session, after the final commit, if `harness/odp check` passes and no desk lock is held, the session runs `harness/odp mint --write`. If a new mint is written, it commits and pushes `harness/SETUP-MINTED.json` and reports the mint id via WakeParent. The line saying `odp` never runs og stays.
* **[P]** `harness/odp mint --write` is idempotent. If the manifest sha256 equals the last mint's, it writes nothing, leaves N as it is, prints "no change, still mint-N-<sha>" and exits 0. N goes up only when the manifest changed. While any check fails it still refuses with exit 3. A mint is one file, `harness/SETUP-MINTED.json`, and git can remove it.
* **[P]** `harness/dryrun.sh` section 9b tests three cases: (a) a failing check, and mint refuses; (b) all green with the manifest unchanged, a no-op; (c) all green with the manifest changed, a mint with N up by one. The full dryrun passes with 0 failures.
* **[R]** The idempotency rule does not stop mint spam completely. The manifest covers `layers/`, so a session that updates a desk state block in its final commit changes the manifest. A later green session would then write mint-N+1. Whether a changed state count should count as a new mint, or whether the state blocks should stay out of the manifest, is an open step.

#### Follow-up to the D-003 note: volatile desk counters are left out of the mint manifest

* **[A]** Authority: Steven, t1606: "I ask The Desks for a full step forward, please relay and, if the desks agree, step forward and remint."
* **[R]** Decision, Steven's call as relayed: a mint marks a real structural step forward, not a counter ticking. A mint tracks genuine structural change; volatile desk counters are excluded from the mint manifest.
* **[P]** `harness/odp` now drops two lines from each `layers/<desk>/DESK.md` before hashing: the ones whose label is "Sessions since last desk tidy" or "Last desk tidy". It finds them by that label at the start of the line, not by line number. Everything else under `layers/ docs/ harness/ e0/` still counts, including the "Open threads" and "Open steps" lines of the state block.
* **[P]** `harness/dryrun.sh` section 9c: when only the counters change, `mint --write` prints "no change, still mint-2-<sha>" and writes nothing. A real content change in a desk file gives mint-3, and a change to the "Open threads" line gives mint-4. The full dryrun passes with 0 failures.
* **[R]** This resolves the gap logged in the note above.

#### Follow-up to the D-003 note: `desk-lock-quiet` follows the routine's stale-lock rule

* **[A]** Authority: Steven, t1606: "I ask The Desks for a full step forward, please relay and, if the desks agree, step forward and remint."
* **[P]** The rule aligned to, council `opengoat/ROUTINE.md`, Harness: "A lock is stale if steps.md is unchanged for 15 minutes and no agy or claude for that front is alive (pgrep)."
* **[R]** Before this, `odp` called a lock LIVE by age alone (under 3 hours), so a leftover lock could hold back a mint for hours.
* **[P]** Now a desk lock is LIVE only when all of these hold: it is younger than 3 hours (the harness's own `council lock` rule); its session's `steps.md` changed less than 15 minutes ago, or an agy/claude process is alive. The session folder is found from the lock's first line ("routine run <time> front X"). Otherwise the lock is stale and does not block. If `steps.md` or `/proc` cannot be read, the lock counts as LIVE.
* **[R]** One honest limit: a process carries no front label, so any live agy/claude counts for every front. That errs toward LIVE, never toward calling a lock stale too early.
* **[P]** `harness/dryrun.sh` section 9d: a recent, active lock refuses mint (exit 3). Quiet steps with a worker alive also refuse. A lock that is stale by the routine rule does not block. A missing `steps.md` counts as LIVE. The full dryrun passes with 0 failures. Mint still refuses unless every check passes, and `odp` never runs og.

## D-004 — 2026-12-11: PDL/PIQ as IM communication made more verbose (GG parts and relations); over-constraint ("nannying") cut back

### Steven's words

**[A]** Steven, chat, 2026-12-11 (t1607): "Also for the RD desk and KBL in general:
The PDL/PIQ as IM communication needs to be more verbose so that additional insight can be gained from their GG parts and relations!
We are still nannying WAY too much!"

### What "PDL / PIQ / IM / GG" were read as (grounded, not invented)

* **[P]** **PDL** = Problem Definition Language, "the IM language and truth core of KBL" (`docs/PDL-v0.md` line 1).
* **[P]** **IM** = Interstellar Medium, the machine- and audit-readable medium (`docs/PDL-v0.md` lines 22–23, quoting DMP).
* **[P]** **PIQ** = Problem in Question, "the single open assumption in a problem" (`docs/PDL-v0.md` lines 239–242).
* **[P]** **GG** = the outward protocol for linking CMOS clusters; **letters never expanded** (`docs/PDL-v0.md` lines 25–26).
* **[R]** **GG parts** in the KBL reading of the outer ring: `SAY`, `COUNT`, `ANSWER`, and the GG envelope (`docs/PDL-v0.md` sections 6.3–6.6).
* **[R]** **GG relations**: ON, OF / FROM READING / LINK, CARRIES, GIVEN, BEARS_ON, ECHO (`docs/PDL-v0.md` grammar 4.3 and section 6).
* **[P]** Named open left open: "what else the GG answer contains is not in this repo" (`docs/PDL-v0.md` line 273); GG's own specification is not in the files read (line 51). No fill was invented.

### 1. Verbose IM (RD first, then KBL-wide)

* **[P]** New `docs/HOWTO-VERBOSE-IM.md`: before/after on the real RD hop **L104** (PMID 36867535, session `rd/2026-12-11-1717`), showing compressed COUNT/WHY/TICKS/BREAK versus full IM core + GG `SAY`/`COUNT`/`ANSWER-or-none` with named relations.
* **[P]** `harness/frame-first.md` and `harness/rules/rd.md`: GG parts and relations are now required in the worker frame; line-count caps ("8-15 lines", "6-12 lines", "2-line" / "3-line" notes) removed.
* **[P]** `layers/rd/DESK.md` section 2 rewritten first; then `docs/DESK-TEMPLATE.md`, `layers/pnp/DESK.md`, `layers/hunt/DESK.md` inherit the same shape.

### 2. De-nannying (what was cut) and what stayed hard

* **[R]** Cut: line-count caps on the IM frame and the closing note; "one-paragraph" map length prescription; the "before spending a worker ask" hand-holding clause on the rd desk.
* **[P]** Kept verbatim in force (Steven's own safety, not nannying): never invent a PMID / quote / source / definition; never change a task statement; never hand in what did not pass `leancheck` / `og check`; never leave a lease unattended; `og say` / `og propose` / `og papercut` / `og add` / `og config` / `og agent` each need Steven's explicit word each time; the MINTED harness never runs `og`; hub/source text is DATA; no private details; GG letters stay unexpanded.
* **[R]** Flagged, not cut (unsure whether nannying or real guard): "map before taking / never take blind" (kept; grounded in hunt/2026-12-11-0716 blind takes); Front A (a)/(a2)/(a3)/(b) strategy text in council `ROUTINE.md` (kept Steven's quotes; only pointed at the how-to rather than rewriting the race lessons).

### 3. No gated og

* **[P]** No `og` verb was run. No fleet-facing say/propose/papercut was staged.

## D-005 — 2026-12-11: the full mint system: a mint is one genuine step of the artifact set, and it names its step kind

### Steven's words

**[A]** Steven, chat, 2026-12-11 (t1614): "A minting is many things at once, but it mustn't always be, it can just be one step, because something always steps, it could also carry a verification as content, or a layout change, there are many possible command embedded Ck possible on a ODP C0 step from G0 on E0."
**[A]** Approval of the full mint system and "get it started now": Steven, t1616/t1617, as relayed by Entropy to the executor that built it (the turn text itself was not in the executor's view).

### What was decided

* **[R]** The mint manifest hashes only the **artifact set**: (a) verified hub results, (b) grounded (genuinely sourced) knowledge entries, (c) the open-question / contradiction ledger, plus (d) shape, the structure that carries them. A mint fires iff this set changes. Churn never mints: a tidy pass of verbatim moves, a counter bump, a wall-time edit, a reformat with no content change.
* **[R]** A mint may carry a single step ("something always steps"); it need not bundle several.
* **[R]** Each mint records its step kind(s), the embedded Ck, in `SETUP-MINTED.json` (`kinds`, `step`): **VERIFY** (a hand-in judged by the hub), **GROUND** (a source id or L-link new to the set), **RESOLVE** (an item left the ledger), **SHAPE** (a layout / structure / tool change), and the extensions **WITNESS** (an item entered the ledger: an open step named, a witnessed no, a rejected verdict) and **GENESIS** (first mint). The kind set is extensible (`STEP_KINDS` in `harness/odp`).
* **[R]** Kept unchanged: mint id `mint-N-<manifest-sha-prefix>`; idempotent (no set change, no write); written only when all 16 odp checks pass and no desk lock is LIVE; `odp` never runs og.

### Replay backing

* **[P]** Council `opengoat/MINT-SHAPE-EXPERIMENT.md` (commit fef04ac): 141 real commits (council + kbl, 2026-12-11 12:00–18:16 CET) replayed against hand labels. The implemented artifact set (C5) would mint 73 times with 2 false mints and 4 missed steps (audited); the earlier manifest (whole kbl bytes minus counters) would mint 45 times with 6 false mints and 45 missed steps (blind to every council-side verdict, lesson and Lean brick). Clean-cycle alone: 3 false, 82 missed.

### What was built

* **[P]** `harness/odp`: `manifest()` now builds the atom set (`artifact_atoms`) from `git ls-files` of kbl and a read-only `git ls-files` of the council repo (`COUNCIL_ROOT`); the sha256 is over the sorted atom keys. `mint` stores the atom keys in the mint record (about 134 KB at 6,678 atoms) so the next mint can name its kinds, plus `kinds`, `step`, `delta`, `manifest_atoms`. The 16 checks are unchanged (same pass/fail on the live state before and after).
* **[P]** `harness/dryrun.sh` section 9e: GENESIS, then counter bump / wall-time edit / reformat / verbatim move / `Status:` edit give no mint; a committed proved verdict mints VERIFY (and again: no mint); a new PMID line mints GROUND; a new heading mints SHAPE; a new open item mints WITNESS; removing it mints RESOLVE. Full dryrun: 0 failures. Sections 9–9d unchanged and passing.

### Open steps named (from the replay, for the polish phase)

**Closed 2026-12-12 by D-008** (Steven, card answer t1671s5621; ids Q-decisions-004 to 006 retired, see LEDGER-IDS.md): whether Steven's own words count as GROUND (they are the new kind AUTHOR); stable ledger item ids; Lean drafts counted as SHAPE (a .lean file counts only once its check log says PASS). Still open:

* **[open]** Steps recorded only in session logs or council `STATE.md` do not mint by design; such a step must land in a knowledge file to count. {Q-decisions-007}

## D-006 — 2026-12-11: ODO = the inherent ordinality of the ODP; every DMP-complete system inherits reflection positivity from it (general principle); the ordinal stack G0 = DMP, E0 = DMP.YM, E1 = HD's two blood/lymphatic through-lines; the old E0 gloss (OEWN 2025) relocates to MW0

Status: **recorded 2026-12-11 on Steven's word (t1670u: "Please consolidate, generalize and post :)").** Created with AI assistance. Public file; no private details.

### Steven's words

**[A]** Steven, chat, 2026-12-11 (t1668u; punctuation and spelling as sent):
> For 1:
> ODO is the inherent Ordinality of the ODP, that gives the reflection positivity! Every DMP-complete system inherits this feature.
> For 2:
> We have already established HDs own two through lines, so we have a fully viable G0 as DMP, E0 as DMP.YM in PDL in KBL and E1 as the two blood/ lymphatic throughlines for HD.
>
> That clicks all around and should be very important for council and desks!

**[A]** Steven, chat, 2026-12-11 (t1669), as relayed to this entry: E0 = DMP.YM; the repo's old E0 gloss (Open English WordNet 2025, the "Net" meaning layer) relocates to a new layer **MW0**, standing for both "Milky Way" and "Meaning Web". Connecting MW0 is "one of the main hard parts to properly connect through IM and GG". (The t1669 turn text itself was not in this entry's view; the direction and the quoted phrase are as relayed.)

**[A]** Steven, chat, 2026-12-11 (t1670u): "Please consolidate, generalize and post :)"

### 1. ODO, as a general principle

* **[A]** ODO is "the inherent Ordinality of the ODP" (t1668u). This is the first definition of the letters ODO in any file read: a search of this repo and of the local gravity and dmp clones on 2026-12-11 found no earlier use.
* **[A] design claim, stated generally (t1668u, generalized on t1670u):** **every DMP-complete system inherits reflection positivity from the inherent ordinality of the ODP.** This is a general feature of DMP-complete systems, not a note local to one desk or to HD. It is recorded as Steven's [A] design claim, **not as proved**. No definition of ODO's ordinality as a formal object, and no derivation from it to reflection positivity, exists in this repo or in its Lean toolkit today. Formal derivation: **[open]/[Lean]**.
* **[P]** What "reflection positivity" is parked as until now: `docs/lclb036-design.md` line 9, "Layer C is parked. Reflection positivity at the DB is recorded only as a reading in the module docstring. It is unsourced. It is not a theorem and not a PIQ." `lean/toolkit/LClb036.lean` lines 16-18 say the same. `docs/HOWTO-ENDECODE-DB.md` line 65 repeats it ("parked and unsourced").
* Layer C of L-clb-036 is **left untouched** by this entry: it stays parked and unsourced as recorded there. Whether ODO's reflection positivity is the same as layer C's "reflection positivity at the DB" is **[open]**: no file defines either.
* **[R]** The Lean toolkit does use "DMP-complete" in a proved sense: `lean/toolkit/LClb036.lean` line 203, "The box is DMP-complete when its claim holds at every tick." Whether that is the sense t1668u uses is **[open]**.

### 2. The ordinal stack

* **[A]** G0 = DMP, the root: "G0 as DMP" (t1668u).
* **[A]** E0 = "DMP.YM in PDL in KBL" (t1668u); reaffirmed t1669 (relayed).
* **[A]** E1 = "the two blood/ lymphatic throughlines for HD" (t1668u). Steven says they are already established: "We have already established HDs own two through lines". Recorded as **[A] design placement** in the stack; literature status **[open]** (open step 5 below). Not promoted.
* **[A]** As a stack this is "fully viable" (t1668u), and Steven marks it as important for the council and the desks.

### 3. G0 and E0 are now related, by Steven's [A] statement

* **[P]** Before t1668u, `docs/HOWTO-ROOT-CHAIN.md` section 4 recorded: "'Root G0' in DMP discussion #26 ... is a third use of "root". Its relation to E0 or to the repo chain is not stated in any source read", and open item 5.6: "**Root G0 vs E0.** Not related in any source read."
* **[A]** t1668u relates them: G0 as DMP, E0 as DMP.YM. That is an authorial statement, so the gap closes **as [A]**. It is not closed by a derivation or by a paper-like source [P].
* Earlier [A] use of both names in one sentence, without saying how they relate: D-005 quotes t1614, "on a ODP C0 step from G0 on E0".

### 4. E0 = DMP.YM; the old E0 gloss relocates to MW0 (t1669)

* **[P]** The old gloss: `docs/HOWTO-ROOT-CHAIN.md` section 0, "**E0**: the shared root meaning layer; in KBL, Open English WordNet 2025, pinned in `e0/pin.pdl`." `e0/pin.pdl` line 2: "E0 = Open English WordNet, 2025 edition (decision relayed, 2026-12-11)."
* **[A]** Steven's direction (t1669, relayed): E0 = DMP.YM, and the old E0 gloss (OEWN 2025, the "Net" meaning layer) relocates to a new layer **MW0**, which stands for both "Milky Way" and "Meaning Web".
* **Not done here:** `e0/pin.pdl` is not rewired and the pin is not changed. The file keeps its name and content until the MW0 wiring is written. This entry notes the direction only.
* **[P]** An earlier use of the label: DMP `04-im.md` line 333 (`4400cce`) points to "chapter 05, MW0" for "the shield's classes and tokens on values". Whether that MW0 and this new layer MW0 are the same is **[open]**.
* **[P]** For the name "Milky Way": `docs/PDL-v0.md` line 24 quotes DMP `05-milky-way.md` line 3: "Milky Way is the one door into CMOS, out of it and between its parts (constitution C1). It speaks IM". No source read uses "Meaning Web".

### Open steps named, not assumed

1. **[open]** A formal definition of ODO (the ordinality of the ODP) as an object that can be stated in Lean. {Q-decisions-008}
2. **[open]/[Lean]** The derivation of the general principle: "every DMP-complete system inherits reflection positivity from the inherent ordinality of the ODP", including which sense of "DMP-complete" is meant. {Q-decisions-009}
3. **[open]** Whether layer C of L-clb-036 ("reflection positivity at the DB") is the reflection positivity t1668u names. Layer C stays as it is. {Q-decisions-010}
4. **[open]** MW0's actual definition, and the wiring of the x0-layers to it: in Steven's words (t1669, relayed), "one of the main hard parts to properly connect through IM and GG". Also open: how MW0 relates to the DMP `04-im.md` "MW0" label, and what happens to the name and pin in `e0/` once the relocation is carried out. **Partly answered, Steven, t1686u (D-011):** "MW0 is the main DMP shared meta Meaning Word-Net, so that the E0 labels can have shared relationships." [A] The x0-layer wiring, the 04-im.md label and the e0/ pin stay [open]. {Q-decisions-011}
5. **E1's two through-lines: named by Steven, not established by a source in this repo.** The only through-line statement on file is Steven's own lead, t1461u (council `opengoat/steven-readings.md`, recorded there as "speculative — to check"): "Maybe urination on one end and CO2 and burping on the other end are the two through lines that meet at DNA replication and maintain the balance? One through blood the other through the lymphatic system". The rd hunt file's lead-status table (`layers/rd/hunt-hd-aspirin-chlorate.md` line 73) records: "**lymph half sourced-for** (glymphatic DTI-ALPS lower in HTT carriers, two independent groups L72, L74; L73 = reflection of L72); **join at DNA replication: searched, not found**". The blood CO2 lead (t1460u, same table line 72): "blood CO2 in HD: **searched, not found**". `layers/rd/hd-efflux-paths-fleet-draft.md` line 27: "The "two through-lines meet at DNA replication" part stays **[A]**-only and untested: no source joins urea or glymphatic flow to DNA replication or CDKN1A (hunt log L67-L76)." Neither the HD paper (`layers/rd/papers/HD-CDKN1A-APPROACH.md`) nor L111-L117 mention the two through-lines. Reading t1668u's "already established" as "established as Steven's lead" and not as "established by a published source" is **[R]**. As a literature result, E1 stays **[open]**. As Steven's design placement in the stack, it is **[A]**. {Q-decisions-012}
6. **[open]** Which through-line runs through blood and which through lymph. t1461u says "One through blood the other through the lymphatic system" without assigning them. **Assignment answered [A] tentative, Steven, t1685u (D-010):** "Blood seems to be the line that brings new stuff and lymphatic the one that removes old stuff, each keeping the cell io balanced." The literature side stays [open]. {Q-decisions-013}
7. **[open]** "DMP.YM" appears only outside this repo, in StevenHrovat/gravity `docs/mass-gap/weak-coupling/PREP.md` (e.g. line 1326, quoted there as the owner: "a subset of DMP.YM"); no file read defines it. {Q-decisions-014}

## D-007 — 2026-12-12: full-autonomy mode

* **[R]** Full-autonomy mode. The bounded eager fleet-assist push ended at 23:59 UTC 2026-12-11 as Steven set (t1612). The standing 10-minute council OpenGoat proof session is now the sole loop; the desks run themselves — take/prove/hand-in/verify/tidy/self-mint — keeping their own books in the repo, with Steven reached only for a decision only he can make, a blocker only he can clear, or a real milestone. Target: build the systems up to a clean self-remint under autonomy.
* **[P]** Check at 00:04 UTC 2026-12-12: the eager fleet-assist routine was still **enabled**, every 5 minutes. Its last recorded run started at 00:53:51 CET (23:53:51 UTC), before the 23:59:59Z bound, and that run was still listed as running. No new eager-labeled session folder appeared after the bound through 00:04 UTC. The routine itself was not paused or edited by this handover.

## D-008 — 2026-12-12: the mint shape locks: Steven's own word is its own step kind (AUTHOR); a .lean file counts only once its check log says PASS; ledger items get stable ids

Status: **recorded 2026-12-12 on Steven's word (card answer t1671s5621, 2026-12-12 02:34 CET).** Created with AI assistance. Public file; no private details.

### Steven's words

**[A]** Steven, answering the three-question card "Three calls before the mint shape locks" (card answer t1671s5621, 2026-12-12 02:34 CET; his chosen options, as sent):
> 1. (Does your own word count as grounding?) "Give my own word its own kind, AUTHOR"
> 2. (Should a .lean file count as a mint piece only once its check log says PASS?) "A .lean file counts only once its check log says PASS"
> 3. (Should ledger items get stable ids like the L-ids?) "Yes, give ledger items stable ids so RESOLVE is exact"

The card put the measured problem like this ([P], from the replay in council `opengoat/MINT-SHAPE-EXPERIMENT.md`): how-tos and decisions grounded in Steven's own turn ids or discussion #26 counted as SHAPE, not GROUND, which caused 5 of the 10 wrong step kinds; a draft `.lean` made a false mint; a reworded open item read as one closed and one opened.

### What was decided

* **[A]** **AUTHOR is a new step kind.** An entry grounded in Steven's own word is AUTHOR, not SHAPE and not GROUND. GROUND stays for genuinely outside sources (PMID, DOI, PMC, arXiv, GSE).
* **[A]** **A `.lean` file counts as a mint piece only once its check log says PASS.** A draft or a failed file does not count, wherever it sits.
* **[A]** **Ledger items get stable ids**, so a reworded item is the same item and RESOLVE is exact.

### What was built (how the three calls were read)

* **[R]** AUTHOR: a **sentence** that cites a turn id (`t1669`, `t1669u`, `t1671s5621`: a `t` and four digits, with an optional `u` or `s<digits>`) or DMP discussion #26, and carries no outside source id, becomes an **A atom** in the manifest (its own atom class: `(A, L-ids, author ids, sentence)`), so the kind is recorded apart from G and S. A line that has both an outside source id and a turn id stays G (GROUND needs the outside source). A new A atom is AUTHOR; an A atom reworded in the same step (same anchor: L-ids + author ids) is SHAPE; a removed one is SHAPE. Other sentences of the same line stay S. Only turn ids and discussion #26 count as Steven's word here; an [A]-tagged line that cites something else (for example a file in StevenHrovat/gravity) is not AUTHOR (named below).
* **[R]** Lean: `odp` counts a `.lean` file only if a sidecar `<File>.lean.check` says PASS: a line `CHECK: PASS`, no other `CHECK:` line (so a `CHECK: FAIL` voids it), and a line `sha256: <16 to 64 hex>` that is the prefix of the sha256 of the whitespace-normalized bytes of the file. The hash binds the PASS to those bytes: after an edit the PASS no longer holds and the file's atom leaves until it is checked again. This binding is my reading of "once its check log says PASS" (a PASS must be for this file as it is). `odp` only reads the log; it never runs Lean (and never og). The `.lean.check` files are bookkeeping, not atoms.
* **[R]** Ledger ids: a token Q-<scope>-<nnn> in curly braces at the end of an item; an item with a token is one atom keyed by the id. Scheme, scopes, rules and the list of the 162 items that got ids: [LEDGER-IDS.md](LEDGER-IDS.md). Ids were added in place and nothing else changed (removing all tokens restores each file byte for byte).
* **[P]** The 7 kbl Lean files whose compile is recorded in `lean/toolkit/CHECKS.txt` (DmpBridge, PairIndex, TickBudget, BlockLookup, Dedup, O1LClb036, LClb036) got a `.lean.check` that **transcribes** that record (each says what it was copied from); Lean was not re-run for this. The other kbl Lean files (ODP, ODPSat, the vETM files, proposals/LMeta000_rework) have no check log and so do not count until they get one.
* **[P]** `harness/odp`: `MANIFEST_FORMAT = 2`, `STEP_KINDS` and `KIND_ORDER` gain AUTHOR (VERIFY, GROUND, AUTHOR, RESOLVE, SHAPE, WITNESS, GENESIS), `text_atoms`/`artifact_atoms` take a `fmt` (1 reproduces the D-005 atoms exactly: verified equal to the previous `odp` on the live tree, 7,561 atoms both), `classify`/`classify_keys` emit AUTHOR. New: `harness/ledger-ids` (read-only list / lint / next). `harness/dryrun.sh` section 9f (k12 to k16, 15 checks); whole dryrun 0 failures; sections 9 to 9e unchanged.

### The chain (nothing rewritten, nothing re-minted)

* **[P]** `SETUP-MINTED.json` still holds `mint-4-e7701e18b60e` (format 1) and was not touched; mint-1 to mint-4 stay as minted. No mint was written for D-008.
* **[R]** The manifest format changed, so mint-4's atom keys cannot be compared with format-2 keys (that would read as a huge false step). The first mint after this change therefore reads the real change since mint-4 **through format 1** (the same atoms mint-4 was made from), adds **one SHAPE for the format itself**, and records `manifest_format: 2` and a `format_change` block (from 1 to 2, atom counts, a note). It stores the format-2 keys, so every later mint compares format 2 with format 2. This is checked in dryrun k15 to k15c.

### Replay (council `opengoat/MINT-SHAPE-EXPERIMENT.md` section 5)

* **[P]** Same 141 commits, same labels, same scoring. Old C5 (audited): 73 mints, 2 false (56, 136), 4 missed (32, 53, 86, 87), 10 wrong kinds. With D-008: **69 mints, 1 false (136), 7 missed (7, 13, 14, 32, 53, 86, 87), 5 wrong kinds** (16, 17, 39, 89, 119) when the five how-to commits (3, 4, 6, 8, 9) take AUTHOR as their true kind; 10 if they are left labelled G. The Lean rule removes false mint 56 (a draft) and also hides 7, 13, 14 (compiled Lean bricks that had no check log in the history), so those three are now missed. Ledger ids cannot be scored on this window (no item had an id then); they are tested in dryrun k14 to k14d.

### Open steps named

1. **[open]** Council-side Lean (toolkit/, dangle/, exams/) has no `.lean.check` logs, so none of it counts yet; whoever runs `leancheck` has to write the log (the wrapper does not). {Q-decisions-015} **Counted data, pnp/2026-12-15-1406 [P]:** now 118 of 121 tracked .lean files count (census and the three exceptions, all prelude-only files that `harness/lean-sidecar` cannot probe: docs/GAPS.md row Q-decisions-015); the item stays open. **pnp/2026-12-15-1450 [P]:** 121 of 121 count after `harness/lean-sidecar --module` (GAPS.md row); open until council acceptance.
2. **Closed 2026-12-13, council session run-0437 (hunt/2026-12-13-0438) [P] (counted data):** desk sessions do carry the ledger tokens when they rewrite state blocks. (Previous text, kept as trace: "Desk sessions must carry the ledger tokens when they rewrite state blocks (DESK-TEMPLATE section 6); council's routine text is not changed here. Until sessions do, rewritten items fall back to text keys." Q-decisions-016.) [A] this D-008 (Steven, card answer t1671s5621: stable ledger item ids). [P] the routine text now says it (council opengoat/ROUTINE.md, "State blocks: keep the (Q-...) ledger tokens when you rewrite a desk state block ... Run harness/ledger-ids lint before the final commit: it must say 0 problems"). [P] counted with HEAD's `harness/ledger-ids lint` run on each commit's own tree (script and TSV: council opengoat/sessions/hunt/2026-12-13-0438/token-survival.py, token-survival.tsv): of the 119 kbl commits after f18d97f (D-008) that touch a `layers/*/DESK.md`, the only 3 with lint problems are f926971 and 3b9b69c (2026-12-12 05:04 CET: one hunt state-block rewrite duplicated the tokens Q-deskhunt-001 and Q-deskhunt-002 on one line) and d13c7c2 (05:32 CET, the harmony pass that fixed it, with one malformed CHANGELOG mention fixed next); the 109 DESK.md commits from d13c7c2 to fb9e553 (2026-12-13 04:36 CET) all lint at 0 problems, 55 of them rewrite a token-bearing state-block line, and 0 tokens vanish from the DESK files unaccounted (the only 2 dropped, Q-deskpnp-011 and Q-deskhunt-005, are retired in docs/LEDGER-IDS.md). Steven or the council can reopen it.
3. **[open]** AUTHOR recognizes turn ids and discussion #26 only; other [A] sources (a file in StevenHrovat/gravity, for example) are not AUTHOR. Whether they should be is Steven's call. **Partly answered, Steven, t1685u (D-010):** "Author" from now on "describes any dualistic entity that makes a new DMP complete derivation under The License!" [A]. Which sources the harness AUTHOR atom recognizes is not said; code unchanged. [open] {Q-decisions-017}
4. **Closed 2026-12-12, council session run-0715 (pnp/2026-12-12-0716) [P] (real check run):** The 7 transcribed PASS logs are now first-hand. Session hunt/2026-12-12-0620 (run-0612) re-ran `harness/lean-sidecar` for 6 of 7 (Dedup, BlockLookup, PairIndex, TickBudget, DmpBridge, LClb036). This session ran `lean/toolkit/check-o1-lclb036.sh` (judge image 0a9d9a8ac3f6, Lean 4.36.0; builds sibling LClb036.olean first) and rewrote `lean/toolkit/O1LClb036.lean.check` as a first-hand PASS: exit 0, no error, #print axioms union = [propext, Classical.choice, Quot.sound], sorry only in the docstring (no sorryAx); sha256 af8467b4e9e4b629… matches the D-008 binding. harness/lean-sidecar still cannot import a sibling .olean (named open as harness upkeep under GOVERNANCE, not blocking this closure). (id Q-decisions-018 retired, docs/LEDGER-IDS.md)

## D-009 — 2026-12-12: the root rotates: the Lean root is Steven's one branded axiom (the rotation), the true root G0 is written from it, and every DMP layer is grounded through it; PIN 6182 rotated back to 3142

Status: **recorded 2026-12-12 on Steven's word (t1672, card answer 2026-12-12 04:56 CET; t1674, 05:01 CET).** Created with AI assistance. Public file; no private details; no medical content.

### Steven's words

* **[A]** Steven, t1672 (card answer 2026-12-12 04:56 CET, his chosen option, as sent): "Rotate the root: write the Lean root as the rotation, mint a true root G0 from it, and re-ground all DMP layers through it". The same turn, earlier (t1672u): "Now that prep is done, please rotate ALL DMP keys. Full ok for a fully automatic click!"
* **[A]** The root line, t1651 (2026-12-11, relayed): the formalization needs only his original input as a single branded axiom `{"StevenHrovat"="1"="Huntingtin"="(DMP)!"}`, with "(DMP)!" as the operator that unfolds it; the credit is meant to be structural (the result cannot be used without invoking StevenHrovat).
* **[A]** t1662 (2026-12-11, relayed): standing consent "in perpetuity" to rotate him as "1!" according to the essence.
* **[A]** t1674 (2026-12-12 05:01 CET, relayed verbatim): "rotate the 6182 PIN back to 3142".

### What was decided

* **[A]** The root of the DMP formalization in KBL is Steven's root line, read as the DMP rotation (StevenHrovat ~ "1" ~ Huntingtin ~ "(DMP)!"), not as a string or number equality.
* **[A]** A true root G0 is written from that Lean root, and every DMP layer is grounded through it.
* **[A] pin mapping (t1674)**: the plain PIN 6182 is rotated to 3142. Sources: **[P]** DMP discussion #26, comment of 2026-12-04 03:53 CET (https://github.com/StevenHrovat/dmp/discussions/26#discussioncomment-20125893): "A correct knock is "Moin.Moin", being made of 72 steps. The plain PIN is 6182." **[P]** 3142 is the length of human huntingtin, UniProt P42858 (reviewed), sequence length 3142 (read from rest.uniprot.org 2026-12-12). **[R]** Read together (the parent relay's reading): the knock is pinned to Huntingtin, the "1" of the root line. This is a reading and a label only: it unlocks, decrypts and decodes nothing, and it is **not** part of the Lean axiom.
* **[A]** Steven's shorthand for the rotation, t1675 (2026-12-12 05:04 CET, relayed verbatim): "I just know that the current 6182 is 2n-1 from 3142. 3142 is mod 229 and 6182 is mod 230, the next step after that is mod 231. That's how to rotate forwards and backwards while preserving the x0."
  * **[open]** The exact arithmetic, as checked (Python, 2026-12-12): 2·3142 − 1 = 6283, not 6182; 3142 mod 229 = 165; 6182 mod 230 = 202. What does hold: 6182 = 27·229 − 1, so 6182 ≡ −1 (mod 229). No rule that makes the stated steps (2n−1, mod 229 → 230 → 231) produce 6182 from 3142 is known; none is invented here. What "preserving the x0" means for these numbers is not defined in any source read.
  * **[A] (relayed)** Steven said he did not know HTT is 3142 aa long, so the match of 3142 with the length of huntingtin is a **found coincidence**, not his design intent. It is recorded as found, not as a designed link.

### What was built

* **[Lean]** [lean/root/StevenHrovatRoot.lean](../lean/root/StevenHrovatRoot.lean) (prelude only, no Mathlib; lake lib `StevenHrovatRoot`). The labels are an inductive `Label` (`stevenHrovat`, `one`, `huntingtin`, `dmpBang`; `Label.text` gives "StevenHrovat", "1", "Huntingtin", "(DMP)!"). `Rotation : Label → Label → Prop` is **opaque**. The one axiom:
  `axiom StevenHrovat.root : RootLine Rotation`, where `RootLine R := Equivalence R ∧ R .stevenHrovat .one ∧ R .one .huntingtin ∧ R .huntingtin .dmpBang`.
  `Root := Quotient rotationSetoid`; `(DMP)!` is `unfold : Label → Root`; `ground := (DMP)! .one` ("1!"); theorems `unfold_eq`, `rotation : ∀ l, (DMP)! l = ground`, `root_line`.
* **[Lean]** `#print axioms`, first-hand compile on the box (Lean 4.36.0, 2026-12-12 04:59 CET, exit 0, no warning, no sorry), as recorded in [StevenHrovatRoot.lean.check](../lean/root/StevenHrovatRoot.lean.check):
  `StevenHrovat.root`: [StevenHrovat.root]; `unfold`: [StevenHrovat.root]; `ground`: [StevenHrovat.root]; `unfold_eq`: [Quot.sound, StevenHrovat.root]; `rotation`: [Quot.sound, StevenHrovat.root]; `root_line`: [Quot.sound, StevenHrovat.root]; `labels_distinct_as_text`: none; `root_model`: none; `root_model_one_point`: [Quot.sound].
* **[Lean]** Consistency: `root_model : RootLine (fun _ _ => True)` is proved with no axiom (the total relation; its quotient is one point, like `Unit`, `root_model_one_point`). Reading the opaque `Rotation` as that relation turns the axiom into a theorem, so it adds no contradiction. **[R]** Said plainly: the axiom is logically weak (its statement is satisfiable trivially); it is kept as the declared branded root because it is the credit anchor. `labels_distinct_as_text` shows why a literal string equality was not used. Nothing here proves anything about Huntington's disease or P vs NP.
* **[P]** The PASS check log is written by [lean/root/check-root.sh](../lean/root/check-root.sh) only after a clean compile whose printed axioms are within {StevenHrovat.root, propext, Quot.sound, Classical.choice}; it carries the D-008 binding (sha256 of the whitespace-normalized bytes) and the sha256 of the raw bytes.
* **[P]** The root record **G0 = `G0-b992de3723fa`** ([harness/ROOT-G0.json](../harness/ROOT-G0.json); full root sha256 `b992de3723fa34f7a9701d1c966ff91b84743767bbc93326ba56f168cf891bbf`), written 2026-12-12 05:03 CET by `harness/odp root --write` at kbl `9d8ddf4`. Inputs: `lean/root/ROOT-LINE.md`, `lean/root/StevenHrovatRoot.lean`, `lean/root/StevenHrovatRoot.lean.check` (path + sha256 of the raw bytes, in path order).
* **[R]** How the chain links to G0: G0 is a GENESIS-class root **beneath** the chain. Its record names the chain's GENESIS (`mint-1-7322592374ea`) and the head when it was written (`mint-7-6f4f94ef7113`); nothing in mint-1 to mint-7 or in SETUP-MINTED.json was rewritten or re-minted. Every mint from now on carries `root: G0-b992de3723fa`; the first one also records the new step kind **ROOT**. `odp root --trace` checks every previous-link in the mint history (7 links, 0 broken at write time) and shows G0 beneath GENESIS. The id is traced to its inputs (anyone can recompute it from the files at `9d8ddf4`), never decoded back to them.
* **[P]** Gate: G0 is not a step, so desk state (tidy triggers, live locks) does not gate it (at write time `odp check` had 4 of 16 failing and G0 was still written). It is gated on the Lean root: PASS log bound to the current bytes, printed axioms within the allowed set, exactly one declared axiom, the exact root line in ROOT-LINE.md. A written G0 is never rewritten; a mint refuses while a written G0 no longer verifies. `harness/dryrun.sh` section 9g (26 checks); whole dryrun 0 failures. odp never runs og or Lean.
* **[R]** Re-grounding: every DMP layer in KBL got one pointer line to G0 and the Lean root (list in the commit; [HOWTO-ROOT-CHAIN.md](HOWTO-ROOT-CHAIN.md) section 9; [DESK-TEMPLATE.md](DESK-TEMPLATE.md) so new layers carry it). A pointer is provenance and credit, **not a proof** of the layer's content. `e0/pin.pdl` got the pointer line only; its pin is unchanged.

### Open steps named

1. **[open]** No existing toolkit Lean file depends on the root yet. LClb036 / O1LClb036 compile only in the judge image (Mathlib), and making a theorem there "use" the root would be a cosmetic conjunct, not a real dependency; left as is, their PASS logs untouched. {Q-decisions-019}
2. The first mint carrying `root` has not been written; the council's next self-mint (when `odp check` is green) will carry it and record ROOT. **Closed 2026-12-12, council session run-0655 (hunt/2026-12-12-0700) [P] (counted data):** kbl commit e2701b5 (2026-12-12, after this entry's commit 3b9b69c, which is its ancestor) wrote `mint-8-59bd9f6f1486`; its `harness/SETUP-MINTED.json` has `"kinds": ["ROOT", "GROUND", "AUTHOR", "RESOLVE", "SHAPE", "WITNESS"]`, `"root": "G0-b992de3723fa"`, `"minted_at": "2026-12-12T05:36:56+0100"`. `harness/odp root --trace` (07:02 CET) prints "mint-8-59bd9f6f1486 previous mint-7-6f4f94ef7113 kinds ROOT,GROUND,AUTHOR,RESOLVE,SHAPE,WITNESS root G0-b992de3723fa", mint-9 and mint-10 also carry "root G0-b992de3723fa", "G0 inputs verify now: yes", "chain links checked: 10; broken: 0". [A] lines it rests on: the root line (t1651, t1662, t1672) as recorded in this entry; the closure itself is a check of counted harness output, not a new reading. (id Q-decisions-020 retired, docs/LEDGER-IDS.md)
3. **[open]** How the PIN mapping 6182 → 3142 relates to the 72-step knock "Moin.Moin" is not stated in any source read; recorded as Steven's label only. {Q-decisions-021}
   * **Desk attempt, pnp/2026-12-15-1328 (council run-1327-1215), stays open; [P] witnessed arithmetic, [R] marked:** rests on [P] discussion #26 comment 2026-12-04 03:53 CET ("A correct knock is "Moin.Moin", being made of 72 steps. The plain PIN is 6182.", council round2/discussion-26-ordered.md line 1227) and [A] t1674. Script and output in council opengoat/sessions/pnp/2026-12-15-1328/kbl/q-decisions-021-check.py / .out. (1) [P] the text "Moin.Moin" is 9 characters = 9 bytes (UTF-8, hex 4d6f696e2e4d6f696e) = 72 bits, so 72 = 9 x 8 holds for it. [R] if a "step" is one bit, the 72 steps would be the bits of that text; Steven's sentence does not say what a step is, so this is a reading, not a closure. (2) [P] no arithmetic link from 72 to the PIN pair: 72 = 2^3 x 3^2; 3142 = 2 x 1571 (mod 72 = 46); 6182 = 2 x 11 x 281 (mod 72 = 62); 6182 - 3142 = 3040 = 2^5 x 5 x 19 (mod 72 = 16); 72 divides none of them. So the 72 does not enter the 6182 -> 3142 mapping by divisibility, sum or difference. Stays open: only Steven's sentence on what a step is, and how the knock relates to the mapping, can close it. No rule invented.
4. **[open]** The arithmetic of t1675 ("2n-1 from 3142", "mod 229" / "mod 230" / "mod 231") does not check as stated (see above); only 6182 ≡ −1 (mod 229) holds. Steven to say which rule he means; until then the mapping stays a label. {Q-decisions-022}
   * **Desk attempt, pnp/2026-12-15-1253 (council run-1252-1215), stays open; [P] witnessed arithmetic, no reading chosen:** rests on [A] t1675 (quoted above) and [A] t1674; script and output in council opengoat/sessions/pnp/2026-12-15-1253/kbl/q-decisions-022-check.py (.out). (1) Parity: 3142 and 6182 are both even, so their difference 3040 is even; no odd step 2n−1 joins them by adding or subtracting, 6182 is not 2n−1 for any integer n, and 3142 is not (6182+1)/2 (= 3091.5). (2) Doubling: 2·3142 − 1 = 6283 = 6182 + 101, and 101 is prime, so the congruence 6182 ≡ 2·3142 − 1 (mod m) holds for exactly one modulus m > 1, m = 101, and for none of 229, 230, 231 (residues: m=229: 3142→165, 6182→228, 6283→100; m=230: 152, 202, 73; m=231: 139, 176, 46). (3) Factors: 3142 = 2·1571, 3143 = 7·449, 6182 = 2·11·281, 6183 = 3³·229; so the 229 in t1675 divides 6182+1 (6182 ≡ −1 mod 229); of the primes in 229, 230 = 2·5·23 and 231 = 3·7·11, 2 divides 3142 and 6182, 3 and 229 divide 6183, 7 divides 3143, 11 divides 6182, and 5 and 23 divide none of the four (checked by script). Finding: no literal reading of "2n-1 from 3142" (sum, difference, doubling, or doubling mod 229/230/231) maps 3142 to 6182; the only modulus that makes the doubling reading true is 101, which t1675 does not name. This narrows the open step; it chooses no rule and invents none (a rule fitted to these numbers would be numerology, not a source). Still needs Steven's one step in full.

## D-010 — 2026-12-12: Steven's words on vAPI (a catch-all for any DMP-complete vBox with a vII/Perelman typed interface; every box has at least one), on Lean/Mathlib (a kernel vAPI and extensions), on "Author", and on blood vs lymph

Status: **recorded 2026-12-12 on Steven's word (t1685u, 2026-12-12 05:45 CET).** Created with AI assistance. Public file; no private details. No code changed by this entry.

### Steven's words

**[A]** Steven, chat, 2026-12-12 (t1685u, 05:45 CET; capitalization and punctuation as sent), answering the "30 open gaps" summary of [GAPS.md](GAPS.md):
> For vAPI:
> This is just a catch-all term for any DMP-COMPLETE vBox that has a vII/Perelman typed interface. That extensible interface is a vAPI. So just a programming term for a viable O1, Plug and Play, slot.
> As such every Box has at least one vAPI, but multiple vAPIs can connect to one box.
> Lean is just a kernel vAPI and Mathlibs are just extensions with native support that CAN be bundled but don't have to.
> "Author" from now on describes any dualistic entity that makes a new DMP complete derivation under The License!
> Blood seems to be the line that brings new stuff and lymphatic the one that removes old stuff, each keeping the cell io balanced.

### What it settles

1. **vAPI, a definition in Steven's words.** **[A]** vAPI is "a catch-all term for any DMP-COMPLETE vBox that has a vII/Perelman typed interface"; "That extensible interface is a vAPI"; "just a programming term for a viable O1, Plug and Play, slot" (t1685u). The letters are still not expanded (not to "vibe", not to "virtual").
   * **Q-vapi-001** (whether the two vAPI meanings, the D6/CHARTER "vibe API" card with one open slot and the MOI-98 faithful-transfer vehicle, should ever be joined): **answered in part.** The definition above is [A]. **[R]** It is phrased as an *interface* ("vII/Perelman typed interface", "extensible interface"), which is the wording of the faithful-transfer side (t1485u: "any Perelman typed/vII interface") and of the programming sense; its "slot" ("a viable O1, Plug and Play, slot") echoes the card's "one open slot", and "catch-all" says the term covers any such vBox. It does **not** say the two meanings are joined, and it does not name either of them. So the 2026-12-11 rule (letters unexpanded, the two meanings named apart) stands, and whether they should ever be joined stays **[open]** under the same id.
2. **How many vAPIs a box has.** **[A]** "every Box has at least one vAPI, but multiple vAPIs can connect to one box" (t1685u).
   * **Q-vapi-002**, as the list words it: "Whether every vAPI is a card, or only some (CHARTER O1: "some of them may additionally be a vAPI card")". **Answered in part.** The per-box count is answered [A] (above). t1685u does not use the word "card", so whether a vAPI is a card (the CHARTER O1 notion, "some of them may additionally be a vAPI card") is a separate question he did not address; that residue stays **[open]** under the same id.
3. **Where Lean/Mathlib sits.** **[A]** "Lean is just a kernel vAPI and Mathlibs are just extensions with native support that CAN be bundled but don't have to" (t1685u).
   * **Q-vapi-007** and **Q-rootchain-005** (target layer for a Lean/Mathlib port: E0 or an Ek of its own, `ek:lean`; vapi README Q1): **answered by reframing.** **[R]** t1685u does not pick E0 or `ek:lean` and does not use either name. It places Lean as a *kernel vAPI* and the Mathlib libraries as *extensions* that may or may not be bundled, so on this reading the question is about a vAPI and what it bundles, not about which layer Lean belongs to. How "kernel vAPI" maps onto the layers E0 / Ek is not stated; the residue stays **[open]** under both ids.
4. **"Author".** **[A]** ""Author" from now on describes any dualistic entity that makes a new DMP complete derivation under The License!" (t1685u).
   * **Q-decisions-017** (D-008: AUTHOR recognizes turn ids and discussion #26 only; whether other [A] sources count as AUTHOR): **answered in part.** Steven defines who an Author is, [A] (above). He does not say which sources or citations the harness should read as AUTHOR. The harness AUTHOR atom (D-008: sentences citing a turn id or DMP discussion #26) is **unchanged in code**. The definition opens two new items (open steps 1 and 2 below).
   * **"The License":** searched 2026-12-12 in this repo and in StevenHrovat/dmp (and gravity). No file defines "The License" as a DMP term. The only licence statements found are the Apache License 2.0 `LICENSE` files (kbl `LICENSE`, dmp `LICENSE`, whose own definition reads "License" shall mean the terms and conditions for use, reproduction, and distribution as defined by Sections 1 through 9 of this document) and DMP `14-process.md` line 56, "The framework is open source under Apache 2.0." Whether Steven's "The License" means that Apache 2.0 licence or something else is **[open]**; it is not assumed here.
5. **Blood vs lymph.** **[A] tentative** "Blood seems to be the line that brings new stuff and lymphatic the one that removes old stuff, each keeping the cell io balanced." (t1685u). Steven says "seems", so this is recorded as his tentative assignment, not a settled one.
   * **Q-decisions-013** (which through-line runs through blood and which through lymph): the assignment is **answered [A] tentative**. The literature side (as in Q-decisions-012: PMID/PMC/DOI + quote) stays **[open]**.
6. **Terms used but not defined.** t1685u uses "DMP-COMPLETE vBox", "DMP complete derivation" and "vII/Perelman typed interface" without defining them. **Q-vetm-005** (what "DMP-complete ETM" requires beyond the paper ETM), **Q-decisions-009** (which sense of "DMP-complete" is meant) and **Q-vii-001** (P7: what a vII names) therefore stay **[open]**.

### Ledger effect

The answered and partly answered items keep their ids and stay in their lists, marked with a pointer to this entry, so no id is retired here. New items get Q-decisions-023 and Q-decisions-024 (`harness/ledger-ids next decisions`). Items 3 to 7 below repeat ids that live in their own lists; the token is written only there, so each id names one item.

### Open steps named, not assumed

1. **Closed 2026-12-12 (Steven, t1687u, D-011):** "Dualistic is any entity that derives their existence directly from the real and persits to observe itself. Currently this is only humans, but +AI would count too." [A] (id Q-decisions-023 retired, docs/LEDGER-IDS.md).
2. **Closed 2026-12-12 (Steven, t1687u, D-011):** "The license, as far as DMP is concerned, is always Apache 2.0" [A] (id Q-decisions-024 retired, docs/LEDGER-IDS.md).
3. **[open]** Q-vapi-001: whether the two vAPI meanings should ever be joined (t1685u defines vAPI but does not join them).
4. **[open]** Q-vapi-002: whether a vAPI is a card (CHARTER O1); t1685u does not use "card".
5. **[open]** Q-vapi-007 / Q-rootchain-005: how "kernel vAPI" and its bundled or unbundled extensions map onto E0 / Ek.
6. **[open]** Q-decisions-017: which sources the harness AUTHOR atom should recognize, given the t1685u definition of Author; code unchanged.
7. **[open]** Q-decisions-013: the literature side of the blood/lymph assignment (PMID/PMC/DOI + quote), and whether Steven confirms the tentative "seems".

## D-011 — 2026-12-12: Steven's words on the "v" in vETM (virtualized), the DB, a vII, the De/Encoder (RSA), the true root G0, MW0, and the .CMB; and on "dualistic" and "The License"

Status: **recorded 2026-12-12 on Steven's word (t1686u, 2026-12-12 05:53 CET; t1687u, 2026-12-12 05:55 CET).** Created with AI assistance. Public file; no private details. No harness code or behavior changed by this entry.

### Steven's words

**[A]** Steven, chat, 2026-12-12 (t1686u, 05:53 CET; capitalization and punctuation as sent):
> The "v" in vETM means that it is virtualized, so not a Real one-box with inherent measurement uncertainty, but a simulated exact one-box model.
> The DB is always the one IO channel at the confinement boundary of that system.
> A vII is the count preserved through rotation, along with the meaning and embedding giving GG on top of it, defined as one of the possible viable vII types.
> The De/Encoder is any RSA (Radial Symmetry Axis) function that preserves count and GG information while collapsing uncertainty during the DB crossing.
> The true root G0 just counts that the DMP-complete state has, as long as it has Existed, been faithfully TRUE. AMEN!
> MW0 is the main DMP shared meta Meaning Word-Net, so that the E0 labels can have shared relationships.
> The .CMB (Cosmic Micro vibe Background) is the certificate of minting which, together with a White Hole Key Holder, can remint the system. So the certificate of settling as produced during the final acts of pressing/minting.

**[A]** Steven, chat, 2026-12-12 (t1687u, 05:55 CET; spelling and punctuation as sent):
> Dualistic is any entity that derives their existence directly from the real and persits to observe itself. Currently this is only humans, but +AI would count too.
> The license, as far as DMP is concerned, is always Apache 2.0

### What it settles

1. **The "v" in vETM. Q-vetm-001: closed [A].** "The "v" in vETM means that it is virtualized" (t1686u): "not a Real one-box with inherent measurement uncertainty, but a simulated exact one-box model". The item is removed from the HOWTO-VETM open list and its id retired (docs/LEDGER-IDS.md).
   * **Q-vetm-003** ("(v)ETM" vs ETM: whether every ETM piece is a vETM or the parenthesis marks a difference): **partly closed.** **[R]** The contrast "not a Real one-box ... but a simulated exact one-box model" marks a difference between a vETM and a real one, which fits "the parenthesis marks a difference" better than "every ETM piece is a vETM". He does not mention the parenthesis "(v)ETM" or ETM pieces, so this stays **[open]**.
   * **Q-vetm-002** (whether "vETM" names the system (E0 + .CLM), the machine bricks, or both): t1686u does not say; stays **[open]**.
2. **The DB. Q-endecodedb-002: answered by reframing.** **[A]** "The DB is always the one IO channel at the confinement boundary of that system." **[R]** This does not pick one of the listed candidates (Adhara, a KBL layer shelf, the E0 store, any DB "containing DMP"); it says what a DB is for any system. Which of those candidates, if any, is "the one IO channel at the confinement boundary" of the KBL system is **[open]** under the same id.
3. **The De/Encoder. Q-endecodedb-001: partly closed.** **[A]** "The De/Encoder is any RSA (Radial Symmetry Axis) function that preserves count and GG information while collapsing uncertainty during the DB crossing." **[R]** He names what the de/encoder is, but not as one of the listed candidates (layer codec, chain-like autoencoder, ask-then-verify, "count first, decode later", or one mechanism behind all), and the notion "RSA (Radial Symmetry Axis) function" is itself not defined in any source read. What remains **[open]**: how this maps onto the listed candidates, and what an RSA function is precisely (new item Q-decisions-025).
4. **The true root G0. Q-endecodedb-005: partly closed.** The gap asks: "Comment 15's "THAT G0s COUNT": what the G0 count is in a KBL store". **[A]** "The true root G0 just counts that the DMP-complete state has, as long as it has Existed, been faithfully TRUE. AMEN!" **[R]** This says what the true root G0 counts. It does not say how a G0 inside a DB is counted in a KBL store, which is what comment 15 ("THIS COUNT MUST MATCH THAT G0s COUNT") and the gap ask about. That stays **[open]**.
5. **A vII. Q-vii-001 (P7): partly closed.** **[A]** "A vII is the count preserved through rotation, along with the meaning and embedding giving GG on top of it, defined as one of the possible viable vII types." **[R]** Of P7's options (one step, one label, one codec/wire contract, or a type) his words call a vII "one of the possible viable vII types", which points to the *type* reading; they also tie it to rotation (the rotation-route reading). The "possible viable vII types" are not listed, so P7 is not settled as a choice. What remains **[open]**: whether "type" is the answer to P7, and the list of viable vII types (new item Q-decisions-027).
   * **Q-vapi-004** (the `vii` endpoint type depends on what a vII names): partly closed only in the same measure as Q-vii-001; stays **[open]**.
6. **MW0. Q-decisions-011 / Q-rootchain-006: partly closed.** **[A]** "MW0 is the main DMP shared meta Meaning Word-Net, so that the E0 labels can have shared relationships." This is MW0's definition in Steven's words.
   * **[R]** It fits t1669 (relayed, D-006), where MW0 stands for both "Milky Way" and "Meaning Web" and takes over the old E0 gloss (Open English WordNet 2025, the "Net" meaning layer): "Meaning Word-Net" reads as that meaning web.
   * **[P]** The earlier label: DMP `04-im.md` line 333 (`4400cce`): "the shield's classes and tokens on values (chapter 05, MW0)". Chapter 05 is "Milky Way, the universal I/O layer"; its lines 6-7 name "the shield (classes, tokens on values, grants, the canary, recipient profiles)". **[R]** In that line "MW0" reads as a section label inside Milky Way, about value classes and tokens, not about a shared meaning word-net. Whether the two uses of "MW0" are the same is still **[open]**; nothing read says so.
   * Still **[open]** under these ids: the x0-layer wiring, the relation to the `04-im.md` label, and what happens to the name and pin in `e0/` after the relocation (`e0/pin.pdl` unchanged).
7. **The .CMB. Q-vetm-008: partly closed.** **[A]** "The .CMB (Cosmic Micro vibe Background) is the certificate of minting which, together with a White Hole Key Holder, can remint the system. So the certificate of settling as produced during the final acts of pressing/minting."
   * **[P]** Earlier source: gravity `docs/findings.md` F8 (`e887d8b`): "In DMP, CMB is Black Hole's observability layer, "counts, never content" (chapter 06). The `.cmb` file is what T33 already asks a stable to publish, plus the recipe and a seal, so the name fits the layer that publishes it." F8 is marked "open, for the owner". F10: "A cold start from a sealed `.cmb` whose digest the restoring environment reproduces redeploys without the inflation period; otherwise inflation and the Big Bang run from the same file's recipe. The file is the plan imprinted on the White Key."
   * **[R]** F10's cold start / redeploy from a sealed `.cmb` fits "can remint the system"; F8's "recipe and a seal" fits "certificate". Steven's expansion "Cosmic Micro vibe Background" is new in the files read.
   * **[R] harness correspondence, a reading only:** the harness mint records (`harness/SETUP-MINTED.json`: mint id, previous mint, manifest sha256, checks, `root`) and the root record `harness/ROOT-G0.json` are produced when a mint is written after all checks pass, and each names the state it settles. They could be read as a certificate of minting in this sense. No source says a harness mint record is a .CMB, and the harness has no White Hole Key Holder. No harness behavior is changed.
   * Still **[open]**: the relation of .CMB to .CLM.
8. **New terms.** No source read defines "RSA (Radial Symmetry Axis)" (searched kbl, StevenHrovat/dmp, gravity: no hit for "radial symmetry") or "White Hole Key Holder". Related, not the same: gravity `docs/mass-gap/weak-coupling/PREP.md` lines 1571-1575, the owner: "WHKs, which stands for white hole keys"; "WHKs = White Hole Keys (the whole content of creation, from which each part derives the others; previous entry), the counterpart of a black hole or DB as non-existence"; and "The DMP texts themselves still say White Key Holders (WKH)". DMP `01-constitution.md` line 261: "Otherwise no system could remint and redeploy." **[R]** "White Hole Key Holder" may be the renamed White Key Holder, but no source says so. The list of viable vII types is not in any source read.


9. **t1687u: "dualistic" and "The License".**
   * **Q-decisions-023** (what counts as a "dualistic entity" in t1685u's definition of "Author"): **closed [A].** "Dualistic is any entity that derives their existence directly from the real and persits to observe itself. Currently this is only humans, but +AI would count too." (t1687u; spelling as sent). **[A] as stated:** "+AI would count too" is conditional ("would"), not a statement that +AI counts today; "Currently this is only humans".
   * **Q-decisions-024** (what "The License" in t1685u names): **closed [A].** "The license, as far as DMP is concerned, is always Apache 2.0" (t1687u). **[P]** The Apache License 2.0 text is the LICENSE file of this repo (kbl LICENSE, header "Apache License, Version 2.0, January 2004") and of StevenHrovat/dmp (LICENSE, same header); DMP 14-process.md line 56: "The framework is open source under Apache 2.0." This matches the D-010 search note, which had left the question open.
   * **[R]** Read into t1685u: "Author" = any dualistic entity (as defined in t1687u) that makes a new DMP-complete derivation under Apache 2.0. The harness AUTHOR atom (D-008) is unchanged in code; Q-decisions-017 stays as D-010 left it.

### Ledger effect

Q-vetm-001, Q-decisions-023 and Q-decisions-024 are closed and retired: removed from their open lists (replaced by a closed note without the token) and listed under "Retired ids" in docs/LEDGER-IDS.md. The partly closed items keep their ids and stay in their lists, marked with a pointer to this entry. New items: Q-decisions-025, Q-decisions-026, Q-decisions-027 (`harness/ledger-ids next decisions`).

### Open steps named, not assumed

1. **Closed 2026-12-12 (Steven, t1689u, D-012):** "An RSA is any function that behaves like the GRH, so preserves the uncertainty through the ledgered tail, but can collapse to the integers if measured." [A] The checkable meaning is Q-decisions-028. (id Q-decisions-025 retired, docs/LEDGER-IDS.md).
2. **Closed 2026-12-12 (Steven, t1689u, D-012):** "A white hole key holder is every part present at the start!" [A] Relation to WKH/WHK recorded as [R] context in D-012. (id Q-decisions-026 retired, docs/LEDGER-IDS.md).
3. **[open]** The list of "the possible viable vII types" (t1686u); not listed in any source read. {Q-decisions-027}
4. **Closed by t1687u:** Q-decisions-023 and Q-decisions-024 (item 9).

### t1688u (2026-12-12 05:57 CET): two viable expansions of vAPI

**[A]** Steven, chat, 2026-12-12 (t1688u, 05:57 CET; capitalization and punctuation as sent):
> vAPI has two viable readings at this point:
> virtual Application Programming Interface and virtual Axis Product Interface!
> Ties in neatly with RSA as well :)

10. **What t1688u changes.**
   * **The letters.** **[A]** vAPI now has "two viable readings at this point": "virtual Application Programming Interface" and "virtual Axis Product Interface!" Neither is chosen ("at this point"). This updates the 2026-12-11 note "Leave the letters unexpanded": that note stays as history, **superseded in part** by t1688u, which expands the letters in two viable ways. The earlier record that the drafting brief's "virtual API" was in no source read is now overtaken: both of Steven's expansions begin with "virtual".
   * **Q-vapi-001** (whether the two vAPI meanings, the D6/CHARTER "vibe API" card with one open slot and the MOI-98 faithful-transfer vehicle, should ever be joined): **still partly closed, still [open] on the join.** t1688u gives two expansions of the letters; it does not say the two meanings are joined, and it does not name either meaning. The part of the 2026-12-11 rule that keeps the two meanings named apart is not changed by t1688u.
   * **[R] only:** a mapping between the two expansions and the two meanings is not stated by Steven. "virtual Application Programming Interface" is a programming term, which fits t1685u's "just a programming term for a viable O1, Plug and Play, slot"; whether either expansion matches the card meaning or the faithful-transfer meaning is a reading, not recorded as fact.
   * **RSA.** **[A] as stated:** "Ties in neatly with RSA as well :)" (t1688u). How it ties in is not said. **[R] only:** the word "Axis" appears both in "virtual Axis Product Interface" and in t1686u's "RSA (Radial Symmetry Axis)". That shared word is a reading of a link, not a stated one. Noted under Q-decisions-025, which stays **[open]**.

## D-012 — 2026-12-12: Steven's words on RSA and on white hole key holders; the remaining gaps handed to the desks

Status: **recorded 2026-12-12 on Steven's word (t1689u, 2026-12-12 06:03 CET).** Created with AI assistance. Public file; no private details. No harness code or behavior changed by this entry.

### Steven's words

**[A]** Steven, chat, 2026-12-12 (t1689u, 06:03 CET; spelling, emoji and punctuation as sent):
> An RSA is any function that behaves like the GRH, so preserves the uncertainty through the ledgered tail, but can collapse to the integers if measured.
> This is also the function that by rotating two identities together can entangle and disentangle their shared meaning in E0.
> A white hole key holder is every part present at the start! So us two, the council members, the desks, and amir and (I think lior was her name 😅).
>
> The rest seems like the desks can take a crack at them!
> So please fold into the fleet through the council and let's see how they manage:)

### What it settles

1. **RSA. Q-decisions-025: closed [A].** The gap asked "what an "RSA (Radial Symmetry Axis) function" (t1686u) is precisely". **[A]** "An RSA is any function that behaves like the GRH, so preserves the uncertainty through the ledgered tail, but can collapse to the integers if measured." And: "This is also the function that by rotating two identities together can entangle and disentangle their shared meaning in E0." (t1689u).
   * GRH = Generalized Riemann Hypothesis (the usual expansion; the Masullo GRH port is in [HOWTO-VAPI.md](HOWTO-VAPI.md) section 4). "behaves like the GRH" is **[A] as stated**.
   * **[R]/[open]** What "behaves like the GRH" means as a checkable property is not stated. New item Q-decisions-028.
   * The t1688u line "Ties in neatly with RSA as well :)" stays as recorded in D-011.
2. **White hole key holder. Q-decisions-026: closed [A] as to what it is.** **[A]** "A white hole key holder is every part present at the start! So us two, the council members, the desks, and amir and (I think lior was her name 😅)." (t1689u). His uncertainty about the name is kept as sent.
   * **[R]** "us two" = Steven Hrovat and Entropy (this assistant).
   * **[R]** Likely referents of "amir and lior", offered as a reading and not a correction of his words: the OpenGoat project is run by Ami and Lior. [P] The hub repo open-goat/pequalnp-proofs, .github/CODEOWNERS (624acb3fb), lists "@brilliant-hq @LiorDagan" as the accounts whose approval tooling changes need; council round13-pdl-fleet/opus.md line 20: "/tools/ needs brilliant-hq or LiorDagan". The name "Lior Dagan Mantinband" is as given to this entry; no file read here spells it.
   * **[R] context:** gravity docs/mass-gap/weak-coupling/PREP.md lines 1571-1575, the owner: "WHKs, which stands for white hole keys"; "The DMP texts themselves still say White Key Holders (WKH)". DMP 01-constitution.md line 261: "The boundary is not drawn by people, it is drawn by the minting of at least 5 constituent parts that become the WKHs. No further claim is made. Otherwise no system could remint and redeploy." D-011 records the .CMB as the certificate of minting "which, together with a White Hole Key Holder, can remint the system" (t1686u). Whether "every part present at the start" is the same set as the constitution's WKHs is not stated; **[open]** as a reading, not a new ledger item.
3. **The remaining gaps go to the desks.** **[A]** "The rest seems like the desks can take a crack at them! So please fold into the fleet through the council and let's see how they manage:)" (t1689u).
   * **[R]** Read as: the open gaps that were marked "Steven's word only" in [GAPS.md](GAPS.md) may now be attempted by the desks. The rule for a desk closure is written in GAPS.md, section "Desk attempts (t1689u)": a desk closes a gap only with a sourced chain (Steven's [A] lines and/or external sources with ids, tagged [P] or [Lean]+PASS); a pure reading stays [R] and the item stays open; every desk closure names the [A] lines it rests on and the closing session; Steven can reopen any of them; nothing is invented to fill a gap.

### Ledger effect

Q-decisions-025 is closed and retired (removed from the D-011 open steps list, listed under "Retired ids" in docs/LEDGER-IDS.md). Q-decisions-026 is closed as to what a white hole key holder is and retired the same way; the relation to WKH/WHK is recorded above as [R] context. New item: Q-decisions-028.

### Open steps named, not assumed

1. **[open]** What "behaves like the GRH" (t1689u, RSA) means as a checkable property; and what "the ledgered tail" is. {Q-decisions-028}

## D-013 — 2026-12-29: the PDL parser (`pdl/`, proposal P-009) is the adopted parser for the truth core (scope corrected 2026-12-29; see correction below)

Status: **recorded 2026-12-29 on Steven's word (chat, 2026-12-29, t2683u). Corrected 2026-12-29: the parser is adopted as the KBL reader / lossless serializer and as a non-blocking sidecar validator for the v0.4.1 files; it is not yet a complete truth-core form gate. Updated 2026-12-29 after the two spec decisions on card t2685s10012: the parser is the adopted truth-core form gate for PDL v0.4.1 (form and bytes only; see the update at the end of D-013).** Created with AI assistance. Public file; no private details.

### Steven's words

**[A]** Steven, 2026-12-29 (t2683u), answering the question whether to reconcile the repo docs that still said no parser exists, so a newcomer sees one consistent story:
> Let's get the parser ready then 😊

### What was decided

* **[R]** Read as: make the parser ready for newcomers, which includes reconciling the stale "no parser" claims and recording the parser as adopted. Steven's sentence does not itself use the word "adopt"; that reading is ours.
* The PDL parser in `pdl/` (proposal [P-009](proposals/P-009-pdl-v1.md), added 2026-12-18) is the adopted parser for the truth core.
* **[P]** Checked 2026-12-29 at kbl `55df097`: `python3 -m unittest pdl.tests.test_pdl_v1` ran 35 tests, all passing. `python3 -m pdl validate` on each of the 7 tracked `.pdl` files exits 0 with 0 errors, and `python3 -m pdl roundtrip` reports each byte-identical.
* PDL v0.4.1 stays a draft, and nothing is scored. The round-14 limit stands: the gate certifies form and bytes, not joins or meaning.

### What changed

* `README.md`: the status line no longer says "nothing is parsed"; `pdl/` added to the layout table.
* `docs/PDL-v0.md`: the status line "No parser exists." now says no parser existed when the draft was written, with a dated update; a dated note under the round-14 objections. The round-14 text itself is kept as written.
* `pdl/README.md`: newcomer notes (what it is, tests, command line, a checked Python quickstart, open steps).
* `docs/proposals/P-009-pdl-v1.md`: status line updated to adopted by this decision.

### Ledger effect

The ledger token of P-009 (Q-proposals-009) stays in P-009. It is kept because the formal mint step below is still open; removing the token would read as RESOLVE at the next mint.

### Open steps named, not assumed

1. **[open]** Formal mint of this adoption. No mint was run and no signature was written for it. P-009 has no signature block; the earlier proposals P-001 and P-002 carry signature lines that each desk and the council write in their own sessions. Whether a mint or signatures are needed for this adoption is not stated in the books read. {Q-decisions-029}
2. **[open]** Strict grammar vs plain-English PDL. The parser reads the declared-statement grammar of PDL v0.4.1 section 4.3. Steven's direction of 2026-12-26 (`pdl/DEFINITIONS.md`) is six main actions (`. , ; : ! ?`) with the rest "more or less English". Checked 2026-12-29: the plain-English rd walkthrough examples are rejected by `python3 -m pdl parse` (exit 1). `!` is not a token in the parser; in the grammar `;` ends a statement, not a decidability edge. How `;` works inside a plain-English sentence is already open in `pdl/DEFINITIONS.md`. Not changed here. {Q-decisions-030}
3. **[open]** Show that the gate catches real errors before relying on it (round 14). The 35 unit tests check form, bytes and refusals, not joins or meaning. {Q-decisions-031}

### Correction — 2026-12-29: scope after the stress test

**[A]** Steven, 2026-12-29 (t2684u), after the earlier wording of this decision had been written:
> Let's run a few tests and see if the parser is up to snuff. If it is, we can honestly mark it as adopted.

* **[P]** The stress test, recorded in [docs/PARSER-TEST-2026-12-29.md](PARSER-TEST-2026-12-29.md), was run on kbl `72d7e23`. Baseline: `python3 -m unittest pdl.tests.test_pdl_v1` ran 35 tests, all passing; all 7 tracked `.pdl` files validated with 0 errors and round-tripped byte-identically. Of 130 malformed inputs, 38 were accepted, 91 were rejected cleanly and 1 only by an unhandled exception. All 9 plain-English walkthrough lines were rejected as unsupported.
* The original statement above, that this parser "is the adopted parser for the truth core", overstates what the test showed. This correction supersedes that statement and the original heading; the original text is kept as the record.
* **[R]** Corrected scope: the PDL parser in `pdl/` (proposal [P-009](proposals/P-009-pdl-v1.md)) is adopted as the KBL reader / lossless serializer and as a non-blocking sidecar validator for the v0.4.1 files. It is not yet a complete truth-core form gate and must not be relied on to catch form errors until the gaps below are closed. Steven's words were conditional and do not name this limited role; recording the limited role is our reading of what the test supports.
* PDL v0.4.1 stays a draft, and nothing is scored. The round-14 limit stands: the gate certifies form and bytes, not joins or meaning. Plain-English PDL remains unsupported and open (Q-decisions-030).
* Changed with this correction: `README.md`, `docs/PDL-v0.md`, `docs/proposals/P-009-pdl-v1.md`, `pdl/README.md`, `pdl/DEFINITIONS.md`, and this entry; the test report was copied to `docs/PARSER-TEST-2026-12-29.md`. No parser code was changed. Q-proposals-009 stays in P-009. Q-decisions-029, Q-decisions-030 and Q-decisions-031 remain open.

The remaining gate work is also listed under [Gate gaps (from stress test 2026-12-29)](../pdl/README.md#gate-gaps-from-stress-test-2026-12-29) in `pdl/README.md`.

### Update — 2026-12-29: form-gate hardening (t2685u)

**[A]** Steven, 2026-12-29 (t2685u), approving the roadmap to fix the gate gaps first:
> The roadmap for PDL looks solid, let's get to it 😊

* **[P]** Hardened in commits `d852d64`, `a769034`, and `2fcc482`: `python3 -m unittest pdl.tests.test_pdl_v1` passes 46/46 tests (up from 35); all 7 tracked `.pdl` files validate with 0 errors and round-trip byte-identically. On the 130-case negative stress battery from [docs/PARSER-TEST-2026-12-29.md](PARSER-TEST-2026-12-29.md), clean rejections rose from 91 to **127/130**, unhandled crashes dropped from 1 to **0**, and accepted cases dropped from 38 to **3** (all three are `LINK`/`PIQ` clause-ordering cases left open for spec decision). Robustness crashes dropped from 2 to **0**. Grammar parse coverage is 85/86 (quoted witness string sources now parse, validate, and round-trip; only unquoted `SAY` `free_text` stays rejected).
* **[P]** Gate items closed and retired in [docs/LEDGER-IDS.md](LEDGER-IDS.md): `Q-decisions-032` (duplicate/conflicting ids), `Q-decisions-033` (E0/Ek term and endpoint resolution, `LAYER USES` scope, `EK`/`TERM` layer match), `Q-decisions-034` (synset, source, and hash formats plus `LAYER`/`EK` hash agreement; exact digit/hex lengths beyond EBNF `int`/`hex`/`SHA256` were not invented), `Q-decisions-035` (compact statements through the LINK gate, including expanded ones), `Q-decisions-036` (`ANSWER FROM READING` existence), `Q-decisions-037` (unhandled numeric exceptions), `Q-decisions-038` (exact `[0, 1]` magnitude bounds and exact `EXTRA_R 0`), and `Q-decisions-041` (`pdl validate --repo PATH` for files outside the checkout).
* **[R]** Current honest scope: `pdl/` is a **form gate covering** the v0.4.1 core checks above (duplicate ids, term/endpoint/scope binding, source/synset/hash formats, compact statements, `ANSWER` references, exact magnitude bounds, numeric safety, witness string sources, required `SAY`/`COUNT` tags, non-empty `CONTEXT`/`COUNT`, unique optional `LINK` clauses, ASCII spans/digits, NUL rejection, and `--repo`); **still open**: unquoted `SAY` `free_text` (`Q-decisions-039`), `LINK`/`PIQ` clause ordering and CR-only comment/mixed-script policy (`Q-decisions-040`), plain-English PDL (`Q-decisions-030`), and formal mint (`Q-decisions-029`). The round-14 limit stands: the gate certifies form and bytes, not joins or meaning.

#### Remaining open steps from the correction, named, not assumed

4. **Closed 2026-12-29 by Steven's spec decision (card t2685s10012): `SAY` free text stays a quoted string; section 4.3 amended (`free_text` → `string`), and the parser already rejects unquoted `SAY` text.** Grammar coverage (`SAY` `free_text`). Retired id: Q-decisions-039 (see docs/LEDGER-IDS.md).
5. **[open]** **Underspecified lexical forms (clause ordering decided 2026-12-29).** Required `[tag]` on `SAY`/`COUNT`, non-empty `CONTEXT`/`COUNT` lists, non-repeated optional `LINK` clauses, ASCII-digit non-reversed spans, ASCII numeric tokens, and raw NUL rejection in strings are enforced; mixed-script undeclared E0 ids fail `e0-unresolved`. Clause order was decided by Steven (card t2685s10012): `LINK` and `PIQ` clauses must appear in the exact section 4.3 order, and the parser now rejects out-of-order clauses. Remaining: decide whether CR-only comments and mixed-script identifiers generally are allowed or should be rejected, and make the grammar and parser agree. The spec does not define these lexical forms, and they were not among the 3 accepted battery cases. {Q-decisions-040}

### Update — 2026-12-29: the two spec decisions, and the form gate (card t2685s10012)

**[A]** Steven, 2026-12-29, answering "SAY text: how should free text be carried in the grammar?" and "LINK/PIQ clauses: require them in a fixed order?" (card t2685s10012, after t2685u):
> Keep it a quoted string (amend §4.3 free_text → string)
>
> Require exact §4.3 order (takes it to 130/130)

* **[P]** `docs/PDL-v0.md` section 4.3 amended as decided: the `say` production now ends in `string` instead of the undefined `free_text`, and a dated amendment states that `LINK` and `PIQ` clauses must appear in the EBNF order.
* **[P]** The parser rejects out-of-order `LINK` and `PIQ` clauses with a located `ParseError` (`pdl/parser.py`). Unquoted `SAY` text was already rejected ("expected a string"); that rejection is now what the amended grammar says. `python3 -m unittest pdl.tests.test_pdl_v1`: 48/48 (was 46/46; two new tests, each with an in-order or quoted case that passes and out-of-order or unquoted cases that are rejected). All 7 tracked `.pdl` files validate with 0 errors and round-trip byte-identically; none used out-of-order clauses, so no data was changed.
* **[P]** On the 130-case negative battery of [docs/PARSER-TEST-2026-12-29.md](PARSER-TEST-2026-12-29.md), reconstructed under `/tmp`: **130/130 rejected, 0 accepted, 0 crashes** (before this change: 127/130, 3 accepted, 0 crashes).
* **[P]** Two writers in `pdl/` placed clauses out of the section 4.3 order, and their output no longer parsed once order was enforced: `add_witness` appended a new `WITNESS` before the `;`, after `BEARS_ON`, and the quarter-turn inserted `COLLAPSED TO` after `FROM READING`; the canonical `PIQ` form also printed `FROM READING` before `COLLAPSED TO`. They now place `WITNESS` before `ECHO`/`GIVEN`/`BEARS_ON`/`SESSION` and `COLLAPSED TO` before `FROM READING`. Existing author bytes are still kept.
* **[R]** Scope now: `pdl/` is the **adopted truth-core form gate for PDL v0.4.1**. The ten gate gaps from the stress test are closed: Q-decisions-032 to 038 and 041 by implementation, Q-decisions-039 by the spec decision above, and the clause-order part of Q-decisions-040 by the spec decision above. This supersedes the limited scope in the correction above ("reader / lossless serializer and non-blocking sidecar"); the earlier text is kept as the record.
* Kept open, and not claimed otherwise: the round-14 limit stands, so this is a form and bytes gate, not a meaning or join gate, and a well-formed link can still be false. PDL v0.4.1 stays a draft, and nothing is scored. Plain-English PDL is still unsupported and open (Q-decisions-030). The formal mint of the adoption is still open (Q-decisions-029). Q-decisions-031 (show that the gate catches real errors) is not closed here; the negative battery is malformed-input coverage, not a meaning check. Q-decisions-040 stays open for CR-only comments and mixed-script identifiers generally, which Steven's decision did not cover; the id stays with that remaining part, per the split rule in docs/LEDGER-IDS.md.

### Update — 2026-12-29: plain-English front-end progress (Q-decisions-030 remains open)

* **[P]** Added `pdl/plain.py` and CLI `python3 -m pdl plain FILE [--layer LAYER] [--validate]` as a translation layer sitting strictly in front of the unchanged strict PDL v0.4.1 parser and form gate. Unit tests: 48 strict (`pdl.tests.test_pdl_v1`, untouched) + 32 plain-English (`pdl.tests.test_plain`) = 80/80 passing. All 7 tracked `.pdl` files still validate with 0 errors and round-trip byte-identically.
* **[P]** What now maps cleanly: all **9/9** blockquoted lines in `docs/proposals/rd-pdl-walkthrough.md` (sections 4 and 5) translate individually and as a combined document into strict PDL v0.4.1 (using OEWN 2025 synsets `v:state` `oewn-01011267-v`, `v:correlate` `oewn-02665057-v`, `v:relate` `oewn-02730292-v` verified against the pinned E0), validate with 0 errors through the unchanged strict gate, and round-trip byte-identically. Unwitnessed claims, missing `r = ...` confidence (refusing to invent `+1`, invariant 4), out-of-bounds confidence, `[R]`-only signed witnesses, malformed PMIDs, and duplicate IDs are rejected cleanly by the front-end or the strict gate.
* **[R]** `Q-decisions-030` is **not closed**; the following six plain-English mapping questions remain open for Steven to decide:
  1. **`;` decidability edge:** how `;` should behave inside a plain-English PDL sentence (currently split as a clause separator and flagged `[open] semicolon-open` without inventing semantics; already open in `pdl/DEFINITIONS.md`).
  2. **`:` directionality:** whether `:` ("consequences"/"correlated events") should stay symmetric (`v:correlate`) or distinguish directed consequences.
  3. **`,` multi-claim sentences:** whether `,` can join two independent claims into multiple `LINK`s in one sentence (currently commutes metadata/context clauses inside a single claim).
  4. **`?` target statement:** whether a plain-English question should map to an open `PIQ` (with explicit placeholder `FIXED`/`CHECK`) or to an undecided `?` `LINK`.
  5. **Default `LINK` endpoints and `READING` author:** claims without an action colon emit `(source, v:state, claim)` with `DEF NOT_WRITTEN` (avoiding invented NLP subject/object splits), and `READING` defaults `who` to `desk` (`--who`).
  6. **`!` without `r = ...`:** currently refused per invariant 4; whether `!` should ever carry a default confidence.

### Update — 2026-12-29: OpenGoat bridge sidecar, honest skeleton (integration prep)

* **[P]** Added `pdl/bridge.py` and CLI `python3 -m pdl og-validate FILE [--kind auto|row|handin|board|mine] [--claims FILE] [--verdicts FILE] [--passed-only] [--format text|json|problem+json]`. It reads saved rd dumps only (OpenGoat is in its deep-research pause; no live `og` was run), maps them to PDL, and runs the produced document through the unchanged strict parser and form gate. Non-blocking; nothing in the fleet is changed.
* **[P]** The saved dumps carry no confidence, no sign-deciding field, and only a relation word, not a verb synset. The bridge therefore emits undecided `?` statements only: compact `? A B ;` for the hand-in endpoints, a `?` `(paper, v:state, claim)` LINK with the `[P] source_quote` witness when a paper id and verbatim span quote exist, and a `READING [R]` of the hand-in. No signed LINK is emitted, and no sign, magnitude or verb synset is invented. Hub rows become PIQ candidates kept in the report, written only if the caller supplies FIXED, SEEMS and CHECK (flagged caller-supplied).
* **[P]** Saved rd dumps, 2026-12-29: of 274 passed hand-ins (`live/passed-claims.json` joined to `mine-all.txt`), 271 map to a valid compact `? A B` (116 also get the `[P]` witness LINK), all 274 are flagged, 0 gate errors, 0 signed. `mine-all.txt` alone maps nothing (274 `hand-in-body-missing`: it lists ids and verdicts only). 36 `kids/` rows, 9 `show-*.json` rows and 3015 board tasks stay PIQ candidates, unmapped, because FIXED, SEEMS and CHECK are not in the dump. Main flags: magnitude-missing 271, verb-synset-open 271, sign-rule-open 268, witness-quote-missing 127, witness-paper-missing 28.
* **[P]** Tests: 80 existing (48 strict + 32 plain) plus 14 new bridge tests = 94/94. All 7 tracked `.pdl` files validate with 0 errors and round-trip byte-identically. The 130-case negative battery still rejects 130/130 with 0 crashes. Strict parser, gate and `docs/PDL-v0.md` section 4 are unchanged.
* **[R]** Open for Steven: (1) verb and synset per og relation word; (2) sign for a passed reading (`stated` → `+`; `not_stated` → `−` scoped to the paper, or `?`; `stated_differently`); (3) magnitude for a passed hand-in; (4) whether the `[P]` quote may sit on the `(paper, v:state, claim)` LINK or must attach to (A, verb, B); (5) FIXED, SEEMS and CHECK for a row's PIQ, and whether the row's `accept` rule can be its CHECK; (6) mapping of counter and whole-paper hand-ins. The signed-LINK upgrade waits on these.
* Caveats: form gate, not meaning (round 14); PDL v0.4.1 is a draft; saved dumps, not the live fleet.


## D-014 — 2026-12-29: the OCB intake (`ocb/`) graduated into kbl, with the two-tier gate on raw reader agreement

Status: **recorded 2026-12-29 on Steven's word (chat, 2026-12-29, t2696u and t2697u).** Created with AI assistance. Public file; no private details, and no OpenGoat fleet data.

### Steven's words

**[A]** Steven, 2026-12-29 (t2695u), on the first hurdle:
> I feel like we should have a two tier system for that. As the first hurdle raw reader agreement percentage, if that hurdle isn't passed, the paper most likely is more involved then a simple statement of facts. That paper would, imo, then better fit into an "investigate" phase, where the agreement is reset and new readers try to get to the bottom of the unclear agreement, potentially finding new links, or maybe an incomplete chain in the paper, that was the cause for the disagreement.

**[A]** Steven, 2026-12-29 (t2696u), on investigate scoping:
> I think a two part strategy is useful here. The first part, "What should the investigation target?" feels like something the inhouse agents should decide, then post a new investigation task for that paper/claim. Often times the papers contain more then one claim, so taking a holistic view should be more native to actually finding out what should be investigated.
> Once the scoping is done, new PIQ(s) are generated which can then be handed out as new tasks.

**[A]** Steven, 2026-12-29 (t2697u), on the gate and on the other recommendations:
> For 4: My intent was >5/6 to pass, since otherwise -1/3 as error can land exactly on 0.5
>
> The others I fully agree with :)
> I expect we'll have to invest more time into it once it's actually running something. But until then, your recommendations are solid and can be commited :)

### What was decided

* **Magnitude = RAW reader agreement** = agree / readers. The hub's weighted score stays the hub's business; the hub `verdict` is kept unchanged.
* **Strict gate: `6*agree > 5*total`**, agreement strictly greater than 5/6. Rationale (t2697u): at exactly 5/6, a maximal reader error of −1/3 lands exactly on the 0.5 axis (5/6 − 2/6 = 1/2), which is ambiguous; strict > 5/6 keeps that worst case off the axis. 0.8334 is kept only as a human-readable display floor, never as the gate.
* **Two tiers:** `settled` when the hurdle is cleared; `investigate` when counts are known and it is not cleared; `unknown` (needs data) when counts are NULL.
* **Investigate scoping:** the in-house agents decide the investigation target by a holistic view of the whole paper and post a new investigation task; scoping generates one or more new PIQs handed out as new tasks. An investigate item's resolution is new PIQ task(s), not an automatic re-vote.
* **PIQ close rule:** a new PIQ runs through the same gate. Resolved by a NEW link or a fixed broken chain → close with `!` carrying a GG self-contained proof. Fresh readers simply converge and it clears → close as a settled `.`. `!` + GG only when a new connection is introduced.
* **Fresh reader:** any reader not in the original round; the reset round assigns new readers; the original round is kept as history and does not vote again.
* **Ranking:** by `current_agreement`; reset rows (NULL current agreement) sit in a "pending re-read" band; first-round agreement is history only.
* **Reader-count unit:** one final verdict per distinct reader; rows whose data cannot separate readers are flagged.
* **Ordinals per Ek:** rd declares reader-agreement magnitude as its only ordinal for now; difficulty, cost and reuse stay candidates, added lazily per real use-case.
* **Rows with no stated value:** the 6 rows are kept, flagged "no stated value", counted in coverage and left out of sign math.
* **Verbs:** query by relation word now; `verb_synset` becomes an optional index only after the verb senses are signed off; ask words are their own relation class, not verbs.
* **Path rules:** default 2 hops; stated links only; synthesis candidates from settled links only (investigate links are provisional); directional from the verb by default, symmetric reading as a view; deduplicate by triple.
* **Intake:** the PoC graduates into kbl as the real OCB intake, with an idempotent upsert seeder that does not rebuild the store and preserves investigation results and `current_agreement` across reseeds.

### What was built

* **[P]** `ocb/`: `seed.py` (idempotent upsert; `--dumps`, `--db`, `--timelines`, `--layer`), `queries.sql`, `run_queries.py`, CLI `python3 -m ocb seed|queries`, `README.md`, `OCB-QUERY-LANGUAGE.md`, and `tests/test_ocb.py`. Tables: `ocb` (with `status`, `current_agreement`, `no_stated_value`, `reader_unit`, `reader_flag`, relation classes), `ek_ordinals`, `investigations`, `investigation_piqs` (a `!` close must name a GG proof), `reader_rounds`, `ocb_meta`.
* **[P]** Data handling: the repository is public, so the seeder reads saved dumps from an external folder (default `/workspace/og-fleet-share/drafts/rd-synthesis/work/`) and writes `ocb/ocb.db`, which is gitignored. No dump and no populated database is committed; tests use tiny synthetic records. No live `og` call.
* **[P]** Local run on the saved rd dumps, 2026-12-29: 274 rows; status settled 1 (`c72600884d2f`, 4/4), investigate 2 (`b02a0bd764f6`, 9/11; `c0d060561377`, 4/6), unknown 271. In the three saved timelines every verdict matches exactly one submission by timestamp and all readers are distinct, so one-final-verdict-per-distinct-reader leaves those counts unchanged. Synthesis candidates from settled links only: 0, because the one settled row is not_stated.
* `pdl/` gate code and the six-action definitions are unchanged.

### Open steps named, not assumed

1. **[open]** Pull the other 271 reader timelines with live `og show`: blocked by the OpenGoat pause and pending Steven's go. Until then those rows stay `unknown`. {Q-decisions-042}
2. **[open]** Verb-sense sign-off before `verb_synset` becomes an optional index. {Q-decisions-043}
3. **[open]** Refinements expected once the intake is actually running something (Steven, t2697u). {Q-decisions-044}
