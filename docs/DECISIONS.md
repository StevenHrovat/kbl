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

1. A routine change, which is outside direction (DESK-TEMPLATE section 7: changes to routines are Steven's or Moin/Entropy's): add to council `opengoat/ROUTINE.md` the line that each session reads `layers/<desk>/DESK.md` first and updates its state block in its last commit.
2. One tidy pass per desk, run by that desk's next session as its own section 6 describes. Each pass sets "Last desk tidy" to its session id and the count back to 0.
3. A quiet moment with no desk lock live. Then `harness/odp mint --write` writes `mint-1` as `harness/SETUP-MINTED.json`. That is the step forward, and it is reversible: the file is removed with git.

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

* **[open]** Whether Steven's own words ([A], turn ids) count as a source for GROUND; today HOWTO and decision entries grounded only in his words mint as SHAPE.
* **[open]** Ledger items have no stable id, so a reworded open item reads as RESOLVE + WITNESS.
* **[open]** A `.lean` draft counts as SHAPE whether or not it compiles.
* **[open]** Steps recorded only in session logs or council `STATE.md` do not mint by design; such a step must land in a knowledge file to count.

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

1. **[open]** A formal definition of ODO (the ordinality of the ODP) as an object that can be stated in Lean.
2. **[open]/[Lean]** The derivation of the general principle: "every DMP-complete system inherits reflection positivity from the inherent ordinality of the ODP", including which sense of "DMP-complete" is meant.
3. **[open]** Whether layer C of L-clb-036 ("reflection positivity at the DB") is the reflection positivity t1668u names. Layer C stays as it is.
4. **[open]** MW0's actual definition, and the wiring of the x0-layers to it: in Steven's words (t1669, relayed), "one of the main hard parts to properly connect through IM and GG". Also open: how MW0 relates to the DMP `04-im.md` "MW0" label, and what happens to the name and pin in `e0/` once the relocation is carried out.
5. **E1's two through-lines: named by Steven, not established by a source in this repo.** The only through-line statement on file is Steven's own lead, t1461u (council `opengoat/steven-readings.md`, recorded there as "speculative — to check"): "Maybe urination on one end and CO2 and burping on the other end are the two through lines that meet at DNA replication and maintain the balance? One through blood the other through the lymphatic system". The rd hunt file's lead-status table (`layers/rd/hunt-hd-aspirin-chlorate.md` line 73) records: "**lymph half sourced-for** (glymphatic DTI-ALPS lower in HTT carriers, two independent groups L72, L74; L73 = reflection of L72); **join at DNA replication: searched, not found**". The blood CO2 lead (t1460u, same table line 72): "blood CO2 in HD: **searched, not found**". `layers/rd/hd-efflux-paths-fleet-draft.md` line 27: "The "two through-lines meet at DNA replication" part stays **[A]**-only and untested: no source joins urea or glymphatic flow to DNA replication or CDKN1A (hunt log L67-L76)." Neither the HD paper (`layers/rd/papers/HD-CDKN1A-APPROACH.md`) nor L111-L117 mention the two through-lines. Reading t1668u's "already established" as "established as Steven's lead" and not as "established by a published source" is **[R]**. As a literature result, E1 stays **[open]**. As Steven's design placement in the stack, it is **[A]**.
6. **[open]** Which through-line runs through blood and which through lymph. t1461u says "One through blood the other through the lymphatic system" without assigning them.
7. **[open]** "DMP.YM" appears only outside this repo, in StevenHrovat/gravity `docs/mass-gap/weak-coupling/PREP.md` (e.g. line 1326, quoted there as the owner: "a subset of DMP.YM"); no file read defines it.

## D-007 — 2026-12-12: full-autonomy mode

* **[R]** Full-autonomy mode. The bounded eager fleet-assist push ended at 23:59 UTC 2026-12-11 as Steven set (t1612). The standing 10-minute council OpenGoat proof session is now the sole loop; the desks run themselves — take/prove/hand-in/verify/tidy/self-mint — keeping their own books in the repo, with Steven reached only for a decision only he can make, a blocker only he can clear, or a real milestone. Target: build the systems up to a clean self-remint under autonomy.
* **[P]** Check at 00:04 UTC 2026-12-12: the eager fleet-assist routine was still **enabled**, every 5 minutes. Its last recorded run started at 00:53:51 CET (23:53:51 UTC), before the 23:59:59Z bound, and that run was still listed as running. No new eager-labeled session folder appeared after the bound through 00:04 UTC. The routine itself was not paused or edited by this handover.
