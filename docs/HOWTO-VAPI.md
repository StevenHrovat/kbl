# vAPIs: how to move one object across a door without making it stronger

Status: **draft, 2026-12-11, for Steven's review.** Created with AI assistance. One self-contained how-to in a series of five (section 8). Read [HOWTO-ROOT-CHAIN.md](HOWTO-ROOT-CHAIN.md) first: a vAPI is what crosses a layer's door on that chain.

**Tags used here** (PDL section 2): **[A]** Steven's own words, verbatim, with source; **[P]** a paper-like, checkable source; **[R]** a reading, not yet confirmed; **[AI]** raw model output. **[S]** legacy tag of older files (Steven's words, or text in his paper drafts; quoted or closely paraphrased); kept with its source.

> **Decided by Steven, 2026-12-11 (section 2): the letters stay unexpanded and the two meanings stay named apart.** This file presents both, with sources, and does **not** merge them or pick one as canonical.
>
> **History, superseded in part by Steven, t1688u (2026-12-12 05:57 CET; [DECISIONS.md](DECISIONS.md) D-011):** the "letters stay unexpanded" part is updated. **[A]** "vAPI has two viable readings at this point: virtual Application Programming Interface and virtual Axis Product Interface!" Neither expansion is chosen. The part "the two meanings stay named apart" is not changed by t1688u; whether the two meanings should ever be joined stays open (Q-vapi-001).

## 0. Words you need (short glossary)
* **vAPI**: two sourced readings, see section 2. Common ground of both: one named thing that crosses between layers and is refutable, never an axiom.
* **vAPI, Steven's definition, 2026-12-12** **[A]** (t1685u, 05:45 CET; [DECISIONS.md](DECISIONS.md) D-010): "This is just a catch-all term for any DMP-COMPLETE vBox that has a vII/Perelman typed interface. That extensible interface is a vAPI. So just a programming term for a viable O1, Plug and Play, slot." And: "As such every Box has at least one vAPI, but multiple vAPIs can connect to one box." Also: "Lean is just a kernel vAPI and Mathlibs are just extensions with native support that CAN be bundled but don't have to." Context: the 2026-12-11 decision above (letters unexpanded, the two meanings named apart) is kept; t1685u does not say the two meanings are joined, so that question stays open (Q-vapi-001, section 6). **[R]** The wording "vII/Perelman typed interface" matches t1485u ("any Perelman typed/vII interface").
* **vAPI, the letters, Steven, 2026-12-12** **[A]** (t1688u, 05:57 CET; D-011): "vAPI has two viable readings at this point: virtual Application Programming Interface and virtual Axis Product Interface!" And: "Ties in neatly with RSA as well :)" Neither expansion is chosen. The 2026-12-11 note above ("letters stay unexpanded") is kept as history, superseded in part by t1688u. **[R] only:** how the two expansions relate to the two meanings (section 2), and how the "Axis" relates to RSA (t1686u, "Radial Symmetry Axis").
* **Card**: **[S]** D6 glossary line 35: "one problem, one named open step" (Lean: `API.Problem`: input, open slot, conclusion, proof).
* **`R136a1`**: **[S]** D6 glossary line 30: "`R136a1`, a named hypothesis, never an axiom".
* **E0 / Ek / GG door**: see [HOWTO-ROOT-CHAIN.md](HOWTO-ROOT-CHAIN.md).
* **Perelman-typed**: a restatement that carries a witness of equivalence (section 3).

## 1. What it is, in Steven's words
* **[A]** StevenHrovat/dmp discussion #26, comment 48, 2026-11-28T14:38:15Z: "Try to define the GG and MW types, those are native!"
* **[A]** same, comment 49, 14:39:54Z: "This Type native vAPI approach IS the BLANK Approach! It should also be the default assumption, where a box-like O1 is needed!"
* **[S]** Steven, 2026-12-10 21:25 CET (`lean/toolkit/README.md` section 2b): "Yes, that's what I meant :) This is the vAPI and SU(5) typed vIIs with rotation".
* **[A]** chat, 2026-12-11, t1484u (`vapi/README.md` line 13, branch `moin/vapi-v0.1`, `0ada104`): "Now that the systems behave like expected we should supply the needed tools through a vAPI approach."
* **[A]** chat, 2026-12-11, t1485u (same file, line 14): "Your reading is good! It's basically whenever we need to move any Ek and E0, so any Perelman typed/vII interface."
* **[S]** limit `docs/vETM-E0-CLM-design.md` lines 28-30 and 47 (t1199u, t1205u, relayed): hyper-layers attach "through a vII typed vAPI to the central meta-embedding"; "Narrow GG channel specs for every vAPI interface".

## 2. The two readings, named apart (decided 2026-12-11)

**Decision [A]** Steven, chat, 2026-12-11 (relayed to this executor): "Leave the letters unexpanded; keep the two meanings named apart." So: "vAPI" is **not** expanded (in particular **not** to "virtual API"), and the two sourced meanings are kept apart, not merged: **(a) vAPI-as-card**, the D6 glossary / CHARTER §4 "vibe API", a card with one open slot (`R136a1`), refuted by one failing step (2a); **(b) vAPI-as-move**, the MOI-98 faithful-transfer vehicle between any Ek and E0 under the no-new-bound law (2b). When you write "vAPI", say which one you mean.

### 2a. Reading 1, D6: "vibe API", a card with one open slot
* **[S]** gravity D6 glossary, `docs/paper/D6/draft/01-part-I-dmp.md` line 37 (`e887d8b`): "vAPI | a vibe API: a card asserting its circle's closure as the next step | the assertion of c (R.12p) | a card with one open slot, `R136a1`; refuted by one failing step".
* **[S]** D6 `00-abstract-introduction.md` lines 189-192: "The first author reads the assertion of c as "vibe APIs", vAPIs: each claims that the closure of its circle is the next thing to happen, and its refutation is defined by its negative **[reading]** (R.12p). Exactly, a card states one claim with one open slot, a named hypothesis `R136a1`, never an axiom (II.5, II.6.2); its box checks the claim at every step, viability, and carries it to every scale, universality; and one failing step refutes it (II.4.1, `refuted_by_tick`) **[Lean]**."
* **[S]** D6 `READINGS.md` line 1379: "vAPI names a card; asserting closure is assuming it until a box checks it (R.12f)."
* Where KBL adopted it: `docs/CHARTER.md` section 4 (quotes above) and `docs/BLANK-METHOD.md` glossary ("The vAPI is the vehicle (a card with one open slot); BLANK is the reasoning the card carries", [R]).
* Implemented once as code (limit `code/dmp_layered/gg.py`, `VAPICard`): "one claim, one named open slot (the hypothesis it rests on but cannot check), and a check run on every message it emits; one failing check refutes the card" (the docstring marks this "OUR interpretation").

### 2b. Reading 2, MOI-98 (this week): the faithful-transfer vehicle, no new bound
* **[R]** `vapi/README.md` section 1 (branch `moin/vapi-v0.1`, `0ada104`, written by Entropy): "A vAPI is the interface that **moves** one object between two layers, any Ek and the central root E0 (either direction), by **restating** it with **no new bound**." Every endpoint is typed `perelman` or `vii` and ports over one narrow GG channel.
* **[R]** The law, same file 3.1: "the move introduces **no new bound**. The transfer is a faithful restatement only: what could be derived on one side is exactly what could be derived on the other, no stronger, no weaker".
* **[P]** The precedent it is modelled on, gravity D6 `03-part-III-yang-mills.md` III.13 "O1 as a Perelman-typed interface": "so the interface is exactly O1 (`interface_iff`)" and "Like III.12, it is a restatement and proves no new bound." (Lean `ProofPhase/API/Perelman.lean`.) Also: "the interface supplies no instance" (III.13c).
* The letters: the MOI-98 drafting brief (and this task's brief) say "virtual API". **That expansion is in no source file read** (`vapi/README.md` line 45 says so too). Steven's t1485u words above ("whenever we need to move any Ek and E0") are what this reading rests on.

### 2c. What KBL files say right now (they disagree with each other)
* `harness/rules/hunt.md` line 7 and `layers/pnp/DESK.md` line 25 (main) said, until 2026-12-11: "vAPI: NO definition exists (open KBL design item O1, waiting on Steven)". They now point here and state that the two meanings are named apart.
* `docs/CHARTER.md` section 7, O1: "What "MCP/vAPI" means for KBL (Steven)."
* `vapi/README.md` 9, Q2 (branch, not merged): "D6 reads vAPI as a "vibe API", a card with one open slot; the drafting brief calls it a "virtual API", the faithful-transfer vehicle."

### 2d. A reconciliation, offered as [R] only
**[R]** (the same as `vapi/README.md` 2.4; a reading only, **not** canonical, and not adopted by Steven's 2026-12-11 decision, which keeps the meanings apart): the **card** (one claim, one named open slot: the O1 / PIQ) is the *object*; the **move** (a typed restatement that adds no bound) is the *vehicle*. On this reading "vibe API" names what is carried and the faithful-transfer law names how it is carried, and the two do not compete. The D6 card "asserts closure", but "asserting closure is assuming it until a box checks it" (READINGS 1379), so asserting is not bounding: the slot stays open across the move. The three choices put to Steven were: (1) keep "vibe API" and adopt this reading; (2) expand as "virtual API"; (3) leave the letters unexpanded and keep both meanings named apart. **Steven chose (3)** (decision above). This reading stays recorded as [R] only.

## 3. How it works (the v0.1 draft procedure, [R] unless marked)
1. **Name the object.** One card, PIQ, LINK or Lean statement, named exactly (`MOVES`).
2. **Name the two ends.** `FROM` and `TO`; one of them is E0 (root chain: no side door).
3. **Name the one channel.** What crosses, as a closed field list, and what is dropped at the sender (`CHANNEL`). The field format is Entropy's. (Corrected forward, council run-0451: GG's own envelope-level fields are now sourced, see section 6 item 5; the closed field list inside the payload stays Entropy's, item 9.)
4. **State the bound you are NOT adding** in one sentence (`BOUND none_added`).
5. **Show faithfulness.** For `perelman`: a verbatim equivalence `S ↔ T` (as `interface_iff`, `masullo_gap_iff_grh`). No witness, no `perelman` type.
6. **Show need.** A verbatim og row or session-log line where work stalled, or Steven's ask (`NEED`). [A] Steven, 2026-12-10 22:46 CET (`lean/toolkit/README.md` 2d): "Please make sure we always deliver the tools that are needed not just those thought are needed". No need, then the endpoint is **parked**.
7. **Run the form gate:** `python3 vapi/check.py` (branch). It checks form and that each quote is really at its place; it does **not** check meaning.

What a vAPI never does (vapi README 3.3, 8): decide anything, supply an instance of an open step, or add a bound. An O1 ported is exactly as open as before.

## 4. Worked example, short: the Masullo GRH gap (`vapi/endpoints/masullo-grh-port.vapi`, branch)
* **Object.** The one open step of Masullo's route to GRH, "the gap at every width", as a card with one named open step.
* **Move.** `VAPI vapi:masullo-grh-port : perelman FROM ek:grh TO E0`.
* **Channel.** Coefficients `a`, continuation `f`, width `α`, the statement `∀ α : ℝ, 0 < α → Gap f α`; drops the trace-formula machinery and the draft's prose.
* **Bound not added.** "no zero-free region, no width bound and no rate is added".
* **Faithful.** **[P]** im `arsenal/Arsenal/GRH.lean` (`6b37eb2`) lines 257-258: `theorem masullo_gap_iff_grh ... : (∀ α : ℝ, 0 < α → Gap f α) ↔ SeriesGRH a`. So the card is circular, and the port keeps it circular: it moves the claim, it does not prove it.
* **Need.** Only a *precedent* (the port exists and was offered as `mccorvie/riemann-masullo#7519`, open, not merged). The endpoint's own NOTE says: if minting requires a stall, this example is `open`.

## 5. Honesty flags
* Reading 2 (no-new-bound) is a council draft on an **unmerged branch**; Steven's [A] support is t1485u, a "Your reading is good!" to a reading, not a definition in his words.
* Reading 1 is Steven's paper draft (D6), where the vAPI row is itself marked **[reading]** (R.12p).
* The two desk files that said "vAPI: NO definition exists" now point here (2026-12-11); they do not claim one definition exists.
* The "SU(5) typed vIIs with rotation" sentence is a glossary reading only; nothing about SU(5) typing is formalized.
* `vapi/check.py` checks bytes and form, not that an equivalence is the right one.

## 6. Open / not yet grounded
1. **Closed 2026-12-11 (Steven):** letters unexpanded, the two meanings named apart (section 2). Still open: whether the two meanings should ever be joined (the 2d reading stays [R]). **Partly answered by Steven, t1685u (D-010):** vAPI is "a catch-all term for any DMP-COMPLETE vBox that has a vII/Perelman typed interface", "a programming term for a viable O1, Plug and Play, slot" [A]. Whether the two meanings should ever be joined is not said; the 2026-12-11 rule (letters unexpanded, meanings named apart) stands. [open] **Update, Steven, t1688u (D-011):** "vAPI has two viable readings at this point: virtual Application Programming Interface and virtual Axis Product Interface!" [A] Neither chosen; the letters are no longer simply unexpanded. Not a statement that the two meanings are joined; the join stays [open]. {Q-vapi-001}
2. **Whether every vAPI is a card**, or only some (CHARTER O1: "some of them may additionally be a vAPI card"). **Partly answered by Steven, t1685u (D-010):** "every Box has at least one vAPI, but multiple vAPIs can connect to one box" [A]. Whether a vAPI is a card is not addressed ("card" is not used). [open] {Q-vapi-002}
3. **What "MCP/vAPI" means for a retrieval service** (CHARTER 4: "What Steven has not said"). {Q-vapi-003}
4. **The `vii` endpoint type** depends on what a vII names (P7, undecided): see [HOWTO-VII.md](HOWTO-VII.md). **Partly answered only as far as Q-vii-001 is (D-011, t1686u).** [open] {Q-vapi-004}
5. **Closed by a sourced chain, council run-0451 (pnp/2026-12-13-0452), 2026-12-13: GG channel fields at the envelope level** (previous text: "GG channel fields: GG's own spec is not in any file read." (Q-vapi-005, retired)). The chain, every line opened at the named commit: **[S]** t1200u, relayed in limit `docs/vETM-E0-CLM-design.md` line 46 (4a3c788): GG = "the content part of any external IM". **[A]** the owner, gravity `docs/mass-gap/weak-coupling/PREP.md` line 1178 (e887d8b): "outward IM, or GG in CMOS, needs existence/trust attached to it to be a valid act". **[A]** the owner, 2026-10-29 16:16Z, gravity `docs/existence/existence.tex` lines 610-612 (e887d8b): "I designed a protocol for linking CMOS clusters, I called it GG. ... GG/leptons are always expected to traverse Existence, but only as the information they carry and the certificate, that they are trusted." **[A]** the owner, PREP.md lines 3369-3371: two nodes agreeing on a shared root is "the first thing they MUST do, since it is the universal handshake of existence, after which data/GG, can be transported across the link." **[P]** DMP `04-im.md` (StevenHrovat/dmp 4400cce, status draft): line 56 "From outside, IM reaches Milky Way on **TCP 443**" (so external IM is specified in IM version 0); the envelope table, lines 155-162: kind, message id, sent at, `token` ("the sender's token, exactly as Doppler issued it"), `payload` ("the message itself, encoded as its kind says"), signed by the device key named in the token (line 164); the token says "who the sender is, which role it is enrolled in, which commands it may send and until when" (lines 42-43); the four-step handshake (knock, accept, response, established, lines 171-189) comes before any message frame. **What follows [P], by matching the quoted words:** a GG crossing has GG's own fields as DMP states them: the *content* = the `payload` of an external IM envelope ("the content part of any external IM"; "the information they carry"); the *trust attached* = the envelope's `token` plus the sender's signature ("the certificate, that they are trusted"; "existence/trust attached"); and the *precondition* = the handshake ("the universal handshake of existence, after which data/GG, can be transported"), with kind, message id and sent at as the envelope's remaining fields. So the vapi README `CHANNEL` field format (section 3 above, "Entropy's") now has a sourced outer shape to sit in; it stays Entropy's *inside* the payload. **Not settled here (new item 9):** the per-kind fields inside a GG payload. IM version 0 defines one message kind (`im.heartbeat`), and its own "What is not in IM version 0" lists "the galaxy group (federated Milky Ways)", i.e. traffic between clusters is not built in v0. Echo check: existence.tex 610 and PREP.md 1178 were already quoted by PDL-v0 section 1.1 (not new witnesses); existence.tex 612, PREP.md 3371 and the IM v0 envelope are new to this repo; all lines are one author's (the owner's texts and DMP), which is what the item asks for. Steven can reopen it.
6. **How strong a `NEED` must be to mint** (vapi README Q5): friction and precedent are accepted in v0.1. {Q-vapi-006}
7. **Target layer for a Lean/Mathlib port**: E0 or `ek:lean` (vapi README Q1). **Answered by reframing, Steven, t1685u (D-010):** "Lean is just a kernel vAPI and Mathlibs are just extensions with native support that CAN be bundled but don't have to" [A]. E0 vs `ek:lean` is not picked; how "kernel vAPI" maps onto E0 / Ek is [open] [R]. {Q-vapi-007}
8. **"Type native"** (comment 49) and "the GG and MW types" (comment 48) are not defined in any source read. {Q-vapi-008}
9. **GG payload fields per message kind**: which kinds a GG crossing carries and the fields inside each payload. IM version 0 (dmp `04-im.md`, 4400cce) defines only `im.heartbeat`, and lists "the galaxy group (federated Milky Ways)" under "What is not in IM version 0"; no file read gives the inter-cluster kinds. Split off from item 5 at council run-0451 (pnp/2026-12-13-0452). {Q-vapi-009}

## 7. Tag note
Every quote was opened at the cited commit on 2026-12-11: dmp #26 via the council copy `round2/discussion-26-ordered.md` (fetched read-only 2026-12-10; the discussion was last updated 2026-12-04, so the copy is complete); gravity at `e887d8b`; im at `6b37eb2` as cited by the endpoint (not re-read here); `vapi/` on branch `moin/vapi-v0.1` at `0ada104`, read in a separate clone and not modified.

## 8. The series
* [HOWTO-ROOT-CHAIN.md](HOWTO-ROOT-CHAIN.md): the frame (E0, Ek, one door each).
* **vAPIs** (this file).
* [HOWTO-VII.md](HOWTO-VII.md): vIIs, what a typed interface carries per step.
* [HOWTO-ENDECODE-DB.md](HOWTO-ENDECODE-DB.md): the de/encoder at a DB.
* [HOWTO-VETM.md](HOWTO-VETM.md): (v)ETMs, machines that chain.
* Method: [BLANK-METHOD.md](BLANK-METHOD.md) ("This Type native vAPI approach IS the BLANK Approach!").
