# vAPI v0.1: the faithful-transfer layer of KBL (DRAFT)

**Status: v0.1 design draft, 2026-12-11. A declarative spec layer written by Entropy (formerly Moin) for Steven Hrovat. No Lean is added, nothing is minted by this PR, and nothing here is final without Steven's word. Created with AI assistance.**

A vAPI **moves an object between layers by restating it, and adds no bound**. PDL declares the *problem* (`docs/PDL-v0.md`); a vAPI declares the *move* over it. Both are the same kind of declared object: a `;`-terminated statement with `--` comments, quoted evidence and signed claim tags (PDL section 2: **[A]** author's words, **[P]** verifiable source, **[R]** viable reading, **[AI]** raw model output).

Contents: [section 1](#1-what-a-vapi-is) concept · [2](#2-where-the-words-come-from) sources · [3](#3-the-law) the law · [4](#4-types) types · [5](#5-endpoint-schema) schema · [6](#6-state-and-the-only-tools-actually-needed-rule) state and the evidence rule · [7](#7-whats-in-this-layer) files · [8](#8-what-a-vapi-is-not) limits · [9](#9-open-questions-for-steven) open questions · [10](#10-how-to-check) check.

---

## 1. What a vAPI is

**[A] Steven, 2026-12-11 (chat, relayed to this executor; t1484u):** "Now that the systems behave like expected we should supply the needed tools through a vAPI approach."
**[A] Steven, 2026-12-11 (chat, relayed; t1485u):** "Your reading is good! It's basically whenever we need to move any Ek and E0, so any Perelman typed/vII interface."

**[R] The reading this file encodes.** A vAPI is the interface that **moves** one object between two layers, any Ek and the central root E0 (either direction), by **restating** it with **no new bound**. It ties an open step into a shared language without strengthening it. Every endpoint is *typed*: `perelman` (a restatement with an equivalence, section 4.1) or `vii` (a parallel attach of a hyper-layer through a carrier, section 4.2). Every endpoint ports over one *narrow GG channel* (section 3.2).

The picture (Steven's E0 vision, section 2.3): one central root meaning space E0; each hyper-layer Ek attaches to it **in parallel**, each through its own vII-typed vAPI. Moving something from one Ek to another is therefore two moves through E0, never a side door.

```
              Ek:pnp ──vAPI──┐
              Ek:rd  ──vAPI──┤
              Ek:grh ──vAPI──┼──►  E0  (one central root)   [each spoke: narrow GG channel, no new bound]
              Ek:…   ──vAPI──┘
```

## 2. Where the words come from

Nothing below is new mathematics. Quotes are verbatim and the checker (section 10) re-reads the ones inside the repos listed.

### 2.1 The Perelman-typed interface (the first reference case)
**[P]** gravity `docs/paper/D6/draft/03-part-III-yang-mills.md`, "III.13 O1 as a Perelman-typed interface" (repo `StevenHrovat/gravity`, commit `d0593d0`), and `docs/mass-gap/formal/ProofPhase/API/Perelman.lean`. Shape (Lean `structure Ledger`): a quantity `W : ℕ → ℝ` that is monotone and bounded above (`Wmax`), and a fixed quantum `q > 0` with `quantum : ∀ k, ¬ holds k → W k + q ≤ W (k + 1)`, so `W` rises by `q` at every failing step. Typed for the Yang-Mills box the steps are the lattice levels. Result: an instance gives O1, O1 gives an instance (`W` a counter), "so the interface is exactly O1 (`interface_iff`)", and "Like III.12, it is a restatement and proves no new bound." The D6 paper's own care note: the count runs on a quantity other than Perelman's W-entropy (A.1c); the analogy is to the counting argument, not to the entropy formula. **No instance of the interface for Yang-Mills is supplied** (III.13d, open).

### 2.2 The Masullo port (the second reference case)
**[P]** `StevenHrovat/im` `arsenal/Arsenal/GRH.lean` (commit `6b37eb2`), the Mathlib-only module that restates the open step of Masullo's route at the zeros: `masullo_gap_iff_grh` ("the gap at every width is equivalent to GRH"). It was offered as a port to the open formalization as `mccorvie/riemann-masullo#7519` (state **open**, not merged, fetched 2026-12-11), whose own description says: "This file adds no mathematics the project lacks. What it adds is the same facts in a Mathlib-only shape that DMP tooling reads." The worked example is `endpoints/masullo-grh-port.vapi`.

### 2.3 E0, vII and the narrow GG channel
* **[A]** (limit `docs/vETM-E0-CLM-design.md`, section 1, Steven's messages t1194u to t1205u, as recorded there): hyper-layers "attach to E0, in parallel, each through a vII-typed vAPI" and "Narrow GG channel specs for every vAPI interface" (t1199u). The same table marks the concrete channel format **[I]**: "Typed, sealed messages with exact fields, digest and TTL, checked at the sender and at the receiving gate".
* **[A]** (same table, t1200u): "GG = 'the content part of any external IM, so the thing that survived rotation (in binary just dropping the leading 0), so complex multiplication with another part'".
* **vII.** The same design file says: "Steven's text defines no vII (first report, glossary)"; limit `docs/vII-definition-v1.md` records Steven (2026-12-10): "That rotation is also the core of the vIIs for limit!" with a step read as multiplication by `r·e^{iφ}` and "The phase is ultimately linked to one Label, which may be filled with anything a vBox can be." **The wording "abstracted act-carrier with its own act language" used in the drafting brief is not in any file read** (the closest sourced words are D6's vocabulary row "Act carrier: passes an act without loss" and Steven's comment 21 on DMP PR #25 (2026-10-28T18:18:03Z, copied in the council repo `round1/pr25-comments.md`): "Just using Photons as an act carrier was probably right, since Gluons seems like IM packets."). This spec therefore types `vii` only by what is sourced (section 4.2) and lists the rest as open (section 9, Q3).

### 2.4 What KBL already said about "vAPI" (and the tension to settle)
`docs/CHARTER.md` section 4: **[S]** D6 glossary, "vAPI: a vibe API: a card asserting its circle's closure as the next step", "a card with one open slot, `R136a1`; refuted by one failing step", and Steven in `StevenHrovat/dmp` discussion #26: "This Type native vAPI approach IS the BLANK Approach! It should also be the default assumption, where a box-like O1 is needed!" Also `harness/rules/hunt.md` and `layers/pnp/DESK.md` still say "vAPI: NO definition exists (open KBL design item O1, waiting on Steven)".
**[R] How the two readings fit (for Steven to confirm):** the **card** (one claim, one named open slot, i.e. the O1 / PIQ) is the *object* a vAPI moves; the **move** is the typed, bound-preserving restatement. The Masullo card is a worked case of both: IM proves the card circular (`masullo_gap_iff_grh`) and the port moves it faithfully, circularity included. This PR does **not** edit hunt.md, DESK.md or CHARTER; they should change only once Steven confirms the reading.
**Expansion of the letters.** The D6 glossary says "vibe API". The phrase "virtual API" used in the drafting brief is in no source read; this file writes "vAPI" and expands nothing.

## 3. The law

### 3.1 No new bound
**LAW (every endpoint must preserve it):** the move introduces **no new bound**. The transfer is a faithful restatement only: what could be derived on one side is exactly what could be derived on the other, no stronger, no weaker, and every bound that appears on the target side is one that the source side already carried.
The checkable form for a `perelman` endpoint is an equivalence of the two statements (as `interface_iff`, `masullo_gap_iff_grh`, `O1_iff_root`). An endpoint with no such witness has not shown the law and cannot be `perelman`-typed.

### 3.2 The narrow GG channel
Every endpoint declares **one** channel it ports over, as a closed field list. **[R]** Entropy's v0.1 reading of Steven's t1199u/t1200u words: a channel names exactly the content that crosses (fields with types), says what framing is dropped at the sender, and says whether the "complex multiplication with another part" clause applies (it applies to numeric rotation-carrying parts; for a plain Lean statement it is `n/a`, and the endpoint says so rather than pretending). GG's own spec is not in the files read and its letters are never expanded (PDL section 9.2, 9.9); the field lists in this layer are Entropy's, not Steven's.

### 3.3 Church–Turing: no new power
By Church–Turing, layering adds no computational power. **A vAPI's value is faithful restatement and transfer.** It does not decide anything, does not breach any undecidability wall, and does not supply an instance of any open step: an endpoint that ports an O1 leaves it exactly as open as it was (III.13c: "the interface supplies no instance"; III.13d: an instance is open).

## 4. Types

### 4.1 `perelman` (restatement)
**[P] precedent:** section 2.1. An endpoint is Perelman-typed when it carries a **witness of equivalence** between the source statement `S` and its target-layer restatement `T` (`S ↔ T`, or an equivalence of the same strength such as a bijection or left inverse), proved in a checker (Lean) or, for v0.1, named as the theorem to be proved. The ledger shape (a monotone bounded `W` gaining a quantum `q` per failing step) is the *counting form* of the same idea when the object is an open step with a step structure; an endpoint may declare it in `PRESERVES`, and must if its object is a box-like O1. Not every restatement needs a ledger; the equivalence is the invariant.

### 4.2 `vii` (parallel attach)
**[R]** A hyper-layer Ek attaches to E0 through a carrier that moves one *label-bound content item* per step, in the sense of the sourced rotation reading (section 2.3: a step is multiplication by `r·e^{iφ}`; the phase (turn) is lossless transport and carries the label, the modulus `r ≤ 1` is the only thing that can shrink). A `vii` endpoint declares: the Ek it attaches, the item type the carrier moves, and the narrow channel. Its no-new-bound law reads: **the modulus may only shrink, never grow**, so the attach cannot make the transferred claim more certain than the source (PDL's magnitude bound `|s| ≤ 1` is the same discipline). The Lean pin for the step algebra exists (`DmpBridge.lean`: `stepC`, `route_norm`, `route_norm_le_one`); **what a vII names (P7) is still undecided** (`lean/toolkit/README.md`, row "vII step, route, phase and decay"). Hence the only `vii` endpoint in v0.1 is parked.

## 5. Endpoint schema

An endpoint is one statement, written in PDL's style (keywords upper-case, `--` comments, `;` terminator, evidence in the shape of a PDL `WITNESS`). The grammar extends PDL v0.4.1 section 4.3 (the nonterminals `tag`, `source`, `span`, `lname`, `token`, `hex`, `string`, `path` are PDL's):

```ebnf
vapi     = "VAPI" aid ":" vtype
           "FROM" lref "TO" lref
           "MOVES" string
           "CHANNEL" string
           "BOUND" "none_added" string
           { "FAITHFUL" evidence }
           { "NEED"     evidence }
           { "SEE"      evidence }
           [ "IMPL" [ "REPO" lname ] "COMMIT" hex path { path } ]
           "STATE" ( "open" | "minted" )
           [ "NOTE" string ] ";" ;
aid      = "vapi:" token ;
vtype    = "perelman" | "vii" ;
lref     = "E0" | "ek:" lname ;                     (* the direction of the move is FROM -> TO; one side is E0 *)
evidence = "[" tag "]" ekind src [ span ] string ;  (* the PDL witness shape, with the repo named *)
src      = [ "REPO" lname ] "COMMIT" hex path       (* repo defaults to kbl *)
         | "URL" string                             (* not checkable offline *)
         | "BOX" path ;                             (* box-local, in no repo: honest label, never a proof *)
ekind    = "check" | "author_words" | "og_row" | "session_log" | "session_log_friction"
         | "precedent" | "review" | token ;
```

| Field | Meaning |
|---|---|
| `VAPI vapi:<name> : <type>` | id and type (`perelman` or `vii`) |
| `FROM` / `TO` | source layer and target layer: **E0** or **`ek:<layer>`**; one of them is E0 (star topology, section 1) |
| `MOVES` | the object being moved: a PIQ, a card, a LINK, or a Lean statement, named exactly |
| `CHANNEL` | the one narrow GG channel it ports over: `gg:<name> (field: type, …); drops: …; compose: n/a | complex-mult of …` |
| `BOUND none_added` | the no-new-bound invariant, **stated for this endpoint** in one sentence (what bound it would be wrong to add) |
| `FAITHFUL` | witness(es) of the restatement (the equivalence), verbatim, with source |
| `NEED` | **quoted evidence of need**: an og row line or a session-log line where work stalled or a tool was missing, verbatim, with source (rule in section 6) |
| `SEE` | related quotes that are **not** evidence of need (context, counter-evidence); never counted |
| `IMPL` | the existing artefact (commit + path) that would be the minted implementation |
| `STATE` | `open` or `minted` (section 6) |
| `NOTE` | caveats, strength of the evidence, open fit questions |

## 6. State and the "only tools actually needed" rule

**[A] Steven, 2026-12-10 22:46 CET** (`lean/toolkit/README.md` section 2d): "Please make sure we always deliver the tools that are needed not just those thought are needed". **[R]** The council reads this as: every toolkit brick is tied to quoted evidence (an og row statement or a session-log line where work stalled for lack of it), and untied bricks are parked.

* **`minted`** = at least one `NEED` with tag **[A]** or **[P]** (verbatim, source named) **and** an `IMPL` that exists. *Minted* means "the typed move exists and has a tied reason to exist"; it does not mean a hub accepted it.
* **`open`** = declared, not minted. With no `NEED` it is **parked** (kept, not deleted, nothing built for it). With a `NEED` but a weak or contested fit it is *ready, awaiting a decision*; the `NOTE` says why.
* The **strength** of a `NEED` is written in its `ekind`: `og_row` / `session_log` (work stalled), `session_log_friction` (a failed first compile or similar, work went on), `author_words` (Steven asked for it), `precedent` (an existing reference artefact; used only for the worked example and flagged as such). A reader decides whether friction or an ask is enough; the layer does not hide which it is.
* Nothing is invented: where no real quote exists the endpoint says so and stays parked.

## 7. What's in this layer

| Path | What |
|---|---|
| `vapi/README.md` | this spec |
| `vapi/INDEX.md` | the 11 endpoints, state and evidence in one table |
| `vapi/endpoints/masullo-grh-port.vapi` | **the worked reference example**: the Masullo GRH gap ported to Mathlib's language (Perelman-typed), every field filled |
| `vapi/endpoints/lean-toolkit.vapi` | the parked `lean/toolkit/` bricks re-declared as endpoints (10 more) |
| `vapi/check.py` | the form gate (Python standard library): fields, state rules, and each quote re-read at its commit |

## 8. What a vAPI is not

* **Not a new proof or bound.** It adds no mathematics (section 3.3). The bricks in `lean/toolkit/` are unchanged by this PR.
* **Not a gate on meaning.** The checker (like PDL's gate, PDL section 4.4) checks form and bytes: that fields exist, that a quote is really at its cited place. It does **not** check that an equivalence is the *right* equivalence, that a channel is well chosen, or that a quote means what the endpoint says it means. PDL's own known limit applies (README: "a well-formed link can still be false").
* **Not minted by this PR.** `STATE minted` records that an artefact exists and has a tied reason; nothing is built, sent to OpenGoat, or posted.
* **Not an og action.** Nothing in this layer runs `og`.

## 9. Open questions for Steven

1. **Q1 — what is the target layer for a Lean/Mathlib port?** The Masullo port moves a statement into "Mathlib's language so the checker can see it". E0 in PDL is the pinned OEWN meaning layer. v0.1 writes `TO E0` and reads E0 here as the shared checker vocabulary (Lean + the pinned Mathlib). Is Lean/Mathlib part of the root E0, or should it be an Ek of its own (`ek:lean`) with a two-move route through E0?
2. **Q2 — "vAPI" letters and the card reading.** D6 reads vAPI as a "vibe API", a card with one open slot; the drafting brief calls it a "virtual API", the faithful-transfer vehicle. Section 2.4 proposes the card is the moved *object* and the typed restatement is the *move*. Confirm, or correct.
3. **Q3 — what a vII is.** `vii` is typed only by sourced words (section 4.2). The "act-carrier with its own act language" wording is not in a file read. Is the `vii` type above acceptable for v0.1, or should the single parked `vii` endpoint stay parked until P7 is decided?
4. **Q4 — GG channel fields.** The channel format is Entropy's reading (section 3.2). GG's own spec is not in the files read.
5. **Q5 — how strong must a `NEED` be to mint?** The v0.1 rule (section 6) accepts a verbatim [A]/[P] quote of any listed kind and flags its strength. Two endpoints (`block-lookup`, `pair-index`) are minted on a *friction* quote (a failed first compile, then success), and the Masullo example on a *precedent*. Steven's rule is about stalls, so he may want these two to be `open` instead.
6. **Q6 — layers not yet in KBL.** The Masullo endpoint names `ek:grh`, which has no `layers/grh/ek.pdl` yet; v0.1 only names it and the checker warns.
7. **Q7 — ownership.** The council keeps this layer alongside PDL (as Steven's t1485u reading implies). Nothing is wired into the harness routine by this PR.

## 10. How to check

```sh
python3 vapi/check.py                                   # form gate; quotes re-read from this repo at their commits
python3 vapi/check.py --root council=/path/to/council --root im=/path/to/im --root gravity=/path/to/gravity --root limit=/path/to/limit
```
Quotes whose repo is not given are reported `unverified`, never `ok`. `URL` and `BOX` sources are always `unverified`. Exit code 1 on any failed rule or any quote that is not found.
