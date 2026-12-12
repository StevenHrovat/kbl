# vIIs: what a typed interface carries, one step at a time

Status: **draft, 2026-12-11, for Steven's review.** Created with AI assistance. One self-contained how-to in a series of five (section 8). Frame: [HOWTO-ROOT-CHAIN.md](HOWTO-ROOT-CHAIN.md). A vII is the *type* of what one layer's door carries; a vAPI ([HOWTO-VAPI.md](HOWTO-VAPI.md)) is the *move* across it.

**Tags used here** (PDL section 2): **[A]** Steven's own words, verbatim, with source; **[P]** a paper-like, checkable source (a Lean statement, a measured result with commit); **[R]** a reading, not yet confirmed; **[AI]** raw model output. **[S]** legacy tag of older files (Steven's words, quoted or closely paraphrased, often relayed); kept with its source.

**Read this first:** Steven has said several true-sounding things about vIIs, at different times, and **what a vII *names* is still undecided** (limit `docs/vII-definition-v1.md` parameter **P7**: "One step of the route, one label, or the codec/wire contract of a layer ... Undecided; Steven to say."). This how-to gives you all the sourced pieces and the one part that is pinned in Lean (the step algebra), and nothing more.

## 0. Words you need (short glossary)
* **vII**: see section 1; no single definition.
* **Step**: multiplication by one complex factor `r·e^{iφ}`: `φ` the turn (phase), `r` the size (modulus).
* **Route**: a chain of steps; sizes multiply, turns add.
* **Phase yes/no**: 0 = yes, π = no, on a relational why (a link (A, why, B)).
* **Smelly**: **[S]** D6 glossary line 53: "a full turn that does not return | a state that does not encode".

## 1. What it is, in Steven's words (oldest first)
From StevenHrovat/dmp discussion #26, 2026-11-28 (UTC; council copy `round2/discussion-26-ordered.md`):
* **[A]** comment 56, 14:59:23Z: "Pretty much anything in DMP given two Bytes can be freely twisted! I propose II as the native "v" type collection! Why build twice?"
* **[A]** comment 57, 15:01:12Z: "That also neatly matches II as the ground interpretation of ., so a valid Subset. With the opposite being "Smelly", under active refusal of the actual Human G0!"
* **[A]** comment 62, 15:10:09Z: "This is also your vII Type, following, the BLANK approach, to the ETM!"
* **[A]** comment 77, 15:35:12Z: "Idea: Require A count difference, even if just a shared 0, for every vII! Should simply things massively down the line!"
* **[A]** comment 91, 16:15:59Z: "Toy project for The Desks: Make a small vCPU from minimal vII, then try to scale it up to make compute more efficient through fully composable, individualizable, Hyper-Layering! Those are the two halves that make an ETM really Click!"
* **[A]** reply 8 to comment 161, 23:20:32Z: "This Means, as an additional reading by the original First Author!: Each strongly typed Character is a "vII"!"

Later, in chat (relayed into limit files):
* **[S]** 2026-12-09 (limit `docs/run3-preregistration.md` line 7; `code/dmp_layered/vii.py` docstring): "vIIs are the defined encoding/decoding pattern for each hyper layer. Hyper-Layering takes advantage of the uniqueness of binary, that lets you encode meaning through an XOR and compress it to its ultimate state by dropping the leading 0. This enables lightning fast transcode, as our toy shows. The GG-Channel is the one door per layer to the root E0 ETM. An IM wire contract should be roughly a vII."
* **[S]** 2026-12-10 (limit `docs/vII-definition-v1.md` section 1): "That rotation is also the core of the vIIs for limit!" and "The phase is ultimately linked to one Label, which may be filled with anything a vBox can be. The meaning step is the hierarchical order, related to the meaning-net of the query, by which the chain/route from input form to output meaning+identity can be constructed."
* **[S]** 2026-12-10 21:25 CET (`lean/toolkit/README.md` 2b): "This is the vAPI and SU(5) typed vIIs with rotation".
* **[A]** 2026-12-11, t1485u (`vapi/README.md` line 14, branch `moin/vapi-v0.1`): "... so any Perelman typed/vII interface."
* **[S]** 2026-12-10 (vII-definition-v1 section 9): "The phase should be yes/no to a relational why imo".

**[R] Four readings sit in these words, and P7 has not chosen:** (1) a *type* (a "native v type collection"; "each strongly typed Character"); (2) a *codec* (the encoding/decoding pattern of a hyper-layer, "roughly" an IM wire contract); (3) a *rotation route* (steps `r·e^{iφ}`, phase to one label); (4) an *interface kind* (a "vII typed vAPI", a "Perelman typed/vII interface").

## 2. How it works: the part that is pinned
**[P]** Lean, `lean/toolkit/DmpBridge.lean` (namespace `Dmp`; standard axioms only): `stepC r φ := r * exp(φ·i)`; `turn_norm` (a turn has size 1); `route_eq`, `route_norm` (along a route the sizes multiply, the turns add); `route_norm_le_one` (if every step has `0 ≤ r ≤ 1`, the route has size at most 1); `Answer`, `yes_is_plus_one`, `no_is_minus_one`, `no_no_is_yes` (phase 0 / π; two nos make a yes). Same algebra in gravity `docs/guid-v9/drafts/d6-claim09/ComplexRotation.lean` (`prod_norm`, `arg_prod`).

So, to use a vII in the rotation reading:
1. **Pick the label the phase points to** (one label; what fills it is open, P3).
2. **Write each step as a link (A, why, B)** with its answer: phase 0 (yes) or π (no). "not" is its own direct step, answered no (**[S]** "Yes! We try to map every meaning, not is an important part of that.", vII-definition-v1 section 8).
3. **Give each step a size `r` in [0, 1]**: a true synonym near 1, a hypernym hop smaller (**[S]**-confirmed reading, vII-definition-v1 section 2, Steven: "Sounds like you understand").
4. **Multiply along the route.** The phase says *which label and yes/no*; the size says *how much was lost on the way*.

### The "modulus may only shrink" law: **[R], not sourced as a law**
`vapi/README.md` 4.2 (branch) states for `vii` endpoints: "**the modulus may only shrink, never grow**, so the attach cannot make the transferred claim more certain than the source". What the sources actually give:
* the confirmed *reading* that "the modulus shrinks a little per step" (vII-definition-v1 section 2, [S]-confirmed);
* the CHARTER primitive 1 gloss "the modulus r shrinks (decay)", tagged **[I]** there;
* **[A]** ROTATION.md 5.1, item 3: "Decay is equal to a step forward in causality, so the uncertainty of this moment decays into certainty and thus a tick happens." (a statement about decay, not a ban on growth);
* the Lean fact `route_norm_le_one`, which *assumes* every `r ≤ 1`; it does not show that a step must have `r ≤ 1`.
* and against a hard law: P2 is open ("Whether every step must have `r < 1`, whether a zero-step or a minimum route modulus is allowed"). PDL's magnitude bound `|s| ≤ 1` (**[A]** "Magnitude is always 0...1") bounds a value; it does not say a move may never raise one.
So the law is a **reading** that fits the sources; no source states it as a law.

## 3. Worked example, short (LIMIT run 11, measured)
* **Steps.** "Who likes cathedrals?" against a document that says "churches": the route is one hypernym step (Cathedrals → Churches), phase 0 (yes, "is a kind of"), size below 1. A document stating "likes X but not Y" carries (person, likes, Y) answered no, phase π.
* **Result [P].** limit run 11 (`57321ca`, `DMP_REPORT.md` section 17, 1,000 queries, pre-registered): the why-link route arm RV R@1 0.330 vs the core-hit arm N0 0.262 (paired +0.068, 95% [+0.050, +0.087]). The gain is where WordNet links the renaming (0.401 vs 0.307); where it does not, it ties the baseline (0.145). The phase worked only as a sign; commitment ticks did nothing.
* **What it does not show.** Not which of the four readings is "the" vII; not that the modulus law holds; no paper claim.

## 4. Honesty flags
* The [A] lines in section 1 are bursts from one discussion; none is phrased as a definition, and some may be playful (comment 57 context). They are quoted, not interpreted.
* The 2026-12-09 and 2026-12-10 sentences are relayed chat, tagged [S] in their files. Moin's limit docs themselves say: "Steven's text defines no vII (first report, glossary)" (vETM design line 48) for the period before 12-10.
* The codec reading (2) was built and measured in run 3: lossless, but about 115x slower than plain per message, and the pre-registered speed criterion failed (limit `DMP_REPORT.md` section 9). That is evidence about our codec, not about vIIs.
* "SU(5) typed" is not formalized anywhere.

## 5. Open / not yet grounded
1. **P7: what a vII names** (one step, one label, one codec / wire contract, or a type). *Steven.* **Partly answered, Steven, t1686u (D-011):** "A vII is the count preserved through rotation, along with the meaning and embedding giving GG on top of it, defined as one of the possible viable vII types." [A] The viable vII types are not listed (Q-decisions-027); P7 stays [open]. {Q-vii-001}
2. **The "modulus may only shrink" law** (section 2): [R]; needs Steven's word or a source; P2 open. {Q-vii-002}
3. **P3: how a phase names exactly one label.** {Q-vii-003}
4. **P1: the size of one hop** (synonym, hypernym, hyponym). {Q-vii-004}
5. **Comment 77's rule** ("a count difference, even if just a shared 0, for every vII"): not implemented or read into any design yet. {Q-vii-005}
6. **"Strongly typed Character" and "native v type collection"**: no type system is written for them. {Q-vii-006}
7. **SU(5) typing**: no source. {Q-vii-007}
8. **The vCPU toy (comment 91)**: not attempted. {Q-vii-008}

## 6. Rules that stay in force
* Never write a vII definition into a hand-in; quote one of the lines above and name it.
* A route's phase is never changed by its sizes; a size of 0 loses the route.

## 7. Tag note
Opened on 2026-12-11: dmp #26 via the council copy (discussion last updated 2026-12-04, copy fetched 2026-12-10, complete); limit at `57321ca` (branch `dmp-layered`); kbl main for `DmpBridge.lean` and README; `vapi/` read on branch `moin/vapi-v0.1` (`0ada104`) in a separate clone, unmodified.

## 8. The series
* [HOWTO-ROOT-CHAIN.md](HOWTO-ROOT-CHAIN.md): the frame.
* [HOWTO-VAPI.md](HOWTO-VAPI.md): vAPIs, the moves.
* **vIIs** (this file).
* [HOWTO-ENDECODE-DB.md](HOWTO-ENDECODE-DB.md): the de/encoder at a DB (where the codec reading of vIIs lives).
* [HOWTO-VETM.md](HOWTO-VETM.md): (v)ETMs ("your vII Type, following, the BLANK approach, to the ETM").
* Method: [BLANK-METHOD.md](BLANK-METHOD.md).
