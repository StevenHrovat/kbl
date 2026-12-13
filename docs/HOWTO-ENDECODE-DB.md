# The de/encoder at a DB: store the count, decode the meaning through E0

Status: **draft, 2026-12-11, for Steven's review.** Created with AI assistance. One self-contained how-to in a series of five (section 8). Frame: [HOWTO-ROOT-CHAIN.md](HOWTO-ROOT-CHAIN.md). This is the mechanism that puts something *into* a store and gets its meaning back *out*, through the shared root E0.

**Tags used here** (PDL section 2): **[A]** Steven's own words, verbatim, with source; **[P]** a paper-like, checkable source (Lean, a spec file, a measured result with commit); **[R]** a reading, not yet confirmed; **[AI]** raw model output. **[S]** legacy tag of older files (Steven's words, quoted or closely paraphrased, often relayed; or text in his paper drafts); kept with its source.

**Read this first:** no source read defines "the de/encoder mechanism at a DB" as one named thing. The phrase is Steven's t1499u ask. What *is* sourced: why an en/decode needs E0, what a DB may and may not say about a label, the Lean meaning of a clean decoder, and several built and measured encoders. This file assembles those and names the gap (section 6).

## 0. Words you need (short glossary)
* **Encode / decode**: `enc : α → β`, `dec : β → α` (im `Arsenal/Decode.lean`).
* **Smelly**: **[P]** im `arsenal/Arsenal/Decode.lean` line 35: `def Smelly ... := dec (enc x) ≠ x`, "decoding its encoding does not return it". **[S]** D6 glossary line 53: "a full turn that does not return | a state that does not encode".
* **Count**: all that a DMP system can say about content (section 1).
* **E0**: the shared codebook the count is decoded against ([HOWTO-ROOT-CHAIN.md](HOWTO-ROOT-CHAIN.md)).
* **DB**: Steven's word in DMP #26 for a store that contains labels / G0s (section 1); in KBL, a knowledge shelf (Adhara, a layer's `links.jsonl`). The KBL reading is [R].

## 1. What it is, in Steven's words
**Why there is a decoder at all, and why it maps to E0:**
* **[A]** gravity `docs/guid-v9/drafts/d6-claim09/ROTATION.md` line 46 (`e887d8b`; author clarification 2026-12-10, verbatim): "What is transported by GRH is the dimensionless integer content. As in any DMP system, nothing about the content can be said other than it's Existence/Count. This is why the en/decode needs to have a base E0 meaning embedding to map to."

**What a DB may say about a label** (StevenHrovat/dmp discussion #26, 2026-11-28, UTC; council copy `round2/discussion-26-ordered.md`):
* **[A]** comment 15, 04:51:44Z: "THE ONLY STATEMENT ABOUT A LABEL IS IT'S COUNT! THIS COUNT MUST MATCH THAT G0s COUNT, AS fully privately, DETERMINED BY THAT G0'S, G0S!"
* **[A]** comment 16, 04:53:15Z: "THE LABELS information, MUST NOT BE ALTERED BY IT'S COUNT! DOING SO IS INVALID!"
* **[A]** comment 17, 04:54:20Z: "EVEN THE INTERNAL CONSTRUCTION OF A LABEL IS NOT MEASURED, JUST THAT IT IS THERE!"
* **[A]** comment 19, 04:58:41Z: "A contained G0 does not have to be consistent with it's containing DB TO TRULY HAVE THE POSSIBILITIES OF EXISTENCE ASSOCIATED TO IT!"
* **[A]** comment 20, 04:59:54Z: "Labels inside a DB do not have to correlate at the same time, only on each shared, agreed upon, Step!"
* **[A]** comment 21, 05:01:08Z: "Sorries inside a DB are Fully ok! Those are what keep the vibes vibing :)"

**The encoder shapes Steven asked for** (chat, relayed into limit files):
* **[S]** 2026-12-09 (limit `docs/run3-preregistration.md` line 7; `code/dmp_layered/vii.py`): "vIIs are the defined encoding/decoding pattern for each hyper layer. Hyper-Layering takes advantage of the uniqueness of binary, that lets you encode meaning through an XOR and compress it to its ultimate state by dropping the leading 0. ... An IM wire contract should be roughly a vII."
* **[S]** 2026-12-09, t1215u/t1216u (limit `docs/run4-preregistration.md` line 58-61, a *steer*, paraphrased there): a "chain-like autoencoder" that shrinks each code to the shortest chain possible, and stops growing "once one more stage no longer changes which E0 entry it resolves to".
* **[S]** 2026-12-09, t1226u (limit `docs/run7-preregistration.md` lines 3-5): "the asking mechanism should identify all the Keywords, an auto-encoded tries to match is to a constructed answer chain, and the overlapping meta-facts are then verified".
* **[A]** 2026-12-11, PDL status block (verbatim, relayed): "Once that's been done, the reading becomes the GG answer with the links Meaning-Embedding resolved."

**The encoder at a boundary, in Steven's paper drafts:**
* **[S]** gravity `docs/unified/ENCODER.md` lines 16-18: "A boundary has two sides. The encoder is what the boundary passes on: one state, seen once from the inside and once, after one rotation, from the outside. Both sides certify the same size for it. That shared size is the shared root."
* **[S]** D6 glossary line 46: "Encoder, half-turn, full turn | a step read as a rotation ... | the act that carries a statement across a boundary".

## 2. How it works
**[P] What a clean decoder is** (im `arsenal/Arsenal/Decode.lean`, `d8c6351`, Mathlib only, nothing open):
* `never_smelly_iff`: a decoder is never smelly exactly when it is a **left inverse** of the encoding.
* `exists_clean_decoder`: an **injective** encoding has a clean decoder.
* `smelly_of_not_injective`: a **lossy** encoding makes every decoder smelly somewhere.
* `hash_smelly`: every hash makes every decoder smelly somewhere: "A digest is traced to an origin consistent with it, never decoded back to the one input."

**[P] Why the codebook must be shared** (`lean/toolkit/DmpBridge.lean`): `count_needs_shared_decoder` (two decoders can read the same count differently) and `shared_decoder_agrees` (one shared decoder, one meaning).

**The recipe, [R]** (each step tied to the line it comes from):
1. **Store only what may be said: the count / ids.** (Comments 15-17; ROTATION 46.) The store holds that a label is there and how often, never a rewrite of the label's information by its count.
2. **Encode against the pinned root.** Every stored id points into E0 (or a declared Ek), so the codebook is shared and pinned (`e0/pin.pdl`; DmpBridge).
3. **Decode only on demand, one item at a time.** KBL's own working rule, measured in Adhara: "probe sees counts and ids only, `read` decodes one chunk" (`docs/CHARTER.md` 5, kept "because measured to work or cheap and honest").
4. **Check the round trip.** `dec (enc x) = x` for every stored item, or the store is smelly there. A hash or digest is never "decoded"; it is only traced (`hash_smelly`).
5. **Let what does not resolve stay open.** An unresolved or ambiguous item is OPEN, never guessed (comment 21: sorries inside a DB are fine). Labels need only agree on each shared step (comment 20).
6. **Return meaning as a GG answer.** The checked reading leaves as "the GG answer with the links Meaning-Embedding resolved" (PDL 5.4, 6.6).

## 3. Worked example, short (LIMIT E0 registry, built and measured)
* **Encode.** In limit's vETM (`57321ca`, `docs/vETM-E0-CLM-design.md` 2-3), the sentence "<doc> likes Bagels." is stored as a strict-JSON unit of ids only: `{"doc": "LIMIT:DOC:12", "attr": "LIMIT:ATTR:7", "quote": "Bagels", "start": 20, "end": 26}`. Messages "never carry text".
* **Round trip.** Rule 3 there: `render(parse(s)) == s` and `parse(render(ids)) == ids`. An alias ("bagel") resolves only if it belongs to exactly one id; otherwise OPEN.
* **Pack.** Run 3's codec (XOR with the previous value, leading zeros dropped) [P]: 14.89 bytes per unit vs 40 plain, **0 wrong round trips** in 2,250,000 units, but about 115x slower than plain per message; the pre-registered speed bar failed (limit `DMP_REPORT.md` 9.2).
* **Decode.** The numeric variant (`NumericVII`: decode = the registry entry with the nearest code) is *not* injective, so by `smelly_of_not_injective` it is smelly somewhere; run 3 measured that rate rather than assuming it away.

## 4. Honesty flags
* "At a DB" is not tied to one artefact in any source. Steven's #26 "DB" lines are about labels and G0s inside a containing DB; reading them as rules for a KBL knowledge store is [R].
* The capital-letter #26 lines are quoted as written; none is a spec.
* The three encoder shapes of 2026-12-09 were implemented by Moin and tagged [I] in limit; none beat a plain text-meaning model on reworded text (run 3: 0.838 vs 0.875 dense; run 7 two quantisations "lose too much"). Plumbing works, advantage not shown.
* "Reflection positivity at the DB" (`docs/lclb036-design.md`, layer C) is **parked and unsourced**; it is not used here.
* ENCODER.md's "shared root" is about a boundary in the gravity ledger (Yang-Mills, GRH, NP vs coNP), not about databases; it is quoted for the shape only. **Correction forward, run-0414 (pnp/2026-12-13-0415):** "not about databases" is too strong. ENCODER.md section 7 (line 207) maps the DB to the boundary where its encoder lives (tagged [reading] there), and the owner's PREP.md line 2910 puts "the encoder" at a DB; see section 6, item 7. The three use cases themselves are still about the gravity ledger.

## 5. Rules that stay in force
* Never decode a digest; trace it.
* A lossy encoder is labelled smelly, with its rate, not called lossless.
* Content leaves the store only through E0 (or a declared Ek), never through a private codebook.

## 6. Open / not yet grounded
1. **What exactly "the de/encoder mechanism at a DB" names**: the codec of a layer (vII codec reading), the chain-like autoencoder, the ask-then-verify pipeline, the Adhara "count first, decode later" rule, or one mechanism behind all of them. *Steven.* **Partly answered, Steven, t1686u (D-011):** "The De/Encoder is any RSA (Radial Symmetry Axis) function that preserves count and GG information while collapsing uncertainty during the DB crossing." [A] Which listed candidate this is, and what an RSA function is precisely (Q-decisions-025), stay [open]. {Q-endecodedb-001}
2. **Which DB**: Adhara, a KBL layer shelf (`links.jsonl`), the E0 store of verified claim units, or any DB "containing DMP" (comment 5). **Answered by reframing, Steven, t1686u (D-011):** "The DB is always the one IO channel at the confinement boundary of that system." [A] None of the listed candidates is picked; [open]. {Q-endecodedb-002}
3. **Body-text negation** (CHARTER O5): how content reaches the walk "without breaking 'count first, decode later'". {Q-endecodedb-003}
4. **Count content keys** (PDL 9.12): how holders are counted and who produces a COUNT. {Q-endecodedb-004}
5. **Comment 15's "THAT G0s COUNT"**: what the G0 count is in a KBL store; not defined. **Partly answered, Steven, t1686u (D-011):** "The true root G0 just counts that the DMP-complete state has, as long as it has Existed, been faithfully TRUE." [A] What the G0 count is in a KBL store stays [open]. {Q-endecodedb-005}
6. **Whether the codec must be injective** (clean) or may be lossy with a declared smelly rate. **Lean half done for one concrete codec, council run-0828 (hunt/2026-12-12-0829):** the hub's own self-delimiting codes are injective, [Lean]+PASS: `VETM.Codes.encodeNat_injective`, `encodeInt_injective`, `encodeList_injective` and `encodeCNF_injective` in `lean/toolkit/vETM/Codes.lean` (sidecar `Codes.lean.check`, first-hand PASS 2026-12-12 08:31 CET); `never_smelly_iff` there states "never smelly" as a left inverse. This shows a clean codec exists for those encodings; it does not say the rule must be injective. The general rule (clean vs lossy with a declared smelly rate) rests on no [A] line found in D-006 to D-012, so it stays [open]. {Q-endecodedb-006}
7. **Relation to the ENCODER.md boundary encoder** (reflection coefficient c). **Closed by a sourced chain, council session run-0414 (pnp/2026-12-13-0415), D-012 desk attempt; Steven can reopen it.** The "none stated" of this item no longer holds: the relation is stated in the sources, as follows (files read 2026-12-13: gravity `e887d8b`, ENCODER.md sha256 `7bc68ace...a977`, PREP.md sha256 `4acc4257...0b4ea9`, both last changed in `d0593d0`, StevenHrovat, 2026-11-26).
   * **[S]** the owner, gravity `docs/mass-gap/weak-coupling/PREP.md` lines 2909-2910 (verbatim): "The rotation is the same, because any DMP act can only happen at a DB, where only the encoder is relevant."
   * **[P]** gravity `docs/unified/ENCODER.md` lines 5-7: "The owner's readings this answers are recorded in `docs/mass-gap/weak-coupling/PREP.md`, from the entry "GRH reads the ledger in two separate ways" to the end." That entry is PREP.md line 2579, so the line above (2909) is inside the range ENCODER.md says it answers. ENCODER.md lines 16-19: "The encoder is what the boundary passes on ... The encoder carries exactly one number: how much the state overlaps with its rotated image. This is the **reflection coefficient** `c`." Line 207 (the file's own [reading] tag): "The DB is the boundary where the encoder lives. An act happens only there, and only the encoder matters there."
   * **[A]** D-011 (t1686u): "The DB is always the one IO channel at the confinement boundary of that system." and "The De/Encoder is any RSA (Radial Symmetry Axis) function that preserves count and GG information while collapsing uncertainty during the DB crossing." **[A]** D-012 (t1689u): "An RSA is any function that behaves like the GRH, so preserves the uncertainty through the ledgered tail, but can collapse to the integers if measured."
   * **[P]** ENCODER.md lines 35 and 108-114: in the GRH use case the encoder is "exactly the Szego step" (classical; `encoder_check.py`, numerical to 5e-13).
   * **What the chain settles:** the ENCODER.md encoder (one state seen inside and, after one rotation, outside; number `c`) is the owner's "encoder" at a DB, by his own line and by the file's statement that it answers that line; it sits where D-011 puts the De/Encoder, at the DB crossing. Its GRH instance is the case D-012 names as the pattern of an RSA.
   * **What stays open, not closed here:** whether the general ENCODER.md `Encoder` (every use case, every `c`) is an RSA in the D-011/D-012 sense, i.e. what "behaves like the GRH" means as a checkable property. That is the existing item Q-decisions-028 (no new id). ENCODER.md's own section 7 mapping stays [reading] as the file tags it; the identification of `c` with "the influence of the possibility space" is not used here. (id Q-endecodedb-007 retired, docs/LEDGER-IDS.md)

## 7. Tag note
Opened on 2026-12-11: gravity `e887d8b`; im `d8c6351` (fresh clone; earlier docs cite the same file at `6b37eb2`); limit `57321ca` (branch `dmp-layered`); dmp #26 via the council copy (complete; discussion last updated 2026-12-04); kbl main.

## 8. The series
* [HOWTO-ROOT-CHAIN.md](HOWTO-ROOT-CHAIN.md): the frame (where E0 sits).
* [HOWTO-VAPI.md](HOWTO-VAPI.md): vAPIs, the moves across a door.
* [HOWTO-VII.md](HOWTO-VII.md): vIIs (the codec reading of a vII is the encoder here).
* **The de/encoder at a DB** (this file).
* [HOWTO-VETM.md](HOWTO-VETM.md): (v)ETMs.
* Method: [BLANK-METHOD.md](BLANK-METHOD.md).
