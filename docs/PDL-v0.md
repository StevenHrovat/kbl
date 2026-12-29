# PDL v0.4.1: Problem Definition Language, the IM language and truth core of KBL (DRAFT)

**Status: v0.4.1 design draft, 2026-12-11. Still a proposal written by Moin, not a built or scored system. Created with AI assistance.** v0.2 folded in Steven's answers to the v0.1 questions; v0.3 folded in two further decisions (magnitude bound with GG count content; a custom Ek per Hyper-Meaning-Layer); v0.4 folds in Steven's resolution of the π/2 quarter-turn (sections 4.2, 5.4, 6.6). **v0.4.1** applies only the round-14 council errata that both members agreed on, or plain factual errors, and that touch no reserved decision (section 13). It is the version KBL now treats as its backbone (README). Unless quoted verbatim, Steven's answers reached this file **relayed by Moin** and are marked so. Every design detail that is not Steven's answer and not a source is a reading, tagged **[R]**. No parser existed when this draft was written (2026-12-11). **Update 2026-12-29:** a parser now exists: the Python 3 package [`pdl/`](../pdl/README.md), proposed as [P-009](proposals/P-009-pdl-v1.md) on 2026-12-18. It is on `main` and passes its unit tests (48/48, `python3 -m unittest pdl.tests.test_pdl_v1`, checked 2026-12-29). After the gate hardening and Steven's two spec decisions of 2026-12-29 (card t2685s10012, amendment at the end of section 4.3), it is the adopted truth-core form gate for PDL v0.4.1 ([D-013](DECISIONS.md)). All 7 tracked `.pdl` files validate with 0 errors and round-trip byte-identically (checked 2026-12-29). On the 130-case negative battery of the [stress test of 2026-12-29](PARSER-TEST-2026-12-29.md) it now rejects 130/130, with 0 accepted and 0 crashes (38 of 130 were accepted at the stress test). Still open: meaning-checking is out of scope by design, the plain-English front-end, and the formal mint; see [pdl/README.md](../pdl/README.md#gate-gaps-from-stress-test-2026-12-29). It reads the `.pdl` files in this repo in the grammar of section 4.3, with the differences recorded in that report; it does not parse the plain-English six-action PDL of 2026-12-26 ([`pdl/DEFINITIONS.md`](../pdl/DEFINITIONS.md)), which is an open step (D-013). This file stays a draft, and nothing is scored yet. The round-14 limit stands: the gate certifies form and bytes, not joins or meaning (section 13).

Previous versions: v0.1 `ffd3bf9`, v0.2 `f74e4da`, v0.3 `463b54f`, v0.4 `6ad544e`. Changelogs at the end (sections 10–13).

**Steven's v0.3 decisions, verbatim [A]** (chat, 2026-12-11, message relayed to this executor): "Magnitude is always 0...1 with an additional count content allowed in GG." and "The E0 gets enhanced with a custom Ek for each Hyper-Meaning-Layer, like the RD desk." The mechanisms below (section 3.3, 3.6, 4, 6.4) are Moin's **[R]** shapes for those two sentences.

**Steven's v0.4 decision, verbatim [A]** (chat, 2026-12-11, about 06:36 CET): "The quarter turn could be the check of the PIQ that collapses a viable reading into a link. Once that's been done, the reading becomes the GG answer with the links Meaning-Embedding resolved." Steven phrased it as "could be". This file encodes it as the working decision for v0.4, as instructed (relayed), and leaves it marked as a proposal in his own wording. The mechanism in 4.2, 5.4 and 6.6 is Moin's **[R]** shape of that sentence.

## 0. Tags used in this file (the new set, section 2)
**[A]** Author's own words (Steven), verbatim, with source. **[P]** from a verifiable, paper-like source (paper, spec file, commit + file). **[R]** a viable reading, not yet verified. **[AI]** raw AI/model output.
"(relayed)" means Steven's decision as Moin passed it on, not his verbatim words.

Read with: `README.md`, `docs/CHARTER.md`, `docs/DESIGN-v0.md`, `layers/rd/README.md`, `layers/rd/links.jsonl`, `layers/rd/hunt-hd-aspirin-chlorate.md`, `layers/fusion/O1-TEST.md`, `harness/GOVERNANCE.md` (KBL at `bac7e45`). DMP sources: StevenHrovat/dmp at `4400cce` (local `/workspace/repos/dmp`), StevenHrovat/gravity at `e887d8b` (local `/workspace/repos/gravity`), notes `/workspace/dmp-notes/dmp-native.md`.

---

## 1. The organizing frame: two rings, one gate

### 1.1 What DMP says (grounded)
* **IM, the Interstellar Medium.** [P] DMP `README.md` line 9: "[Gravity] proves DMP; [IM] is its medium." Lines 11–14: "DMP … translates intent through IM, the machine- and audit-readable **Interstellar Medium**, directly into CM … The names of 2026-10-25 (Direct Meaning Protocol, Intermediary Medium) are retired." (dmp-native.md line 23 also lists the retired names.) [P] gravity `docs/existence/existence.tex` line 609–610, the author on 2026-10-29: "IM was always the protocol that allowed fully verifiable internal traffic".
  * *Correction to the brief:* the README lists the retired names as "Direct Meaning Protocol, Intermediary Medium". "Intermediary Meaning Protocol" does not occur in the files read.
* **MW, Milky Way, the gate.** [P] DMP `05-milky-way.md` line 3: "Milky Way is the one door into CMOS, out of it and between its parts (constitution C1). It speaks IM ([04](04-im.md)), checks every message". [P] `01-constitution.md` line 815–818, C1 "No act bypasses the gate": "Every act between parts of CMOS, into it and out of it passes a point of use that the dual gate decides and the record covers." [P] `README.md` line 14–15: "Milky Way carries IM and checks every message, it does not define the language."
* **GG, the outward protocol.** [P] D6 paper I.8 as quoted in dmp-native.md line 164: "the verified protocol between clusters of systems ... (no counterpart; used only in the Outlook)". [A] gravity `existence.tex` line 610: "I designed a protocol for linking CMOS clusters, I called it GG." [A] gravity `docs/mass-gap/weak-coupling/PREP.md` line 1177–1178: "Inward IM can move as just information, since it is in a boundary of binary existence, while outward IM, or GG in CMOS, needs existence/trust attached to it to be a valid act."
  * **The letters GG are never expanded** in any file read. Only GG's function is given (dmp-native.md line 166 and section 4, open point 2: "GG: what do the letters stand for? Only "protocol for linking CMOS clusters" is given."). This draft does not expand them.
  * *Physics reading, with its caveat:* "IM=strong+weak" and "GG=EM" occur in gravity `docs/balance/balance.tex` line 626–627 as "a first grouping of the forces … which electroweak unification groups the other way and which the 21:46Z message replaced". `docs/balance/checks.py` [B9] tests it. So it is a **superseded** first grouping. It does not ground anything in this draft.
* **The inside/outside split.** [P] dmp-native.md line 170–171 (D6 XI.2): "IM change (inside) must stay inside the contracting class; GG change (outside) passes the gate first". That note itself marks the IM/GG identification as a reading.

### 1.2 What Steven decided (relayed)
"PDL becomes the official IM language for MW" (relayed). Steven's two-ring framing, also relayed: a **truth core** (PDL) inside, an **expressive wrapper** outside, and MW checking in the middle.

### 1.3 The two rings, as KBL would build them [R]
```
            ┌──────────────── GG ring (outward, expressive wrapper) ────────────────┐
            │  provenance, trust/existence attached, opinions, sources, extra data   │
            │     ┌────────────── MW (the one door: checks every message) ───────┐   │
            │     │      ┌──────── IM ring: PDL truth core (within a system) ──┐ │   │
            │     │      │  E0 senses · declared verbs · signed-phase LINKs ·   │ │   │
            │     │      │  PIQ (the one open ASSUME)  — checkable, Lean-able   │ │   │
            │     │      └──────────────────────────────────────────────────────┘ │   │
            │     └──────────────────────────────────────────────────────────────┘   │
            └─────────────────────────────────────────────────────────────────────────┘
```
* **Inner ring, IM / PDL.** PDL statements are the verifiable spine. They are written so that a gate can check form mechanically (section 4.4). Inside a system, a PDL truth "can move as just information" ([A], PREP.md line 1177).
* **Middle, MW.** The checker. It reads PDL and does not define it ("does not define the language", README line 15). In KBL terms [R]: the check tool, `og check`-style format and byte checks, and later a Lean check.
* **Outer ring, GG.** A PDL truth crosses to another cluster (another repo, hub, team or the public) only inside a **GG envelope** carrying provenance and trust ("needs existence/trust attached to it to be a valid act", [A] PREP.md line 1178). That envelope is where KBL's expressive content lives: opinions, readings, sources, council talk, extra data (section 6).

**Why this is more than an analogy [R].** DMP already separates an inside medium that is checked at one door from an outward act that needs trust attached. KBL needs the same split: a small checkable core, and a free, sourced wrapper.

**What the frame does not settle (named, section 9).** (a) IM already has its own specification. `04-im.md` is "IM version 0: the encoding, the identities, the token, the envelope, the handshake, one message (the heartbeat), the verify rules and the refusal log", and line 25 reads "A version of IM is accepted at a door only when it carries the composition proof for itself". How PDL relates to IM v0 is open: a payload carried inside IM's envelope, a proposed IM version 1, or a KBL-local IM dialect. Before any version claims to be IM, it would need that composition proof. (b) GG's own specification is not in the files read. Section 6's envelope is a KBL proposal, not GG as specified. (c) Nothing here touches the DMP repo. Any wording that lands in DMP is Steven's act.

---

## 2. Claim-source tags (final set)

[A] Steven, verbatim (2026-12-11, chat, message relayed to this executor): "Hmm, [S] would be better as [A] for Author, since it's more general. For AI output, we could just use the descriptive [AI]. Once a system is truly +AI, it can simply switch to [A], so we already have that easily baked in 😊"

| Tag | Meaning (final, relayed except where quoted) | Replaces |
|---|---|---|
| **[A]** | Author's own words, verbatim, with source | old **[S]** (Steven's words) |
| **[P]** | from a verifiable, paper-like source | old rd-layer **[S] `kind: source_quote`** (paper quotes) |
| **[R]** | a viable reading, before verification | old **[I]** (interpretation) |
| **[AI]** | raw AI / model output | the hunt file's ad-hoc **[M, model-only]** |

**The +AI rule.** [A] above: "Once a system is truly +AI, it can simply switch to [A]". [P] dmp-native.md line 162–163: +AI is "an intelligence that is DMP-complete: every act it lets out passes the one shared gate with the correct marker" (that note marks this as a reading, with only the edge in Lean). [R] So in PDL, `[AI]` → `[A]` is a change of who counts as an author. It happens once, when the system passes the gate. No single statement carries it.

**Migration hazards (named, not resolved).**
1. **Old [R] ≠ new [R].** In README, CHARTER, `links.jsonl` (84 witnesses: og_check 41, hub_verdict 41, check 2; v0.2–v0.4 wrongly said 43, corrected in v0.4.1 after Neon's round-14 catch) and the hunt file, the old [R] means "a measured result, with commit and file". In the new set, [R] means an unverified reading. A mechanical rename would turn verified results into readings. **No old [R] may be copied as new [R].** [R] Proposal: old measured results become **[P]** with `kind: check | og_check | hub_verdict` and a commit + file source. A commit is a verifiable source. This is a proposal, open question 9.4.
2. **The [S] clash is gone.** The repo-wide [S] and the rd-layer [S] (`layers/rd/README.md`, Tags, and Open item 3) now split into [A] and [P].
3. The repo README, CHARTER, DESIGN-v0, the rd README, the hunt file and `links.jsonl` all still use the old tags. This draft changes none of them. Migration is an open step.

---

## 3. E0: the base meaning layer, and the declared verbs

### 3.1 Decision (relayed)
E0 is the **open, WordNet-based base meaning layer: senses / synsets.** An `ENTITY` resolves to a WordNet meaning, not to a flat id. The verbs a statement may use are a **closed, declared set over E0**, not free-form.

**Added in v0.3 (relayed, and verbatim [A] in the status block): E0 is enhanced with a custom Ek for each Hyper-Meaning-Layer** (for example the RD / rare-disease desk). E0 itself stays the open WordNet base. The rd desk's Ek supplies the domain terms WordNet lacks (proteasome, prostaglandin J2, 26S proteasome assembly, …). This **replaces** v0.2's `UNDER`-anchor and external-id proposal for missing terms (section 3.6).

### 3.2 Grounding
* [A] gravity `ROTATION.md` line 46 (CHARTER primitive 3): "…the en/decode needs to have a base E0 meaning embedding to map to."
* [P] KBL lineage (CHARTER section 2): LIMIT run 10 used "OEWN leakage measure"; run 11's why-route gain sits "on queries whose renamings WordNet links (0.401 vs 0.307); where it is blind it equals the baseline (0.145)". Open English WordNet is already the group's measured lexical base. Its coverage is also the known limit and leak (CHARTER section 6, item 6: "Name the construction leak").
* [P] The pinned file: OEWN 2025 edition, `english-wordnet-2025.xml.gz`, SHA-256 `9ca6d1dc…74ad3fe` (`limit/results/run10-oewn-fetch.json`, limit `d17025e`; licence CC BY 4.0, notice in `limit/docs/OEWN-NOTICE.md`). The local copy's hash matches (checked 2026-12-11).

### 3.3 Statements [R]
```
ENTITY e0:<name> = SENSE oewn-<offset>-<pos> [ AS "<surface label>" ] ;   -- a WordNet meaning (E0)
-- a domain term from a layer's Ek is written ek:<layer>:<name> and declared inside that Ek (section 3.6)
VERB   v:<name>  = SENSE oewn-<offset>-v ARGS ( <type>, <type> ) [ INVERSE v:<name> ] ;
E0 PIN oewn-2025 SHA256 9ca6d1dcb75f822fdd66617f7d9da48142ace38dd544d6ad5e2feca1674ad3fe ;
```
A `LINK` may use only a declared `VERB`. A verb is declared once, pinned to a sense, and typed by its two argument kinds.

### 3.4 What a lookup shows (OEWN 2025 file above, parsed 2026-12-11 with the Python standard library)
| Label | OEWN 2025 | Gloss (first 70 chars) |
|---|---|---|
| glass | `oewn-14905454-n` | "a brittle transparent solid with irregular atomic structure" |
| brittleness | `oewn-04946724-n` | "firm but easily broken" |
| bendable | `oewn-01025983-s` | "capable of being bent or flexed or twisted without breaking" |
| tasty | `oewn-02403682-a` | "pleasing to the sense of taste" |
| impair (v) | `oewn-00263767-v` | "make worse or less effective" |
| prostaglandin | `oewn-05422274-n` | "a potent substance that acts like a hormone and is found in many bodil…" |
| prostaglandin J2 | **not in OEWN** | — |
| proteasome | **not in OEWN** | — |

So Steven's glass examples resolve fully in E0. The rd layer's domain terms often do not: WordNet alone cannot cover biomedicine. **v0.3 answer (relayed): the rd desk's Ek supplies them** (section 3.6). The two "not in OEWN" rows above are exactly the terms the rd Ek declares. (Lookup unchanged: exact lemma match on the 2025 file; a multiword domain term such as "26S proteasome assembly" has no lemma, so it was never going to match.)

### 3.5 The closed verb set: starting inventory [R]
The current rd `why` values are free text (examples in `links.jsonl`: "impairs", "associated_with", "any stated link", "hub (PPI-integrated) of"). [R] Proposed first step: harvest every distinct `why` from the 81 records and the hunt headings, map each to a declared `VERB` with an OEWN verb sense, and park the ones that do not map. Nothing is harvested yet. Until then, only what the L41 example needs is declared (`v:impair`). Whether an Ek may also declare verbs is open (question 9.13).

### 3.6 The Ek mechanism (v0.3) [R]
**One Ek per Hyper-Meaning-Layer.** A Hyper-Meaning-Layer (HML) is a layer in the section 7 sense that has its own domain vocabulary (rd today; fusion, council later). Its Ek extends E0 with that vocabulary and with nothing else.

**Declared.** An Ek is a block of `TERM` statements, written once, in the layer's own folder:
```
EK rd OVER E0 @oewn-2025 HASH <sha256 of this Ek block> {
  TERM ek:rd:pgj2     = "prostaglandin J2 (PGJ2)"                    DEF <source or NOT_WRITTEN> ;
  TERM ek:rd:p26s-asm = "26S proteasome assembly and activity"       DEF <source or NOT_WRITTEN> ;
  TERM ek:rd:proteasome = "proteasome"                               DEF <source or NOT_WRITTEN> ;
}
```
* A term has an id `ek:<layer>:<name>`, a label byte-identical to the label in the data (so `links.jsonl` A/B labels carry over unchanged), and a `DEF` that is a source (PMID, PMC, commit + file) or the explicit `NOT_WRITTEN`. **No definition is invented**: where none is written, the term still resolves (it has an id) but the gate marks it `def: open`. An optional `XID` (for example the HGNC or ORPHA ids that `links.jsonl` already carries) is kept as *metadata* only. It does not resolve anything.
* The Ek does not touch E0 and never edits a WordNet sense.

**Pinned.** `HASH` is the SHA-256 of the Ek block, and it names the E0 pin it was written against (`@oewn-2025`, hash in 3.3). A layer then declares `LAYER rd OVER E0 @oewn-2025 EK rd @<hash>`. Changing the Ek changes the hash, so a statement set always names the exact Ek it was checked against. (No Ek block is written or hashed yet; the example above has placeholders. Computing the hash is a step for the first real Ek file.)

**Layered / resolved, E0 first.** To resolve a surface label in a statement of layer *L*:
1. **E0 first.** If the pinned OEWN has a sense for the label, the term is that sense (`e0:…`, `oewn-…`). A polysemous label needs an explicit `SENSE` (or id) to pick one, as in the glass example.
2. **Fall through to *L*'s Ek.** If E0 has no sense, look the label up in *L*'s Ek. Found: `ek:L:…`. 
3. **Neither:** the term is unresolved. That is a gate error for a signed LINK and a countable open step otherwise.
* **No silent shadowing.** If a label has an E0 sense *and* an Ek term, the Ek term must say which it is: its own id is used explicitly, or it declares `OVERRIDES oewn-…`. Otherwise the gate flags a collision. (This keeps "E0 first" from hiding a domain meaning, or the reverse.)
* **Statements always carry the explicit id** (`e0:…` or `ek:rd:…`). The E0-first rule applies to the human-written surface label when a tool resolves it. It never changes an id already written.
* **Layer scope.** *L* sees E0 plus its own Ek. A second HML's Ek is visible only if *L* names it (`USES`, section 4.3), so two layers compose when they share E0 and each can see the other's Ek terms, as before: "same pinned E0" (section 7), now plus the declared Ek.

Grounding: the group's own earlier finding that a WordNet base has a blind spot ([P] CHARTER section 2, run 11: the why-route "is blind" where WordNet does not link, 0.145 = baseline) is the reason an Ek is needed. No DMP file is cited for the Ek shape; it is Moin's reading of Steven's two sentences.

---

## 4. The signed-phase sentence

### 4.1 Decision (relayed)
A relation is written as a **signed phase. Sign = truth direction (`+` yes, `−` no, unsigned `?` = undecided / open); magnitude = confidence, always in [0, 1].** (v0.3, relayed; verbatim [A] in the status block: "Magnitude is always 0...1 with an additional count content allowed in GG.") **The degree/headroom nuance is not the magnitude.** [A] CHARTER primitive 11 (2026-12-10 16:41): "So 0.9 would mean that glass is very brittle, but there is still stuff that is more brittle, just not much." In v0.3 that comparative/headroom reading is **not encoded in the magnitude**. It is carried as additional **count content in the GG ring** (section 6.4). The magnitude says how sure; the count content says how much, relative to other holders. This resolves v0.2 question 9.3 (relayed).

Steven's examples, relayed: `+0.9 glass brittleness` (true, strongly held); `-0.9 glass is bendable` (false, strongly held); `glass? tasty` (undecided). The +0.9 example goes back to [A] CHARTER primitive 9 (2026-12-10 16:39): "more like "glass is +0.9 entangled with brittle", so how related two or more concepts are!"

### 4.2 The unification
v0.1 had two fields, `PHASE` (yes 0 / no π / open) and `R` (yes-state weight) plus `UNDECIDED`. v0.2 folds them into one value, `s`:

| v0.1 | v0.3 signed phase `s`, magnitude |s| ∈ [0, 1] | Complex form (CHARTER 3a: r·e^{iφ}) |
|---|---|---|
| PHASE yes, R r | `+r` | r·e^{i0} = +r |
| PHASE no, R r | `−r` | r·e^{iπ} = −r |
| PHASE open / `links.jsonl` `"undecided"` | `?` | held off the real line (the `?` sector, CHARTER 3a; DESIGN-v0 P4) |
| UNDECIDED u | `1 − |s|`, implied, not written | — |

**Bound.** The magnitude |s| is always in [0, 1]. [P] Check against the data (`layers/rd/links.jsonl` at `bac7e45`, run 2026-12-11): all 81 records have 0 ≤ r ≤ 1 (min 0.0, max 0.67), and r + `undecided` = 1 in all 81, so the implied remainder `1 − |s|` reproduces the old `undecided` field exactly. The 5 records with phase `undecided` all have r = 0, and no record has a sign with r = 0. [R] A magnitude of exactly 0 with a sign (`+0`, `−0`) therefore never occurs in the data; whether it is legal, or must be written `?`, is open (question 9.14).

[R] Read as a complex number, a signed phase is CHARTER 3a's factor r·e^{iφ} with φ restricted to {0, π}. The sign is the phase and |s| is the modulus. So yes/no and weight were always one number, and v0.1 only stored it in two fields. Double negation still works by multiplication ((−)·(−) = +, DESIGN-v0 item 6), and `?` still must not compose (DESIGN-v0 item 11).

### 4.2.1 The quarter-turn π/2 (v0.4)
**Steven's words [A]:** "The quarter turn could be the check of the PIQ that collapses a viable reading into a link. Once that's been done, the reading becomes the GG answer with the links Meaning-Embedding resolved."

| State / act | Phase | Where it lives |
|---|---|---|
| Open / viable reading (the PIQ candidate) | `?`, unsigned, phase undefined | inner ring, held |
| **The CHECK of the PIQ** | **π/2, the quarter-turn** | **an act, not a stored value** |
| Checked true | 0 (yes, `+`) | a signed LINK |
| Checked false | π (no, `−`) | a signed LINK |
| The spent reading after the check | — | GG ring, as the recorded answer (6.6) |

* **π/2 is the transition, not a resting state.** A link at rest is always 0, π, or `?`. **No resting link carries π/2.** π/2 names the act of checking that moves `?` to 0 or π.
* **Grounding that fits [P]:** CHARTER 3a (confirmed 2026-12-10 16:39) calls quadrant 2 "the corner where the path turns (the r cell, phase pi/2)", and describes D6 R.11a as "the right angle r, multiplication by i on integer points" (CHARTER section 3). [A] CHARTER primitive 4: "Decay is equal to a step forward in causality, so the uncertainty of this moment decays into certainty and thus a tick happens." [R] The check is that tick: one quarter-turn takes the held `?` onto the real line. CHARTER 3a puts quadrant 4 (`?`, phase 3π/2) adjacent to quadrant 1 (0), and quadrant 2 between 1 and 3, so **which quarter-turn starts from `?` is not fixed by these words**; see 9.16.
* **Grammar consequence [R].** `turn` was a reserved phase word in v0.1–v0.3; no statement used it. It is now not a phase value at all. The phase of a resting link is only `+m`, `−m` or `?` (already what 4.3 says).

### 4.3 Grammar (EBNF, v0.4)
```ebnf
document  = { statement } ;
statement = ( entity | verb | e0pin | ek | link | compact | piq | reading | searched | layer | say | count | answer ) ";" ;   (* v0.4.1: compact added *)

entity    = "ENTITY" eid "=" "SENSE" synset [ "AS" string ] ;
ek        = "EK" lname "OVER" "E0" "@" token "HASH" hex "{" ekterm { ekterm } "}" ;
ekterm    = "TERM" kid "=" string [ "OVERRIDES" synset ] [ "XID" xid ] "DEF" ( source | "NOT_WRITTEN" ) ";" ;
verb      = "VERB" vid "=" "SENSE" synset "ARGS" "(" token "," token ")" [ "INVERSE" vid ] ;
e0pin     = "E0" "PIN" token "SHA256" hex ;

link      = "LINK" id ":" sphase "(" eid "," vid "," eid ")"
            [ "CONTEXT" "{" kv { "," kv } "}" ] [ "SCOPE" string ]
            witness { witness }
            [ echo ] [ "GIVEN" pid ] [ "BEARS_ON" ref { "," ref } ] [ "SESSION" token ] ;
sphase    = ( "+" | "-" ) magnitude | "?" ;          (* sign = truth direction; "?" = unsigned = undecided *)
magnitude = number ;                                 (* 0 <= magnitude <= 1, always; confidence only *)
compact   = sphase eid [ vid ] eid ;                 (* Steven's short form: "+0.9 glass brittleness" *)

piq       = "PIQ" pid ":" string "FIXED" string "SEEMS" ( "viable" | "unclear" )
            "CHECK" string [ "SOURCE" source ]
            [ "COLLAPSED" "TO" id ]                  (* set once checked, section 5 *)
            [ "FROM" "READING" id ] ;                (* the viable reading that was the PIQ candidate, section 5.4 *)

reading   = "READING" id "BY" tag who [ "AT" token ] ( string | "TEXT_NOT_IN_REPO" ) ;
answer    = "ANSWER" id "OF" pid "FROM" "READING" id "LINK" id [ "CHECK" string ] [ "BY" who ] [ "AT" token ]
            [ "EMBEDDING" ( "RESOLVED" | "DEF_OPEN" | "UNRESOLVED" ) ] ;   (* GG ring, section 6.6; v0.4.1: a stamp written by the gate, not by the author *)
searched  = "SEARCHED" "(" eid "," vid "," eid ")" "IN" token "QUERY" string "HITS" int [ "SESSION" token ] ;
layer     = "LAYER" lname "OVER" "E0" "@" token [ "EK" lname "@" hex ] [ "USES" lname { "," lname } ] ;
say       = "SAY" who [ "ON" ref { "," ref } ] "[" tag "]" string ;      (* council layer, section 6; 2026-12-29: was free_text, now a quoted string *)
count     = "COUNT" "ON" ref "[" tag "]" kv { "," kv } ;                 (* GG-ring count content, section 6.4; never gate input *)

witness   = "WITNESS" "[" tag "]" kind [ source [ span ] ] string ;
tag       = "A" | "P" | "R" | "AI" ;
kind      = "author_words" | "source_quote" | "check" | "og_check" | "hub_verdict"
          | "reading" | "review" | "model_output" | "source_span_of_ask" | token ;
source    = "PMID" int | "PMC" int | "COMMIT" hex [ path ] | "HAND_IN" hex | string ;
span      = "@" int ".." int ;
echo      = "ECHO" ( "independent_of" ref { "," ref } | "reflection_of" ref "EXTRA_R" number | "unchecked" ) [ string ] ;
synset    = "oewn-" digits "-" ( "n" | "v" | "a" | "s" | "r" ) ;
id = lname ":" token ;  eid = "e0:" token | kid ;  kid = "ek:" lname ":" token ;  vid = "v:" token ;  pid = "PIQ:" token ;  ref = id | pid ;
```
The compact form is sugar. `+0.9 glass brittleness` (magnitude 0.9 = confidence, in [0,1]) expands to `LINK <layer>:<new id> : +0.9 (e0:glass, v:<declared>, e0:brittleness)` (v0.4.1: an id is assigned on expansion; v0.4's `LINK _` did not match the `id` rule), plus witnesses before it can pass the gate. Which verb the compact form implies when none is written (for glass–brittleness, perhaps the WordNet attribute relation) is open question 9.6.

**Amendment 2026-12-29 to section 4.3 [A].** Steven, 2026-12-29, answering the two spec calls "SAY text: how should free text be carried in the grammar?" and "LINK/PIQ clauses: require them in a fixed order?" (card t2685s10012, after t2685u):
> Keep it a quoted string (amend §4.3 free_text → string)
>
> Require exact §4.3 order (takes it to 130/130)

* **`SAY` text.** In the `say` production, `free_text` is replaced by `string`: the text of a `SAY` is a quoted string. `free_text` was not defined in this grammar; `string` is the quoted form already used by the other productions and shown for `SAY` in section 6.3. Unquoted `SAY` text is outside the grammar.
* **`LINK` and `PIQ` clause order.** The clauses of a `link` and of a `piq` must appear in the order written in the EBNF above. For `link`: `CONTEXT`, `SCOPE`, the `WITNESS` clauses, `ECHO`, `GIVEN`, `BEARS_ON`, `SESSION`. For `piq`: `FIXED`, `SEEMS`, `CHECK`, `SOURCE`, `COLLAPSED TO`, `FROM READING`. Optional clauses may be left out, but a clause written after one that the EBNF places later is outside the grammar. No other production's order is changed by this amendment.

### 4.4 Gate checks (what MW-style checking can do without judging meaning) [R]
1. Every `ENTITY` / term resolves to a sense in the pinned E0 or to a term in the layer's pinned Ek (E0 first, no silent shadowing, section 3.6). Every `LINK` uses a declared `VERB`. An Ek term with `DEF NOT_WRITTEN` is reported as `def: open`.
2. `sphase` is `?` or a sign with magnitude in [0, 1].
3. Every `[P] source_quote` has a source. With a span, the bytes match the fetched text (as `og_check` does today: "PASS (answer format and quote bytes; not meaning)", `links.jsonl`).
4. A signed (`+`/`−`) LINK needs at least one `[P]` or `[A]` witness. `[R]` and `[AI]` alone can only make `?`. **v0.4.1:** an `[A]` witness, like a `[P]` one, must carry a source and its verbatim text (the tag's own definition, section 2). `TEXT_NOT_IN_REPO` is never a witness; a `READING BY [A] … TEXT_NOT_IN_REPO` stays a placeholder.
5. `ECHO reflection_of` forces `EXTRA_R 0` (as the L50 record: `"extra_r": 0`).
6. A LINK `GIVEN` a PIQ **not collapsed to `+`** (uncollapsed, or collapsed to `−`) is held at `?` for voting, whatever sign it carries. (v0.4.1: v0.4 said only "uncollapsed", so the 5.3 rule for a false PIQ was not enforced. Opus, round 14.)
7. `SAY`, `COUNT` and `ANSWER` statements (the GG ring) are never inputs to checks 1–6 (section 6). In particular a COUNT can never change a sign or a magnitude.
8. **Collapse integrity (v0.4.1).** `COLLAPSED TO` must name an existing **signed** LINK. A PIQ collapses at most once. An `ANSWER`'s `OF`, `FROM READING` and `LINK` ids must match its PIQ's record. Its `EMBEDDING` value is written by the gate from check 1 (`RESOLVED`, `DEF_OPEN` if an Ek term is `def: open`, `UNRESOLVED`), never asserted by the author. Both members, round 14.
9. **Scoped absence (v0.4.1).** A `SEARCHED` statement never produces a `−`, and a `−` LINK may not rest on `SEARCHED` alone. A zero hit count is scoped absence, not falsity (rd README: "'searched, not found' (scoped), not 'witnessed absent'"). Both members, round 14.

[R] These are the form checks the DMP texts assign to a gate: hash and TTL "certify integrity and freshness, NOT meaning" (dmp-native.md line 172, D6 XI.3). Whether some of them can be stated in Lean is open (the "Lean-checkable" target is Steven's framing, relayed; nothing is in Lean yet).

### 4.5 [P] What the current data already holds (v0.1 count, unchanged)
`layers/rd/links.jsonl` at `bac7e45`, 81 records: `id, A, why, B, scope, phase, r, undecided, witnesses` 81/81; `session` 74; `answer, task, map_step` 41; `species, study` 40; `hunt` 14; `note` 9; `echo` 1. Phases: yes 55, no 21, undecided 5. Witness (old tag, kind): (S, source_quote) 93, (R, og_check) 41, (R, hub_verdict) 41, (I, interpretation) 21, (S, source_span_of_ask) 19, (I, review) 8, (R, check) 2. Under the signed phase the 81 records map to: 55 `+r`, 21 `−r`, 5 `?`. That mapping is mechanical and not yet run.

---

## 5. PIQ: the Problem in Question

### 5.1 Decision (relayed)
**PIQ = the single open assumption in a problem**: the proposition whose truth value is fixed today but unknown, which the whole PDL layer stack exists to resolve. When a PIQ that "seems viable" is checked, it **collapses into its link with a definite truth phase**.

### 5.2 Grounding
* [P] `layers/fusion/O1-TEST.md` section 1, reason 1: "A D5 O1 has a truth value that is fixed today and only unknown." The same file says this criterion is Opus's reading with Moin's agreement, not a D5 row. With Steven's PIQ decision it is now his definition for PDL (relayed). The D5 lineage stays a reading.
* [A] D6 glossary (CHARTER section 4): "a card with one open slot, `R136a1`; refuted by one failing step". [P] `im/arsenal/Arsenal/Problems.lean` line 17, quoted in dmp-native.md line 39: "One DMP-native shape for every problem (`Card`): a name and a statement."
* [A] dmp discussion #26, comment 49 (2026-11-28 15:39 CET): "…It should also be the default assumption, where a box-like O1 is needed!"

### 5.3 How it works [R]
```
PIQ PIQ:<name> : "<one proposition>"
  FIXED "<why its truth value is fixed today>"
  SEEMS viable
  CHECK "<the one step that settles it>" ;
```
* **Admission.** `FIXED` must name something that exists today (a definition, a recorded dataset, a published text). A statement over things not yet built is not a PIQ. It is recorded as a milestone `READING` (O1-TEST reason 1, fusion example). One proposition and one `CHECK` (the card shape). If it needs several open steps, it is several problems or several layers, which brings in question 9.1.
* **Unchecked.** The PIQ is `?`. Links that carry `GIVEN PIQ:x` are held at `?` for voting. They are reached and named, but they do not vote and do not compose (DESIGN-v0 item 11, P4). Their own signs stay written.
* **Collapse.** The check runs and the PIQ becomes a `LINK` with a definite sign, `+|s|` (true) or `−|s|` (false). |s| is the confidence the check supports. The PIQ gets `COLLAPSED TO <link id>`, so history keeps both. [A] CHARTER primitive 4: "Decay is equal to a step forward in causality, so the uncertainty of this moment decays into certainty and thus a tick happens." [R] A collapse is that tick.
* **Dependants after collapse.** Collapse to `+` releases the held links with their written signs. Collapse to `−` withdraws them to `?`. It does **not** flip them to `−`, because a false premise removes support without proving the opposite. A `−` link needs its own witness (DESIGN-v0 item 1). This is v0.1's rule, kept [R].
* A PIQ never collapses on `[R]` or `[AI]` alone, and never by vote.

### 5.4 CHECK is the quarter-turn; collapse to a link; the reading becomes the GG answer (v0.4)
Steven [A]: "The quarter turn could be the check of the PIQ that collapses a viable reading into a link. Once that's been done, the reading becomes the GG answer with the links Meaning-Embedding resolved."

**One motion, four names [R].** The PIQ, the CHECK, `COLLAPSED TO` and GG are stages of one movement:
1. **Before.** A `READING` that is a viable candidate for the PIQ (for example a lens, or a hypothesis) sits unsigned: `?`. `PIQ … FROM READING <id>` names it. The PIQ is the proposition; the reading is what proposes it.
2. **The CHECK is the quarter-turn (π/2).** Running the PIQ's one check step (section 5.3) is the act that turns the held `?`. It is not a resting value of anything.
3. **Collapse.** The check lands the phase on 0 (yes) or π (no). The PIQ "collapses into its link with a definite truth phase" (5.1): a signed LINK `±m`, and `COLLAPSED TO <link id>` records it.
4. **After.** The spent reading leaves the inner ring and is **retained in the GG ring as the recorded answer**: an `ANSWER … OF <piq> FROM READING <reading> LINK <link>`, with `EMBEDDING RESOLVED` stamped by the gate (6.6, check 8). "The links Meaning-Embedding resolved" is read here [R] as: the resulting LINK's terms are resolved through E0 + the layer's Ek (3.6), so the link is a fully resolved sentence.

**What stays true from earlier versions.** The rules of 5.3 are unchanged. In particular: if a PIQ collapses to **false** (`−`), links that depend on it (`GIVEN` that PIQ) go back to `?`. They are **not** flipped to `−`. A collapse to `+` releases them with their written signs. A PIQ never collapses on `[R]` or `[AI]` alone or by vote.

**Named, not settled.** Which reading may be "the" PIQ candidate, and whether the reading is itself a `READING` statement or a `SAY` (council layer), is open (9.16). The word "GG answer" is Steven's; what else the GG answer contains is not in this repo.

Example (admitted; text as quoted in O1-TEST.md, D5 II.2.6):
```
PIQ PIQ:d5-II.2.6 : "O1 is c above (mu-1)/(mu+1) for every outside"
  FIXED "statement about a mathematically defined object (O1-TEST.md reason 1)"
  SEEMS viable
  CHECK "TEXT_NOT_IN_REPO: the D5 refuting step is not in KBL (open step)" ;
```

---

## 6. The council layer: expressive, not a cage

### 6.1 Decision (relayed)
The council can speak in PDL, but opinion and creative expression must stay sayable, "or the thing loses its usefulness" (relayed). The council layer is soft and expressive, not restrictive.

### 6.2 Grounding
[A] (Steven, 2026-12-11, chat): "That also brings it under control and continued maintenance of the council, so take good care of it, please 😊". [A] `harness/GOVERNANCE.md`: "The council harness is also a part of KBL, and should be maintained and upgraded as such, under the purview of the council."

### 6.3 Design [R]: it lives in the GG ring, not the IM core
* **`SAY`** is free text with a speaker and a tag, optionally pinned `ON` a link, PIQ or reading: `SAY opus ON rd:L41 [R] "I think the lens is two-edged; L55 cuts the other way."` No verb set, no E0 resolution, no sign. **Opinion, doubt, jokes and creative leaps are all valid `SAY`s.**
* A `SAY` never changes a sign, never collapses a PIQ, and never counts as a witness (gate check 7). It can **propose**: a SAY may carry a draft LINK in quotes, which becomes real only when written as a LINK with its own witnesses.
* So the council talks freely in the outer ring, and only what passes the gate enters the inner ring. That is the IM/GG split again: an opinion can travel, but always as a sourced, attributed GG act, never as a core truth.
* Maintenance (open steps, hops, lessons) can be `READING`/`PIQ`/`SAY` statements in a `council` layer. Changes follow `harness/GOVERNANCE.md` (a test in `dryrun.sh`, a changelog line, no rule changes without Moin and Steven). Nothing is built.

### 6.4 The GG envelope (proposal; GG's own spec is not in the files read) [R]
```
GG FROM <cluster> TO <cluster> TRUST <signature/identity ref> AT <time> TTL <duration>
   CARRIES <link or piq id> { SAY … } { SOURCE … } ;
```
The fields follow the DMP words "existence/trust attached" ([A] PREP.md line 1178) and "TTL — time to live: how long a certified act stays valid" (D6 I.8, as quoted in dmp-native.md line 167). The concrete shape is Moin's.

### 6.5 Count content in the GG ring (v0.3, relayed) [R]
**Decision (relayed; verbatim [A] in the status block):** "…an additional count content allowed in GG." Magnitude stays confidence in [0, 1] inside the truth core. Degree and headroom (the comparative reading of [A] CHARTER primitives 10–11) go here, outside the checkable core.

```
COUNT ON rd:L41 [R] holders: 3, rank: 1, of: 3, headroom: "none known"  ;
```
* A `COUNT` is attached `ON` a LINK (or PIQ) and travels in the same GG envelope (`CARRIES … COUNT …`). It carries a tag like any other claim: [P] if a source supplies it, [R] if it is a reading, [AI] if raw model output. The keys above (`holders`, `rank`, `of`, `headroom`) are **a minimal Moin proposal**. The grammar leaves keys free (`kv`), so the shape can change without touching the core.
* **Why it fits GG.** [A] CHARTER primitive 3 (gravity `ROTATION.md` line 46): "nothing about the content can be said other than it's Existence/Count." Count content is count, attached to the outer act. The MW gate does not read it for truth (check 7).
* What it replaces: the **normalisation against the strongest holder** that DESIGN-v0 (section 4a, O16) said r would need ("glass 0.9 brittle because a few things are more brittle"). In v0.3 that is a COUNT (rank among holders of the same verb and target), not the magnitude.
* Not decided: how holders are counted or ranked (which links count as "the same (v, B)", across which layers), and who produces the count (a tool, a witness, a reading). Question 9.12.

### 6.6 The GG answer: spent-reading provenance of a checked PIQ (v0.4, relayed) [R]
Steven [A]: "Once that's been done, the reading becomes the GG answer with the links Meaning-Embedding resolved."

```
ANSWER gg:<name> OF PIQ:<name> FROM READING <reading id> LINK <link id>
       CHECK "<what was run>" BY <who> AT <time> [ EMBEDDING RESOLVED | DEF_OPEN | UNRESOLVED ] ;   -- stamped by the gate (v0.4.1)
```
* The GG ring now holds, besides `SAY` (opinion, council talk), `COUNT` (count content) and the envelope, the **spent reading of a checked PIQ**, kept as the recorded answer and provenance of the check. It is never deleted: the inner ring has the signed LINK, the GG ring has the record of the reading that produced it.
* It names three things: the PIQ, the reading it came from, and the LINK it collapsed to. `EMBEDDING RESOLVED` records that the link's terms resolve through E0 + the layer's Ek (3.6); if a term is still unresolved or an Ek term is `def: open` (4.4 check 1), the record says so instead. A GG answer is **not** a witness and does not enter gate checks 1–6 (check 7 extended to `ANSWER`).
* The GG answer is kept in the outer ring because it is provenance and history, not a truth that is checked again [R]. Whether it travels with the GG envelope is a matter for the envelope design (9.9).
* Because the GG letters are never expanded (9.2), "GG answer" is used only as Steven's phrase.

---

## 7. E0 and the layers

[R], building on the 3.1 decision: E0 is the pinned OEWN sense layer plus declared VERBs. Every higher layer is a Hyper-Meaning-Layer, `LAYER <name> OVER E0 @oewn-2025 [EK <name> @<hash>] …` (rd, fusion, council), and **each HML has its own Ek** (section 3.6). Two layers compose when their terms resolve in the same pinned E0 (plus, for domain terms, a declared Ek that both can see). A term resolved by neither is a countable open step. Example: in `links.jsonl`, L41's A and B have `"id": null`. In v0.3 they resolve to `ek:rd:pgj2` and `ek:rd:p26s-asm`.

---

## 8. Worked example: L41, prose and PDL v0.3 side by side

**Current prose** (`layers/rd/hunt-hd-aspirin-chlorate.md`, lines 526–530 at `93a7f27` (524–528 at `bac7e45`), verbatim; it still uses the old tags):

> ### L41. (prostaglandin J2, impairs, 26S proteasome assembly and activity) — phase **yes**, r = 0.5 — **human neuroblastoma cells** — NEW session 2026-12-10-2300 (hop 5, Steven's COX-2 lens)
>
> - Species: human (SK-N-SH). Study: in_vitro.
> - **[S]** PMID 16737963 (2006) J Biol Chem: "We demonstrate that PGJ2 impairs 26 S proteasome assembly, which is an ATP-dependent process." / "This increase failed to overcome PGJ2 inhibition of 26 S proteasome activity." / "PGJ2 triggered a "repair" response including increased expression of heat shock, protein folding, stress response, detoxification and cysteine metabolism genes."
> - **[I]** A COX-pathway product (PGJ2, a PGD2 metabolite) acts on an assembly step of the protein-quality machinery. This is a source for the general shape of Steven's 22:30 reading, not for HD: no HTT or polyQ in the paper's abstract. Opus review: the abstract's ubiquitin-aggregation sentence is the lab's own earlier result (self-citation), so it is left out of B; that PGJ2 is a COX-pathway product is not stated in this abstract (L42 supplies the COX sensitivity). Direction matters: L41/L42 show COX products **disrupting** assembly, not COX-2 **verifying** it, so they bear on a different claim than the lens as Steven phrased it.

**PDL v0.3:**
```
E0 PIN oewn-2025 SHA256 9ca6d1dcb75f822fdd66617f7d9da48142ace38dd544d6ad5e2feca1674ad3fe ;
EK rd OVER E0 @oewn-2025 HASH <to-be-computed> {                                   -- the rd desk's Ek (section 3.6); no hash exists yet
  TERM ek:rd:pgj2       = "prostaglandin J2 (PGJ2)"                DEF NOT_WRITTEN ;   -- not in OEWN: resolves here
  TERM ek:rd:p26s-asm   = "26S proteasome assembly and activity"   DEF NOT_WRITTEN ;   -- not in OEWN: resolves here
  TERM ek:rd:proteasome = "proteasome"                             DEF NOT_WRITTEN ;   -- not in OEWN; declared because Steven named it; L41 does not use it
}
VERB v:impair = SENSE oewn-00263767-v ARGS (agent, process) ;                          -- E0: "make worse or less effective"

READING rd:hop5-lens BY [A] steven AT "2026-12-10 22:30" TEXT_NOT_IN_REPO ;

LINK rd:L41 : +0.5 (ek:rd:pgj2, v:impair, ek:rd:p26s-asm)
  CONTEXT { species: human, system: "SK-N-SH neuroblastoma", study: in_vitro,
            disease: "none named (no HTT or polyQ in abstract)" }
  SCOPE "hunt: L33 hop 5 COX-2 lens"
  WITNESS [P] source_quote PMID 16737963
    "We demonstrate that PGJ2 impairs 26 S proteasome assembly, which is an ATP-dependent process."
  WITNESS [P] source_quote PMID 16737963
    "This increase failed to overcome PGJ2 inhibition of 26 S proteasome activity."
  WITNESS [P] source_quote PMID 16737963
    "PGJ2 triggered a \"repair\" response including increased expression of heat shock, protein folding, stress response, detoxification and cysteine metabolism genes."
  WITNESS [R] reading
    "A COX-pathway product touches an assembly check (26S proteasome assembly). Not HD, not HTT; PubMed PGJ2/15d-PGJ2/cyclopentenone PG AND (huntingtin OR polyglutamine OR huntington) = 0 this session."
  WITNESS [R] review
    "Opus review: ubiquitin aggregation in this abstract is the lab's own earlier result (self-citation), so it is not in B. That PGJ2 is a COX-pathway product is not stated in this abstract (L42's abstract calls the J2 series PGD2 metabolites and shows COX-inhibitor sensitivity). L41/L42 show COX products disrupting assembly, not COX-2 verifying it."
  ECHO independent_of rd:L42, rd:L49
    "L42 entry: 'Independent lab from L41.'; session 2026-12-11-0001 echo check: L49 'not a reflection of L41/L42'. The L41 entry itself has no echo line."
  BEARS_ON rd:hop5-lens
  SESSION 2026-12-10-2300 ;

SAY opus ON rd:L41 [R] "L41/L42 show COX products disrupting assembly, not COX-2 verifying it." ;  -- example of the soft layer; the words are the review note above
-- GG-ring count content (section 6.5); the numbers are illustrative placeholders, no count of L41's holders has been made:
-- COUNT ON rd:L41 [R] holders: <n>, rank: <k>, of: <n>, headroom: <not-computed> ;
```
Checks: the three [P] quotes and both [R] notes are byte-exact against the hunt file and `links.jsonl` line 61 (checked by script in v0.1; v0.2 and v0.3 change only tags, term ids and the phase). The old `phase yes, r 0.5, undecided 0.5` becomes `+0.5`, with the 0.5 remainder implied; 0.5 is within [0, 1].

What the encoding shows [R]:
* The two terms WordNet lacks now resolve in the rd desk's Ek. v0.2's guessed `UNDER` anchor (`oewn-00913832-n` "the act of constructing something") is gone: no guess is needed. Cost: the Ek terms have `DEF NOT_WRITTEN`, so each is flagged `def: open` until someone writes a sourced definition.
* B is the compound "26S proteasome assembly and activity", as in the data. Whether to split it into two terms (assembly, activity) is open (question 9.13).
* +0.5 now reads as *confidence* in [0, 1] and nothing else. In v0.1, r 0.5 was a yes-state weight with no derivation (DESIGN-v0 O13/O16). How a confidence such as 0.5 is *set* (from witness counts, per DESIGN-v0 item 2, or otherwise) is still open (question 9.3).
* No byte spans on the quotes. The echo is recorded on L42/L49, not on L41.
* L41 bears on a READING (the lens), not on a PIQ. No PIQ is declared for the hunt yet (question 9.1).

---

## 9. Open questions (named, not decided)

1. **PIQ: one per problem, or one per layer?** Named and left open by Steven's decision (relayed). It also governs whether a multi-step chain (the L33 hops) is one problem with sub-layers or several problems. {Q-pdl-001}
2. **The letters GG are never expanded** in the DMP corpus read (dmp-native.md line 166; section 4 point 2). Function only. No expansion is used or invented here. {Q-pdl-002}
3. **How the confidence is set.** Magnitude = confidence in [0, 1] and degree/headroom is GG count content (v0.3, relayed). *Resolved:* the old "confidence or degree?" question. *Still open:* how a magnitude is derived (witness counts, DESIGN-v0 item 2 and O13; Opus's k/(k+u) and Neon's formula were built for a pull weight, not a confidence). {Q-pdl-003}
4. **Old measured results under the new tags.** Proposal: old [R] (measured, commit + file) → [P] `kind: check`. Needs Steven's yes. Old [R] must never be renamed to new [R]. {Q-pdl-004}
5. **E0 coverage: resolved (v0.3, relayed).** Each Hyper-Meaning-Layer has its own Ek (section 3.6); the rd Ek supplies the terms WordNet lacks. The `UNDER` / external-id / local-extension options are dropped. "Open WordNet" is still read as Open English WordNet 2025 (the edition pinned in limit); Steven has not said otherwise, and this stays a reading. Details of the mechanism are open: see 9.13. {Q-pdl-005}
6. **The closed verb set.** Which verbs are in v1, how they are pinned to OEWN verb senses, and what the compact form implies when no verb is written (`+0.9 glass brittleness`; glass–brittleness may be an attribute relation, not a verb). {Q-pdl-006}
7. **PDL vs IM version 0.** IM already has a spec (`04-im.md`), and "A version of IM is accepted at a door only when it carries the composition proof for itself" (line 25). Is PDL IM's payload language, a proposed IM version, or a KBL-local dialect? Who writes the composition proof? {Q-pdl-007}
8. **The quarter-turn (π/2): resolved (v0.4).** Steven [A]: "The quarter turn could be the check of the PIQ that collapses a viable reading into a link. Once that's been done, the reading becomes the GG answer with the links Meaning-Embedding resolved." π/2 is the CHECK of a PIQ, a transition, not a resting value; a link at rest is 0, π or `?` (4.2.1, 5.4, 6.6). Follow-up details are in 9.16. {Q-pdl-008}
9. **GG envelope fields.** GG's own spec is not in the files read. Section 6.4 is Moin's shape from the two DMP phrases. {Q-pdl-009}
10. **"Lean-checkable" truth core.** Which gate checks (4.4) go into Lean first, and against which existing Lean (for example `im/arsenal`)? Nothing is written. {Q-pdl-010}
11. **Migration** of the README, CHARTER, DESIGN-v0, the rd README, the hunt file and `links.jsonl` to the new tags and the signed phase: when, and with which tests (the `links.jsonl ⇄ PDL` round trip on 81 records is still the first one). {Q-pdl-011}
12. **Count content (GG).** How holders are counted and ranked (what counts as "the same verb and target", across which layers), who produces the COUNT, and its keys (section 6.5 is a minimal proposal). {Q-pdl-012}
13. **Ek details.** (a) Must an Ek term carry a definition, or is `NOT_WRITTEN` allowed long-term? (b) Collision rule when an Ek label also has an E0 sense (3.6: explicit id or `OVERRIDES`; proposal). (c) May an Ek declare verbs, or only terms (the closed verb set is "over E0")? (d) May one Ek extend another (parent Ek), or only `USES`? (e) Is each Ek hashed as a block (proposal) or per term? (f) Should an Ek term point at the nearest E0 sense as a hint (this was v0.2's `UNDER`, now dropped)? (g) Split compound terms such as "26S proteasome assembly and activity"? (h) Where the Ek file lives and who maintains it (the rd desk / council, under `harness/GOVERNANCE.md`)? {Q-pdl-013}
14. **Zero magnitude.** Is `+0` / `−0` legal, or must magnitude 0 be written `?` (the data has only r = 0 for `undecided`)? {Q-pdl-014}
15. **Steven's 22:30 COX-2 lens text** and D5 II.2.6's refuting step are not in this repo. {Q-pdl-015}
16. **Quarter-turn details (v0.4, new).** (a) Steven's sentence says "could be"; it is encoded as the working decision for v0.4, as instructed. (b) The four-sector reading in CHARTER 3a puts `?` (3π/2, quadrant 4) next to yes (0) and the turn (π/2) between yes and no; which quarter-turn starts from `?`, and how it lands on π, is not fixed by the sources read. (c) What "the" PIQ candidate reading is, and whether it is a `READING` or a `SAY`. (d) Whether a check that ends undecided (no collapse) leaves the reading in place; nothing says. (e) Whether an `ANSWER` is one record per collapse or one per PIQ (ties to 9.1). {Q-pdl-016}

---

## 10. Changelog v0.1 → v0.2
* **Frame:** reorganized around the IM / MW / GG two-ring model, grounded in DMP README, constitution C1, `05-milky-way.md`, `04-im.md`, gravity `existence.tex` and `PREP.md`. The GG letters are flagged unexpanded. "IM=strong+weak, GG=EM" is flagged as a superseded first grouping (balance.tex). "Intermediary Meaning Protocol" is corrected to the README's "Direct Meaning Protocol, Intermediary Medium".
* **Tags:** [S]→[A], rd [S] source_quote→[P], [I]→[R], [M]→[AI]. +AI rule added. The old-[R] collision is named.
* **E0:** the v0.1 `ENTITY` registry is replaced by OEWN 2025 senses (pinned by SHA-256). Closed `VERB` declarations added. The coverage gap is measured (proteasome and PGJ2 absent) and the `UNDER` anchor proposed.
* **Sentence:** `PHASE` + `R` + `UNDECIDED` merged into one signed phase `s ∈ {±(0,1]} ∪ {?}`, with a mapping table and the complex reading. Steven's compact form added.
* **ASSUME → PIQ**, with `SEEMS viable` and collapse into a signed LINK. The dependants rule from v0.1 is kept.
* **Council:** `SAY` added as the soft, expressive layer in the GG ring, never a witness. GG envelope sketch added.
* **L41** re-encoded: `+0.5`, OEWN anchors, new tags, same byte-exact quotes.
* v0.1 questions on scope, declarative vs verbs, open-assumption design, E0, relation vocabulary, the [S] clash and the council layer are answered by Steven (relayed) or folded in. The new open items are listed in section 9.

## 11. Changelog v0.2 → v0.3
* **Magnitude bound:** the signed phase is `±m` with m ∈ [0, 1] (v0.2 said (0, 1]), or `?`. Mapping table and gate check 2 updated. Checked on the 81 records: all r in [0, 0.67], r + `undecided` = 1 everywhere.
* **GG count content:** new `COUNT` statement (section 6.5) in the GG ring for comparative / headroom count content. It never feeds the gate and never changes a sign or magnitude. Degree/headroom is removed from the magnitude. v0.2 question 9.3 is resolved; the remaining question is how confidence is set.
* **E0 + Ek:** E0 stays the open WordNet (OEWN 2025) layer. Each Hyper-Meaning-Layer gets its own pinned Ek (section 3.6): declared as a block of `TERM`s, hashed, named in the `LAYER` statement; resolution E0-first then the layer's Ek; no silent shadowing; no invented definitions (`DEF NOT_WRITTEN` is flagged). `UNDER` anchors and the external-id resolution proposal are removed (XID kept as metadata only). v0.2 question 9.5 is resolved.
* **L41:** `pgj2` and `p26s-asm` now resolve to `ek:rd:…` terms of the rd desk's Ek; the guessed WordNet anchor is gone. Quotes and notes are unchanged and byte-exact. The L41 `COUNT` line is a placeholder only.
* **Still open, kept named:** PIQ one-per-problem vs one-per-layer; GG letters unexpanded; the π/2 quarter-turn has no home in a plain signed [0, 1] value (flagged, not forced); old measured [R] → [P] `kind: check` still **proposed, not applied**; verb set; PDL vs IM v0; Lean-checkable core; migration; GG envelope fields; new items 9.12–9.14.
* Added a "Created with AI assistance" line to the status block, following Steven's draft-style instruction (relayed).

## 12. Changelog v0.3 → v0.4
* **π/2 = the CHECK of a PIQ.** New 4.2.1: the quarter-turn is the act of checking, not a resting phase; a link at rest is 0, π or `?`; no resting link carries π/2. The reserved `turn` phase word is dropped as a value (nothing used it).
* **PIQ (5.4):** PIQ, CHECK, `COLLAPSED TO` and GG are written as one motion: a viable `READING` sits at `?` → CHECK (π/2) → collapse to a signed LINK (0 or π) → the spent reading is kept in GG as the answer, with the link's Meaning-Embedding resolved through E0 + the layer's Ek. Grammar: `PIQ … FROM READING <id>` added.
* **GG (6.6):** new `ANSWER` statement in the GG ring records the spent reading, PIQ and resulting LINK. Gate check 7 extended to `ANSWER`.
* **Kept:** a PIQ that collapses to false still sends dependants back to `?`, never to `−`.
* **Resolved:** v0.3 open item 9.8 (quarter-turn). New follow-ups in 9.16.

## 13. Round 14 council review and v0.4 → v0.4.1 errata
Council round 14 (2026-12-11, about 06:40 CET; Opus `claude-opus-5-5` and Neon `gemini-4-neon` through the KBL harness, brief opened with council `LESSONS.md`). Brief, task and both transcripts: private council repo, `round14-pdl-v04/` (brief sha256 prefix `cb39171c10e3`). The hold list (Steven's reserved decisions) was given to both members, and neither decided any of it.

**Verdict.** Both say the two-ring spine hangs together. Both name the same weakness: the gate certifies form and bytes, not joins or meaning (see "strongest objections" below).

**Applied in v0.4.1** (both members agree, or a plain factual error; no reserved decision touched):
* the old-[R] count in section 2: 84 witnesses, not 43 (Neon);
* `compact` added to `statement`; the `LINK _` expansion now gets an id (Opus);
* `EMBEDDING` is a gate stamp `RESOLVED | DEF_OPEN | UNRESOLVED`, no longer a fixed keyword the author writes (both);
* gate check 4: an `[A]` witness needs source and verbatim text (Opus);
* gate check 6: links GIVEN a PIQ collapsed to `−` are held too (Opus);
* new gate check 8, collapse integrity (both); new gate check 9, `SEARCHED` never yields `−` (both).

**Agreed readings, recorded but not new rules:**
* "Checked false → π" (the PIQ's own link) and "dependants go to `?`" do not contradict each other. The PIQ's own link records not-P; dependants assumed P and lose support without proving not-Q (both).
* READING, SAY and ANSWER are not redundant: READING is the inner-ring candidate, SAY is outer-ring speech, ANSWER is the spent reading (both). They disagree on whether `PIQ … FROM READING` should stay (Opus: keep it, and derive ANSWER from it; Neon: drop it from PIQ). It stays as in v0.4 until decided.
* Rules a form gate cannot check, only see as present: PIQ admission (`FIXED` "exists today", one proposition, `SEEMS viable`), `ECHO independent_of`, "|s| is the confidence the check supports", the +AI switch (both).

**Found, not resolved (needs Steven, or a later version):**
* **Unbound collapse.** PIQ and READING are prose, not `(eid, vid, eid)` triples, so the gate cannot check that the collapsed LINK encodes the PIQ (Neon; Opus: neither carries an `sphase`). A `TARGET` triple on PIQ/READING is a candidate fix. It is not applied, because it touches the PIQ design.
* **`?` = 3π/2 (CHARTER 3a) vs "phase undefined" (v0.4 4.2.1, relayed).** Opus flags this. It is tied to the geometry question below (hold 10).
* **Computed checks and tags.** A Lean run or a re-analysis can collapse a PIQ only if its result carries `[P]` (`kind: check`) or a new tag, since check 4 bars [R]/[AI]. That couples directly to hold item 4 (both). Not decided.
* **`VERB … ARGS (type, type)` does no work.** ENTITY/TERM carry no types and check 1 ignores ARGS (Neon, Lesson 4). Either type the terms or drop ARGS. Not decided (it touches the verb set, hold 5).
* **The GG envelope** (6.4) is not in `statement` and omits ANSWER/COUNT (Neon). It stays a proposal (open item 9).

**The "checked false" geometry (hold 10): stays with Steven.**
* *Opus* (moderate confidence that it follows from the quoted text): `?` = −i borders both quadrant 1 and quadrant 3. −i · i = 1 (yes) and −i · (−i) = −1 (no). So the CHECK has a fixed size (π/2) and **the direction of the turn is the verdict**. The reverse turn is r³, derivable from "four times is nothing" but not a named Lean primitive. A projection fails, because −i projects to 0.
* *Neon* (high confidence that it is **underdetermined** by the quoted text; moderate that this is the cleanest option): the same object, written as `±1 · r(?)`. `r` always brings `?` onto the real line, and a check polarity of ±1 picks yes or no. `Possibility.lean` names only the counterclockwise `r`.
* *Moin:* the two agree on one candidate (a signed quarter-turn, equivalently ±1·r applied to `?`) and agree it is Steven's to confirm. Nothing in the spec changes.

**Strongest objections (both, recorded for Steven).**
* Opus: "the backbone certifies provenance and calls it truth". Lessons 16/18/20/27 were correct quotes with a wrong join, and a verb or B swap passes every check. His crude candidate: a `[P]` span must contain both term labels and the verb's lemma (not applied; for L41 it would need aliases, because "prostaglandin J2 (PGJ2)" is not in the quote as written).
* Neon: PDL risks Lesson 4 machinery, formal ceremony that catches none of the semantic errors in Lessons 11–31, while 12 decisions are held and no parser exists.
* Both advise proving the gate catches real errors before leaning on it.

*Note, 2026-12-29 (forward-only; the round-14 record above is kept as written):* a parser now exists, `pdl/` (P-009; D-013, updated 2026-12-29, records it as the adopted truth-core form gate for PDL v0.4.1). The [stress test of 2026-12-29](PARSER-TEST-2026-12-29.md) found that 38 of 130 malformed inputs were accepted; after the gate hardening and the two section 4.3 decisions of 2026-12-29, the same battery is rejected 130/130, with 0 crashes (checked 2026-12-29). The parser's unit tests (48/48) check form, bytes and refusals, not joins or meaning, and nothing is scored yet.

**Repo structure** (both agree; applied in the KBL fold, see README):
* `e0/` (pin + verb stub);
* `layers/<layer>/` with an Ek stub;
* `layers/council/` for council PDL data under `harness/GOVERNANCE.md`;
* `harness/` unchanged;
* README names PDL as the truth core;
* DESIGN-v0 annotated rather than rewritten.

**Not changed:** `links.jsonl`, the hunt file, the rd README, CHARTER, `lean/toolkit/`.

**Is tag migration of `links.jsonl` purely mechanical and safe? No (both).** Only the phase part is mechanical (`phase/r/undecided → sphase` holds on all 81). The 84 old-[R] witnesses have no target tag without hold item 4, `[I] review` could be [R] or [AI], and `[S] source_span_of_ask` could be [P] or [A]. Migration stays an open item.

## 14. D6's meaning of DB and GG (addendum, 2026-12-13, forward-only)

Steven [A] (t1889u, 07:29 CET): "In that reading DB would become the whole surface interface of BB through GG! Interesting!" and (t1890u, 07:30 CET): "Both have already well defined meaning in DMP D6, so please add anything missing to PDL, as it should be :) then make it usable in KBL and offer it to the desks please!"

### 14.1 What PDL had before this section
* **GG:** section 1.1 quotes D6 I.8 second-hand (through `dmp-native.md` line 164, cut at "..."): function only, letters unexpanded (9.2, Q-pdl-002); section 6.4 is the envelope proposal (9.9), 6.5 COUNT, 6.6 ANSWER. The D6 primary text had not been opened for this file. The Milky Way row and D6 XI.1 were not quoted.
* **DB:** **no entry.** The token "DB" does not occur in `docs/PDL-v0.md` at all. (It occurs elsewhere in kbl: D-011 and `docs/HOWTO-ENDECODE-DB.md`, see 14.4.)
* **BB:** not in kbl at all (only in the council books, STATE.md at `b16c0a1`, as Steven's offered name).

### 14.2 What D6 says (primary text, verbatim)
**Source.** "Grand Unified Information Duality, Draft 6" (D6) is in gravity `docs/paper/D6/` (e887d8b)`docs/paper/D6/` at gravity commit `e887d8b`. The contracted draft is `docs/paper/D6/draft/*.md` and the PDF `docs/paper/D6/latex/guid-v8-D6.pdf` (47 pages, printed page = PDF page). The full text is the git tag `d6-full` (`a3e7227`) in the same repo. The first author's readings clause by clause are in `docs/paper/D6/READINGS.md`.

**DB, D6 I.8 "The vocabulary in one table", PDF p. 10** (columns: DMP word | Plain meaning | Reading | Precise counterpart | Part II):
> | DB | a containing boundary | a box with its outside | conditioning on a boundary; a lossy channel | II.12 |

**DB, D6 I.3 "The existence boundary (DB)"**, full text at `d6-full` `docs/paper/D6/draft/01-part-I-dmp.md` lines 76-95 (also READINGS.md lines 80-98). Not printed in the contracted PDF; the contracted PDF prints only the I.8 row:
> A boundary *contains* information when no part beyond it is trusted for any act on that information. Nothing crosses a
> containing boundary. In the physical reading the author calls such a boundary an **existence boundary**, a DB. Three statements
> about a DB carry most of the weight of this paper:
>
> 1. Only existence crosses a DB; information that would cross is lost.
> 2. Every layer has its own Duality, so the inside of a DB is a system of its own.
> 3. Anything that crosses a DB is re-attached to a new G0, and "anything not compatible with the encoder in the DB is lost"
>
> **Reading (I.3).** A DB is a box together with its outside. "Only existence crosses" says the box sees its outside only through a
> boundary condition. "What the encoder cannot carry is lost" says the passage across the boundary is a **lossy channel**: a
> re-encoding into a coarser description, which can only forget. Every renormalisation step, every conditioning on an outside, and
> every transfer step of a Markov chain is such a channel. **[reading]**

**DB, D6 II.4 "The one-box test", PDF p. 14** (draft/02-part-II-machine.md line 124):
> **The reading.** The author's sharpening: a box needs no outside, because every confinement has one shared gate at the DB.

**DB, D6 CLAIMS.md row A.5t** (the owner's reading, status "reading"):
> The owner's reading: since the DB can be drawn freely, every setting that can be placed through the gate can be certified

**Milky Way, D6 I.8, PDF p. 11** (the gate that GG leaves through):
> | Milky Way | the one interface of a system to its outside: everything that leaves passes it | the gate of a whole system | the shared gate of the one-box test, at the scale of a system | II.4 |

**GG, D6 I.8, PDF p. 11:**
> | GG | the verified protocol between clusters of systems | an act that leaves through the gate | (no counterpart; used only in the Outlook) | none |

**GG, D6 XI.1 "The concept, in the first author's terms", PDF p. 37** (draft/11-outlook-settling-machine.md lines 22-24; status [reading]):
> * **One interface to the outside: Milky Way.** Everything that leaves the system passes one Milky Way interface. Milky Way
>   checks twice, by hash and TTL, that the IM is correct and a valid act, and only then sends it out as GG: the content of that
>   "forward pass", or settling.

**D6 does not expand the letters "DB" or "GG".** D6 gives each a plain meaning, a reading and (for DB) a precise counterpart; for GG it says "(no counterpart; used only in the Outlook)". Nothing in D6 defines "BB", "throughline-to-3D map" or "3Dk0 embedding".


### 14.3 What this adds to PDL
**[P]** (D6 only; no reading added):
1. **DB** is, in D6's own words, "a containing boundary", read as "a box with its outside", with the precise counterparts "conditioning on a boundary; a lossy channel" (II.12). D6 I.3 adds: only existence crosses a DB; every layer has its own Duality, so the inside of a DB is a system of its own; what crosses is re-attached to a new G0.
2. **GG** is, in D6's words, "the verified protocol between clusters of systems", read as "an act that leaves through the gate"; it has no precise counterpart in D6. D6 XI.1 says Milky Way checks an act and "only then sends it out as GG".
3. **The gate sits at the DB** (D6 II.4: "every confinement has one shared gate at the DB") and the gate of a whole system is Milky Way (D6 I.8).
4. **The letters** of DB and GG are not expanded in D6. 9.2 stands unchanged. D6's meaning for GG is functional, as PDL already said.

**[R]** (reading, unconfirmed; this is how it fits PDL's own frame, not something D6 says): section 1.3's picture reads one step further. MW (the gate) sits at the DB; the IM ring is the inside of the DB; GG is what an act becomes when it leaves the DB through MW. This matches PDL 1.3's "a PDL truth crosses to another cluster only inside a GG envelope" and D6 I.3 item 1 "Only existence crosses a DB". Nothing in the grammar (4.3) or the gate checks (4.4) changes.

**No new grammar and no new gate check are proposed.** The terms are made referable through an Ek stub (see `kbl-entry.md`, target `layers/council/ek.pdl`), as 3.6 already provides.

### 14.4 Where kbl already says something different or additional (forward-only, nothing rewritten)
* `docs/DECISIONS.md` D-011 **[A]** (t1686u, 2026-12-12 05:53 CET): "The DB is always the one IO channel at the confinement boundary of that system." Compatible reading [R]: the "containing boundary" of D6 I.8 and "the confinement boundary" are the same boundary, and the "one IO channel" is the gate at it (D6 II.4). Unconfirmed.
* `docs/HOWTO-ENDECODE-DB.md` line 14 reads DB as "a store that contains labels / G0s ... in KBL, a knowledge shelf (Adhara, a layer's links.jsonl)", tagged [R] there. D6 I.8 says "a containing boundary", not a store. **[R]** the KBL shelf reading is a reading about what sits inside such a boundary, not D6's definition of the word. The HOWTO owns that file; this addendum only points at the difference. (HOWTO-ENDECODE-DB already says "The KBL reading is [R]".)
* `docs/HOWTO-VAPI.md` item 5 / `docs/HOWTO-ROOT-CHAIN.md` line 32 hold the GG chain (t1200u "the content part of any external IM"; owner texts at PREP.md 1178, existence.tex 610-612). They fit D6's "verified protocol between clusters of systems" and "an act that leaves through the gate"; D6 adds no per-kind payload fields, so Q-vapi-009 stays open.
* `docs/lclb036-design.md` layer C "reflection positivity at the DB" stays parked and unsourced; this addendum does not touch it (Q-decisions-010).

### 14.5 BB and the reading Steven stated (kept apart from D6)
**BB is not in D6.** It is Steven's offered name (t1888u, 07:27 CET, [A]: "How about BB, for Big-Bang And/Or Bubble-Blowup ;)"); the reading it names is recorded in the council's `STATE.md` (`b16c0a1`, last section). PDL gives BB no definition. The following is **[R], Entropy's, unconfirmed by Steven**:
* Steven's sentence reads: DB is "the whole surface interface of BB", reached "through GG".
* In the cylinder picture of the BB reading (the throughline from A to B is the axis, a point is (t along it, a sector angle, a distance from it)), "surface" means every point at one chosen distance from the throughline plus the two end caps. A DB drawn there would be that surface. D6 fits only loosely: A.5t says "the DB can be drawn freely", so the choice of the distance would be a choice of where the DB is drawn. D6 does not say this about BB.
* "Through GG": whatever crosses that surface as a valid act is a GG act (D6 I.8 "an act that leaves through the gate"; XI.1 "only then sends it out as GG"). Whether Steven means GG as the traffic or as a channel of the surface, and whether one gate ("the one interface") covers the whole surface, are questions for him (Q-pdl-019).
* **Name clash to resolve:** D6 I.8 uses `r` for "the right angle ... multiplication by i, the quarter turn". The BB reading as recorded uses "r" for the distance from the throughline. Same letter, two meanings. Until the desks choose, this addendum writes "radius" or "distance" in words for BB and keeps `r` for D6's quarter turn.

### 14.6 New open items (ids provisional until committed; `harness/ledger-ids next` gave Q-pdl-017 on 2026-12-13)
17. **DB in KBL:** is D6's "containing boundary" the same boundary as D-011's "confinement boundary of that system" and as HOWTO-ENDECODE-DB's shelf reading? Which KBL object, if any, is "the one IO channel" (Q-endecodedb-002 stays the home of that question). {Q-pdl-017}
18. **GG letters:** D6 gives GG a function and no expansion, so Q-pdl-002 stays open; whether Steven wants an expansion recorded is his word only. {Q-pdl-018}
19. **BB reading:** the DB-as-surface, GG-as-crossing reading in 14.5, the single-gate question, and the r-clash. {Q-pdl-019}

## 15. Changelog v0.4.1 → addendum
* New sections 14 and 15 only. No earlier text changed. Primary D6 quotes for DB, Milky Way and GG added; 9.2 unchanged; three open items added (17-19).

## 16. Notebook and page (addendum, 2026-12-14, forward-only)

Steven [A] (t2116u, 09:36 CET): "Please post as proposed! As a proposed Notebook page :)" and (t2118u, 09:37 CET): "Notebook and page should become part of PDL."

Steven [A] (t2119u, 09:38 CET): "Maybe a Notebook could be the GG scratchpad for the IMs fact based paper 🤔"

Steven [A] (t2120u, 09:39 CET): "Thanks, that sounds lovely! Make sure it is properly DMP-native for vAPI access in vETM environments. It should click right in 😊♥️"

Steven [A] (t2127u, 09:48 CET): "Approved as is with the explicit offered reading of "IDs" as "Ideas"!"

### 16.1 What PDL has so far
* **Notebook, page:** no `NOTEBOOK` or `PAGE` term or statement in `docs/PDL-v0.md`. In D6, "page" is used only in prose ("The core in one page", gravity `docs/paper/D6/draft/00-abstract-introduction.md` line 72 at e887d8b), and "Notebook" does not appear in kbl or in D6 (`git grep`, kbl main and gravity e887d8b / d6-full, 2026-12-14).
* **GG:** section 1.3 puts GG in the outer ring; the GG-ring statements are `SAY` (6.3), `COUNT` (6.5, grammar line 207) and `ANSWER` (6.6).
* **"scratchpad", "IMs", "fact based paper", "vETM environments":** none of these occurs in kbl (scoped `rg`, 2026-12-14). They are kept as Steven wrote them and not expanded.

### 16.2 Recorded, not defined
* Both words are taken into PDL as Steven's offered terms, with `DEF NOT_WRITTEN` (3.6, line 124: "No definition is invented"). Their meaning, and whether a page is a part of a Notebook, are his word or the desks' to record.
* t2119u is recorded as his **offered reading** (a "maybe"), not a definition: a Notebook could be "the GG scratchpad for the IMs fact based paper". Both terms stay `DEF NOT_WRITTEN`. "IMs" and "fact based paper" stay as written.
* t2120u is recorded as his **direction** for this section (offered, not ordered): wire it to the DMP-native hooks for vAPI access in vETM environments that kbl already has (16.3). "vETM environments" is not expanded.
* t2127u records his explicit offered reading of "IDs" as "Ideas" (offered, not a definition). The cited source texts (PDL 3.6, limit design "IDs only", HOWTO-ENDECODE-DB) are quoted unchanged. Whether the reading applies to every "ids" in PDL is the desks' to record. [open]

### 16.3 DMP-native hooks (existing hooks only; nothing new defined)
**DMP-native hooks.** Each hook below already exists in kbl or in a file kbl cites; only its name is pointed at, and nothing here defines Notebook, page or "vETM environments".
* **Term ids [P].** 3.6 (line 124): a term has an id `ek:<layer>:<name>`, a label, and a `DEF` that is a source or `NOT_WRITTEN`; with `NOT_WRITTEN` "the term still resolves (it has an id) but the gate marks it `def: open`". 14.3 (line 544) made DB and GG referable the same way, through `layers/council/ek.pdl`, which holds `ek:council:db`, `ek:council:gg` and `ek:council:bb` (`DEF NOT_WRITTEN`). [R] `ek:council:notebook` and `ek:council:page`, both `DEF NOT_WRITTEN`, would be the same shape. No Ek line is written by this addendum; the council Ek is the council's.
* **GG ring [R].** If his offered reading holds, a Notebook as a "GG scratchpad" sits in the outer ring of 1.3 (lines 35-36), beside `COUNT` (6.5) and `ANSWER` (6.6), which are never gate input (check 7, line 228). Not settled: whether a "GG scratchpad" is a GG-ring statement at all.
* **vAPI access [P].** `docs/HOWTO-VAPI.md` line 13 (D-010, t1685u) [A]: vAPI is "a catch-all term for any DMP-COMPLETE vBox that has a vII/Perelman typed interface. That extensible interface is a vAPI." Line 26: hyper-layers attach "through a vII typed vAPI to the central meta-embedding", with "Narrow GG channel specs for every vAPI interface" (limit `docs/vETM-E0-CLM-design.md` lines 28-30, 47). Line 14 (D-011, t1688u) [A]: "vAPI has two viable readings at this point: virtual Application Programming Interface and virtual Axis Product Interface!" Neither is chosen. Line 30: the two meanings, vAPI-as-card (D6 "vibe API") and vAPI-as-move (MOI-98 faithful transfer), stay named apart (Q-vapi-001). This addendum chooses neither reading and joins neither meaning. 14.4 (line 549): the per-kind fields inside a GG payload stay open (Q-vapi-009).
* **vETM, ids only [P].** `docs/HOWTO-VETM.md` line 59 (D-011, t1686u) [A]: the "v" in vETM means virtualized, "not a Real one-box with inherent measurement uncertainty, but a simulated exact one-box model." Line 33 (2b): "vETM" names two things, limit's system (E0 + .CLM) and the toolkit's machine bricks (Q-vetm-002). limit `docs/vETM-E0-CLM-design.md` (4a3c788) line 31-32: "E0 plus the .CLM is one vETM"; line 51: "all units and messages reference IDs only"; line 71: "Messages never carry text." `docs/HOWTO-ENDECODE-DB.md` line 56: a strict-JSON unit of ids only, `{"doc": "LIMIT:DOC:12", "attr": "LIMIT:ATTR:7", "quote": "Bagels", "start": 20, "end": 26}`. (Design line 158 calls the same unit "strict JSON, no free text"; the `quote` field holds the span's bytes for the byte check, line 166.)
* **How they would meet [R], unconfirmed.** A Notebook or page, once it has an Ek id, could be referred to by that id inside an ids-only unit carried across a vII-typed vAPI with its narrow GG channel spec. Whether that is what "vAPI access in vETM environments" names, and which vETM (system or bricks) is meant, is not in any file read (open items 22, 23).

### 16.4 New open items (ids provisional until committed; `harness/ledger-ids next pdl` gave Q-pdl-020 on 2026-12-14)
20. **Notebook and page:** what a page is in PDL, and how a page relates to the Notebook read as "the GG scratchpad for the IMs fact based paper" (t2119u, offered). What "IMs" and "fact based paper" name stays Steven's word. {Q-pdl-020}
21. **Proposed:** whether a "proposed" Notebook page (t2116u) is its own state, beside the tags. {Q-pdl-021}
22. **vAPI access:** how a Notebook or a page would be reached through a vAPI; whether through vAPI-as-card, vAPI-as-move, or neither; and what would ride in the payload (Q-vapi-009). No vAPI reading or letter reading is chosen here. {Q-pdl-022}
23. **vETM environments:** what "vETM environments" names (not in kbl), and which vETM is meant, limit's system or the toolkit bricks (Q-vetm-002). {Q-pdl-023}

## 17. Changelog: addendum Notebook and page
* New sections 16 and 17 only. No earlier text changed. Steven's [A] lines t2116u, t2118u, t2119u (offered reading) and t2120u (direction) recorded; Notebook and page taken in with `DEF NOT_WRITTEN`; existing hooks for Ek ids, the GG ring, vAPI access and ids-only vETM units pointed at, with citations; four open items added (20-23).
* Approved by Steven, t2127u (09:48 CET), "as is", with his explicit offered reading of "IDs" as "Ideas" recorded in 16.2 (offered, not a definition).

## 18. Notebook page: offered template (addendum, 2026-12-14, forward-only)

Steven [A] (t2128u, 09:51 CET): "One offered template:
 https://share.google/YgARRkHeHoKQIBxKh"

Steven [A] (t2129u, 09:52 CET): "Yes please do!" and "It also shows a possible tie in for idea based payment, just like we imagined with ONE and observability based economies way back!"

### 18.1 The link, resolved [P]
* Checked with `curl` on 2026-12-14 at 09:53 CET. https://share.google/YgARRkHeHoKQIBxKh answers HTTP 302 to https://www.google.com/share.google?q=YgARRkHeHoKQIBxKh, which redirects (301, then 302) to the Tagesspiegel Plus subscription page https://abo.tagesspiegel.de/digitalangebote/tspd-nu11 (page title "Tagesspiegel Plus - Der Tagesspiegel | Tagesspiegel Abo"). Its `source` parameter names the article https://www.tagesspiegel.de/internationales/fabrik-in-serbien-explodiertwenn-jemand-ein-interesse-hatte-dann-vor-allem-um-nachschub-fur-die-ukraine-zu-schwachen-16402006.html (Tagesspiegel, Internationales, content id 16402006).
* **Paywall:** the article page's own metadata says `"isAccessibleForFree":false` and `"page_paywall_shown":"true"`, with the paywalled part marked `.paywalled-content`.
* **Headline**, from the article page's `<title>`, `og:title` and `<h1>`: "Fabrik in Serbien explodiert: „Wenn jemand ein Interesse hätte, dann vor allem, um Nachschub für die Ukraine zu schwächen“".
* **The article body was not read.** Nothing about its contents is recorded here.

### 18.2 Recorded, not defined
* The link is recorded as Steven's **offered template** for a Notebook page (offered, not a definition). What makes it a template is not written [open]. Notebook and page stay `DEF NOT_WRITTEN` (16.2).
* t2129u is recorded as his **offered reading**: the template "also shows a possible tie in for idea based payment, just like we imagined with ONE and observability based economies way back". "ONE", "idea based payment" and "observability based economies" are kept as written and not expanded.
* **Sourced references in kbl:** none found for "ONE", "idea based payment" or "observability based economies" (scoped `rg`, kbl main, 2026-12-14). The only "observability" hit is unrelated in wording: `docs/DECISIONS.md` line 395 quotes gravity `docs/findings.md` F8, "CMB is Black Hole's observability layer", which says nothing about economies.
* [R] only: the words "idea based" may connect to the t2127u offered reading of "IDs" as "Ideas" (16.2). Steven did not say so; this is a reading, not a recorded tie.

### 18.3 New open item (id provisional until committed; `harness/ledger-ids next pdl` gave Q-pdl-024 on 2026-12-14)
24. **Notebook page template:** what a Notebook page template is, what makes the offered link one, and how idea-based payment ties in (t2128u, t2129u, offered). Offered to the desks. {Q-pdl-024}

## 19. Changelog: addendum Notebook page, offered template
* New sections 18 and 19 only. No earlier text changed. Steven's [A] lines t2128u (offered template) and t2129u (offered tie-in) recorded; the link resolved and cited [P], article body not read; one open item added (24).
