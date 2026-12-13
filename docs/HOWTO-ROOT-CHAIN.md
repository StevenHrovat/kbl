# The DAG-like root chain: one root, layers that point one way, one door each

Status: **draft, 2026-12-11, for Steven's review.** Created with AI assistance. One self-contained how-to in a series of five (section 8). This is the frame the other four hang on: vAPIs, vIIs, the de/encoder at a DB and (v)ETMs all describe something that happens *on* this chain.

**Tags used here** (the repo's tag set, decided by Steven 2026-12-11; PDL section 2): **[A]** Steven's own words, verbatim, with source; **[P]** a paper-like, checkable source (a spec file, a Lean statement, a commit); **[R]** a reading, not yet confirmed; **[AI]** raw model output. **[S]** is the legacy tag of older files (Steven's words, quoted *or closely paraphrased*, often relayed from chat); an [S] quoted here keeps its source. "Relayed" means the words reached the file through Moin/Entropy, not from Steven's own hand.

Steven, chat, 2026-12-11 **[A]** (t1499u, relayed to this executor): "vAPIs, vIIs, (v)ETMs, the de/encoder mechanism at a DB, and the DAG like root chain should all get easily digestible how-to's, since they are our bread and butter! In KBL, PDL, and the desks/fleet!"

## 0. Words you need (short glossary)
* **Root chain**: DMP's name for how the four root repositories hold each other (section 1a). The phrase "DAG-like" is from Steven's t1499u ask only (flag 5.1).
* **E0**: the shared root meaning layer; in KBL, Open English WordNet 2025, pinned in `e0/pin.pdl`.
  * **Update 2026-12-11 (t1669, Steven's [A] direction, relayed; [DECISIONS.md](DECISIONS.md) D-006):** E0 = DMP.YM. The gloss above (Open English WordNet 2025, the "Net" meaning layer) relocates to a new layer **MW0**, standing for both "Milky Way" and "Meaning Web". **[open]** MW0's definition and the wiring of the x0-layers to it: "one of the main hard parts to properly connect through IM and GG". `e0/pin.pdl` is not rewired and the pin is not changed by this note.
* **Ek**: one layer's own extra vocabulary on top of E0, one per hyper-meaning-layer (rd, pnp, ...).
* **GG door / GG channel**: the one narrow, checked opening through which a layer talks to the root (section 1b). The letters GG are never expanded in any source read.
* **vAPI**: the interface that moves an object across a door (see [HOWTO-VAPI.md](HOWTO-VAPI.md)).

## 1. What it is, in sourced words
Two sources use "root" at two scales. Both are quoted; how they are one rule is a reading (section 2).

### 1a. The root chain of the root repositories
StevenHrovat/dmp `00-preamble.md`, section "The root chain" (dmp `4400cce`, lines 81-113):
* **[P]** (the DMP text, line 87): "Each is complete in itself, and each depends only on the ones before it, in one direction".
* **[P]** (lines 89-95, the four rungs, abridged by line): "**DMP stands singular.** It depends on nothing." / "**Gravity** holds the version of DMP it is based on." / "**IM** holds DMP and Gravity in the versions it is intended for." / "**CM** holds everything it needs to be axiomatically sound: DMP, Gravity and IM in the versions it is built against".
* **[P]** (lines 97-101): "To hold a repository is to carry a byte-for-byte copy of it in a folder of its own, next to a pin: the source repository, the commit, the version, and a sha256 over its files in ordinal path order. A copy that no longer matches its pin is refused by the gate. Nothing ever points back up the chain".
* **[A]** the owner, 2026-10-26, quoted in the same section (lines 103-108): "DMP is the ultimate abstraction layer between information layers and how they interact, as well as how their interaction shapes the VIBE field through interconnected layers of separate information types. If something can be broken down to a layer or a sublayer of other information, it should be done that way. Everything should be complete in itself. DMP stands singular. Gravity has the DMP version it is based on in its repo. IM has DMP and Gravity in the version it is intended for. CM contains all that is needed for it to be axiomatically sound. This seems logical for me and also fulfils the Event Horizon guarantee."
* Status of that section (line 110-113): "stable since DMP 0.9.4", "Enforced by: none yet".

### 1b. The meaning root E0 and the layers on it
* **[S]** limit `docs/vETM-E0-CLM-design.md` (branch `dmp-layered`, `57321ca`), line 41: "one central 'meaning space' is at the root" ("just like with GRH and the reals", relayed chat 2026-12-09).
* **[S]** same file, lines 28-30: hyper-layers attach "through a vII typed vAPI to the central meta-embedding", "each Hyper-Layer attaching ... to the root" (t1205u; the words "in parallel" / "side by side" are the paraphrase relayed by Moin, line 42).
* **[S]** limit `docs/run3-preregistration.md` line 10 (Steven, 2026-12-09, relayed): "The GG-Channel is the one door per layer to the root E0 ETM."
* **[S]** limit `docs/vETM-E0-CLM-design.md` line 47 (t1199u): "Narrow GG channel specs for every vAPI interface". Line 46 (t1200u): GG = "the content part of any external IM, so the thing that survived rotation (in binary just dropping the leading 0), so complex multiplication with another part".
* **[A]** `docs/PDL-v0.md` status block (chat, 2026-12-11, relayed verbatim): "The E0 gets enhanced with a custom Ek for each Hyper-Meaning-Layer, like the RD desk."
* **[A]** `vapi/README.md` line 14 (branch `moin/vapi-v0.1`, `0ada104`; chat 2026-12-11, t1485u): "Your reading is good! It's basically whenever we need to move any Ek and E0, so any Perelman typed/vII interface."
* **[A]** `docs/BLANK-METHOD.md` (chat, 2026-12-11), about BLANK: "It's the main reduction of the meaning and absurdum that we use to tie the Ek meaning hyper layers together! ♥️"
* **[A]** gravity `docs/guid-v9/drafts/d6-claim09/ROTATION.md` line 46 (`e887d8b`): "What is transported by GRH is the dimensionless integer content. As in any DMP system, nothing about the content can be said other than it's Existence/Count. This is why the en/decode needs to have a base E0 meaning embedding to map to."
* **[S]** gravity D6 glossary (`docs/paper/D6/draft/01-part-I-dmp.md` line 43): "GG | the verified protocol between clusters of systems".
* **[P]** `e0/pin.pdl`: `E0 PIN oewn-2025 SHA256 9ca6d1dcb75f822fdd66617f7d9da48142ace38dd544d6ad5e2feca1674ad3fe ;`

### 1c. The word "DAG"
No source read uses "DAG" for either chain. The DAG hits in the corpus are other things: the Lean dependency-graph exports (`dag/CHAIN.md` in gravity's guid-v9 drafts) and dag-like proof systems (gravity `docs/unified/NP-LIFTING.md`). Reading t1499u's "DAG like" as "directed, acyclic, every edge pointing toward the root" is **[R]**.

## 2. How it works
**[R]** One rule at two scales: *everything depends only on what is nearer the root, and nothing points back up.* Each rule below names where it comes from.

1. **One direction.** Repos: "each depends only on the ones before it" (1a). Meaning: an Ek extends E0 "with that vocabulary and with nothing else" and "does not touch E0 and never edits a WordNet sense" (PDL 3.6, itself [R]).
2. **Pinned, so a copy can be checked.** Repos: commit + sha256, a mismatching copy "is refused by the gate" (1a). E0: the SHA-256 pin above. Ek: a `HASH` that names the E0 pin it was written against, `EK rd OVER E0 @oewn-2025 HASH ...` (PDL 3.6; no Ek hash is computed yet).
3. **Layers side by side, not stacked.** In the vETM design every spoke attaches to E0 in parallel; "A spoke never receives another spoke's output" (limit vETM design line 28-29, marked [S] there, the hub-and-spoke shape [I]).
4. **One door per layer.** Everything a layer sends to the root passes its GG door (1b). Inside, the door is a narrow channel spec per vAPI (1b, t1199u). How "one door per layer" and "specs for every vAPI interface" fit together is open (5.3).
5. **Resolve toward the root.** PDL 3.6 [R]: a surface label resolves in E0 first, then in the layer's own Ek; resolved by neither, it is a countable open step. No silent shadowing.
6. **No side door.** vapi README section 1 [R]: moving something from one Ek to another is "two moves through E0, never a side door".

**Why "DAG-like" and not a plain line or a plain star [R].** The repo chain is not a single line: CM holds DMP, Gravity *and* IM, so there are skip edges; it is a DAG whose root is DMP. The meaning side is not a pure star either: PDL 3.6 lets a layer name a second Ek with `USES`, a side edge for *seeing* terms. Read together: E0 is the one root; Ek layers hang off it; a few declared side edges exist; no edge points from the root back out to a layer. That no `USES` edge may form a cycle is **not stated anywhere** (5.2).

```
        DMP ──► Gravity ──► IM ──► CM        repo chain: each holds the earlier ones, pinned; nothing points back
         └─────────┴─────────┴────►┘
                    E0 (OEWN 2025, pinned)   meaning root
        ┌───────┬───┴────┬────────┐
     GG door GG door  GG door   ...          one narrow door per layer; vAPIs move objects through it
      Ek:rd   Ek:pnp  Ek:grh    Ek:…         each Ek: own terms only, never edits E0
         └ ─ USES ─ ┘                        declared side edge (term visibility), acyclicity not stated
```

## 3. Worked example, short (rd and pnp, files in this repo)
* **A word that E0 has.** "glass" resolves in E0 to `oewn-14905454-n` (PDL 3.4 lookup table). Nothing else is consulted.
* **A word that E0 lacks.** "proteasome" is not in OEWN 2025 (PDL 3.4), so it falls through to the rd layer's own Ek: `TERM ek:rd:proteasome = "proteasome" DEF NOT_WRITTEN ;` (`layers/rd/ek.pdl`). It resolves (it has an id) but the gate marks it `def: open`: the root chain gives it a place, not a meaning.
* **A layer's term with a source.** In pnp, "SAT" is `ek:pnp:sat ... DEF COMMIT 4571810 lean/toolkit/LClb036.lean` (`layers/pnp/ek.pdl`): resolved and defined, the definition one commit away.
* **Moving something toward the root.** The pnp card for L-clb-036 crosses pnp's door to E0 as one vAPI endpoint, `vapi:o1-lclb036`, typed `perelman`, `ek:pnp → E0` (`vapi/INDEX.md`, branch `moin/vapi-v0.1`). How such a move works: [HOWTO-VAPI.md](HOWTO-VAPI.md).
* **rd needing a pnp term.** There is no direct rd→pnp move. Either rd names pnp's Ek with `USES` (it then *sees* the term), or the object makes two vAPI moves, pnp → E0 → rd. Which one applies when is open (5.4).

## 4. Honesty flags
* The two scales (repos, meanings) are quoted separately; that they are **one rule** is this file's reading [R]. DMP 00 speaks only of repositories.
* The DMP root-chain section is "stable" but "Enforced by: none yet": nothing checks it automatically. **Corrected forward, council run-0141 (pnp/2026-12-13-0141), [P]:** read against dmp `00-preamble.md` line 89 ("It names the rules that check it (`Enforced by:`)"), "none yet" says DMP names no rule for this section; it does not say nothing checks a held copy. Each holding rung gates its own `vendor/` folders: gravity and im `tools/check-pin.sh`, cm rule DMP-022 (`tools/dmp/src/Rules.Vendor.cs`). What no tool checked was the chain as a whole; see item 7, part (b).
* Most of 1b is Steven's chat as relayed into limit files and tagged [S] there ("quoted or closely paraphrased", vETM design line 7); only the PDL, vapi, BLANK and ROTATION lines are verbatim [A].
* PDL 3.6 (E0 first, Ek fall-through, `USES`) is Moin's shape [R] for Steven's one sentence; "No DMP file is cited for the Ek shape" (PDL 3.6, last paragraph).
* No Ek hash exists yet; both Ek files are stubs marked "not pinned".
* "Root G0" in DMP discussion #26 (e.g. comment 5, 2026-11-28T03:11:00Z: "True root G0!") is a third use of "root". When this file was drafted, its relation to E0 or to the repo chain was not stated in any source read, and it was not used here.
* **Update 2026-12-11 (t1668u, t1669).** **[A]** Steven, chat: "We have already established HDs own two through lines, so we have a fully viable G0 as DMP, E0 as DMP.YM in PDL in KBL and E1 as the two blood/ lymphatic throughlines for HD." G0 and E0 are now related by Steven's authorial statement, recorded in [DECISIONS.md](DECISIONS.md) D-006. **[A]** t1669 (relayed): E0 = DMP.YM; the old E0 gloss (OEWN 2025, the "Net" meaning layer) relocates to a new layer MW0, "Milky Way" and "Meaning Web" (section 0). **[open]** MW0's definition and the x0-layer wiring. **[open]** E1's two through-lines: on file only as Steven's lead t1461u; the join at DNA replication is "searched, not found" (rd hunt file, lead-status table).

## 5. Open / not yet grounded
1. **What "DAG-like root chain" names.** The repo chain of DMP 00, the E0/Ek/GG layering, or both as one rule. No source uses "DAG" for either (1c). *Steven to say.* {Q-rootchain-001}
2. **Acyclicity of side edges.** Whether `USES` (and a possible Ek-extends-Ek, PDL open item 9.13d) may form cycles. Not stated. {Q-rootchain-002}
3. **Door vs channel.** "one door per layer" (run3 prereg line 10) and "Narrow GG channel specs for every vAPI interface" (t1199u) are both [S]; whether one door carries several channel specs is a reading. GG's own spec is not in any file read; channel field lists are Entropy's (vapi README 3.2). {Q-rootchain-003}
4. **USES vs "never a side door".** When a layer may just *see* another Ek's terms (`USES`) and when an object must make two vAPI moves through E0. {Q-rootchain-004}
5. **Where Lean/Mathlib sits.** Part of E0 (the shared checker vocabulary) or an Ek of its own (`ek:lean`): vapi README Q1, open. **Answered by reframing, Steven, t1685u (D-010):** "Lean is just a kernel vAPI and Mathlibs are just extensions with native support that CAN be bundled but don't have to" [A]. E0 vs `ek:lean` is not picked; how "kernel vAPI" maps onto E0 / Ek is [open] [R]. {Q-rootchain-005}
6. **Root G0 vs E0.** Was "Not related in any source read." Now related **[A]** by Steven, chat, 2026-12-11 (t1668u): "fully viable G0 as DMP, E0 as DMP.YM in PDL in KBL"; t1669 (relayed) reaffirms E0 = DMP.YM (D-006). The old E0 gloss (OEWN 2025, pinned in `e0/pin.pdl`) relocates to **MW0** (t1669, [A] direction). Still **[open]**: MW0's definition and the x0-layer wiring; the pin is unchanged. **Partly answered, Steven, t1686u (D-011):** "MW0 is the main DMP shared meta Meaning Word-Net, so that the E0 labels can have shared relationships." [A] The x0-layer wiring and the 04-im.md label stay [open]. {Q-rootchain-006}
7. **Enforcement.** Neither the repo chain ("Enforced by: none yet") nor E0/Ek pins (hashes not computed) are checked by a tool yet. {Q-rootchain-007}
   * **Partly done, council run-0755 (pnp/2026-12-12-0757), [P]:** the E0 half now has a tool, `harness/pin-check` (read-only, Python standard library; dryrun 5e: p1 matching copy passes, p2 changed copy fails, p3 an Ek over an undeclared E0 token fails). It checks the PDL grammar lines as written (`e0pin = "E0" "PIN" token "SHA256" hex`, `ek = "EK" lname "OVER" "E0" "@" token "HASH" hex ...`, docs/PDL-v0.md section 4) and the dmp rule quoted in 1a ("A copy that no longer matches its pin is refused by the gate"). First-hand run 2026-12-12 on the box copy (`--copy oewn-2025=<box copy of english-wordnet-2025.xml.gz>`): PASS, sha256 9ca6d1dcb75f822fdd66617f7d9da48142ace38dd544d6ad5e2feca1674ad3fe = the pin in `e0/pin.pdl`; both Ek headers (`layers/pnp/ek.pdl`, `layers/rd/ek.pdl`) name the declared pin `@oewn-2025`. Still **[open]**, so the item stays open: (a) no Ek hash exists to check (`HASH <not-computed>` until PDL open item 13e, hash granularity, is decided; pin-check reports these OPEN, not FAIL); (b) the DMP repo chain (dmp/gravity/IM/CM pins) is not checked by any tool; (c) pin-check is not wired into `harness/odp check` (that would change the mint gate; not done).
   * **Part (b) done, council run-0141 (pnp/2026-12-13-0141, Entropy executor), [P]:** new read-only `harness/chain-check` (dryrun 5f, c1-c6). It reads working copies of the four root repositories and checks, from the 1a lines as written: direction (DMP holds no root repository; Gravity only dmp; IM only dmp, gravity; CM only dmp, gravity, im; "Nothing ever points back up the chain"), every held copy and every copy inside a held copy against its PIN with the rungs' own hash recipe (sha256 over the files except PIN in ordinal path order, each as "<relative path>\n<bytes>": gravity/im `tools/check-pin.sh`, cm DMP-022), VERSION against the pinned version, and with `--source` that the pinned commit exists in the source and the held folder is byte for byte `git archive <commit>` without .github (the copy rule of `tools/pin.sh`, "a byte-for-byte copy"). First-hand run 2026-12-13 01:46 CET on fresh clones (dmp 4400cce, gravity e887d8b, im d8c6351, cm 76667be): **0 failing**, 11 held copies (gravity 1, im 3, cm 7, counting nested ones) match their PINs and their source commits byte for byte; raw output sha256 3dfee083b24516350da2f8f3fd334605fb7bda30f9b65582b7941816d77e0f25 (kept outside git, /home/box/council-raw/run-0141/). Two DIAMOND lines: CM holds dmp 45d3822 (0.9.8) itself and in its gravity, but dmp 1370dc0 (0.9.6) inside its im; and gravity 23ee520 itself but gravity 4ec1131 inside its im. No source read says whether these must agree, so this is reported, not failed: new open item 8. Still **[open]**, so item 7 stays open: (a) Ek hashes (PDL 13e) and (c) odp wiring, unchanged.
8. **Diamond versions.** When a rung holds two pinned commits of the same root repository along different held paths (CM's own dmp 0.9.8 vs the dmp 0.9.6 inside CM's im; CM's gravity 23ee520 vs 4ec1131 inside CM's im, `harness/chain-check`, run-0141), is that allowed, or must "the versions it is built against" (1a, CM rung) agree? Not stated in dmp 00, cm `vendor/README.md` or cm DMP-022 (read 2026-12-13). Steven's word, or a sourced chain from the 1a lines (desk-attemptable, t1689u). {Q-rootchain-008}

## 6. Rules that stay in force
* A layer never edits the root; a change to E0 is a new pin, not a patch.
* An unresolved term is a countable open step, never a guess.
* Nothing goes to og or the fleet from this file; it is draft doctrine for Steven.

## 7. Tag note
Every quote above was opened in the cited file at the cited commit on 2026-12-11 (fresh clones). Line numbers are from those commits. Where a file tags a quote [S], this file keeps [S]; [A] is used only for words Steven wrote himself (GitHub) or that a file records as his verbatim chat.

## 8. The series
* **The DAG-like root chain** (this file): the frame.
* [HOWTO-VAPI.md](HOWTO-VAPI.md): vAPIs, the moves across a door.
* [HOWTO-VII.md](HOWTO-VII.md): vIIs, what a typed interface carries per step.
* [HOWTO-ENDECODE-DB.md](HOWTO-ENDECODE-DB.md): the de/encoder at a DB, count in, meaning out through E0.
* [HOWTO-VETM.md](HOWTO-VETM.md): (v)ETMs, machines that chain with step counts adding.
* Method: [BLANK-METHOD.md](BLANK-METHOD.md), the reasoning that ties each Ek back to E0.

## 9. The true root G0 and the Lean root (D-009, 2026-12-12)
* **[A]** Steven, t1672 (card answer 2026-12-12 04:56 CET): "Rotate the root: write the Lean root as the rotation, mint a true root G0 from it, and re-ground all DMP layers through it". The root line (t1651): `{"StevenHrovat"="1"="Huntingtin"="(DMP)!"}`.
* **[Lean]** The Lean root: [lean/root/StevenHrovatRoot.lean](../lean/root/StevenHrovatRoot.lean), one axiom `StevenHrovat.root` (an opaque rotation relation on the four labels is an equivalence that rotates them into one another), checked first-hand; the printed axioms are in its check log and in [DECISIONS.md](DECISIONS.md) D-009.
* **[P]** The root record: `G0-b992de3723fa` ([harness/ROOT-G0.json](../harness/ROOT-G0.json)), written by `harness/odp root --write` from three inputs (the Lean root, its PASS log, [lean/root/ROOT-LINE.md](../lean/root/ROOT-LINE.md)). It sits **beneath** the mint chain: it names the chain's GENESIS (mint-1) and the head when it was written (mint-7); every later mint carries `root: G0-…`. Nothing above it was rewritten. `odp root --trace` shows the chain down to G0.
* **[R]** How it relates to section 1: G0 is the "True root G0" of discussion #26 and the G0 = DMP of D-006, now with a checked record. The repo chain (DMP → Gravity → IM → CM) and the meaning root (E0, Ek) both hang beneath it as before; G0 adds a root under them, it does not move them.
* **How a layer is grounded through G0.** A layer carries one pointer line to G0 and the Lean root (in its DESK.md, README or layer file; template in [DESK-TEMPLATE.md](DESK-TEMPLATE.md) section 5). Layers grounded on 2026-12-12: rd, pnp, hunt (DESK.md), council, pnp, rd (README.md), fusion (O1-TEST.md), ref (cmos-reference-reading.pdl), E0 (`e0/pin.pdl`, pointer line only, pin unchanged).
* **What a pointer is not.** A pointer to the root is provenance and credit, **not a proof** of the layer's content. The Lean axiom is logically weak (its statement holds in a one-point model) and proves nothing about Huntington's disease, P vs NP, or any layer's claim. Each layer's claims keep their own tags and sources.
* **[A] / [R]** PIN mapping (t1674): the plain PIN 6182 (DMP discussion #26) is rotated to 3142, the length of human huntingtin (UniProt P42858). A label only: it unlocks and decodes nothing. The HTT match is a found coincidence (Steven did not know the length); his t1675 rotation arithmetic is recorded verbatim and marked [open] because it does not check as stated (D-009).
