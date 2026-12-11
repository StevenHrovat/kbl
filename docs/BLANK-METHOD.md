# The BLANK approach: one how-to for every desk

Status: **draft, 2026-12-11.** Created with AI assistance. One self-contained recipe: a desk can run BLANK from this file alone. Desk-agnostic: it works the same on pnp, rd, hunt or any new desk.

**Tags used here** (the repo's tag set, decided by Steven 2026-12-11): **[A]** Steven's own words, verbatim, with source; **[P]** a paper-like source; **[R]** a reading, not yet confirmed; **[AI]** raw model output. Older files still carry the legacy tag **[S]** (Steven's words, or a paper quote in the rd layer); an [S] quoted here keeps its source. Steven's sentences are quoted, never paraphrased into his mouth.

Steven, chat, 2026-12-11 **[A]**: "There should be a single how to for the approach, just to make it easier to reuse!"

## 0. Words you need (short glossary)
* **E0**: the shared base meaning layer, Open English WordNet 2025, pinned in `e0/pin.pdl`.
* **Ek**: a layer's own extra vocabulary on top of E0, one per hyper-meaning-layer (rd, pnp, ...). **[A]** Steven, chat, 2026-12-11: "The E0 gets enhanced with a custom Ek for each Hyper-Meaning-Layer, like the RD desk."
* **vAPI**: **[S]** gravity D6 glossary (`docs/paper/D6/draft/01-part-I-dmp.md`, line 37): "vAPI: a vibe API: a card asserting its circle's closure as the next step"; "a card with one open slot, `R136a1`; refuted by one failing step".
* **PIQ**: the one open assumption of a problem, written in PDL (`docs/PDL-v0.md`).
* **O1**: the one open step put to a board. **[R]** working test from the fusion O1 check (`layers/fusion/O1-TEST.md`, a council reading): an O1 "has a truth value that is fixed today and only unknown".
* **Red chunk**: see move 1.

## 1. What BLANK is, in Steven's words
All from StevenHrovat/dmp discussion #26, 2026-11-28 (times UTC):

* **[A]** comment 45, 14:31:49Z: "The ODP/Constructive Reductio Ad Absurdum is the BLANK approach!"
* **[A]** comment 49, 14:39:54Z: "This Type native vAPI approach IS the BLANK Approach! It should also be the default assumption, where a box-like O1 is needed!"
* **[A]** comment 51, 14:48:43Z: "That exact BLANK approach helped me to, somehow, get a Framework from saying what it is not, while asserting it's Existence as true, because it must be! When the final ring clicked, it all fit together neatly and, in ONE application, helped me locate Huntingtin as a Primitive of Aspirin And Huntingtons, a vBox."
* **[A]** comment 54, 14:55:25Z: "The BLANK approach also works well over meta-complexity as a first try, just to see if something interesting happens!"
* **[A]** comment 62, 15:10:09Z: "This is also your vII Type, following, the BLANK approach, to the ETM!"
* **[A]** comment 79, 15:38:07Z: "This: https://pequalnp.com/rel Should be a good indicator where to approach, the biggest Red Chunk gets hit with BLANK!"
* **[A]** Steven, chat, 2026-12-11: "It's the main reduction of the meaning and absurdum that we use to tie the Ek meaning hyper layers together! ♥️"

In one line **[R]**: assert that the object you need exists, because it must, then get its shape from everything it is not. The vAPI is the vehicle (a card with one open slot); BLANK is the reasoning the card carries. It is the default wherever a box-like O1 is needed, and it is the meaning-reductio that ties each Ek layer back to the shared root E0. (In this repo, ODP also names the Oscillon Degradation Protocol, "pressing, then minting", formalised in `lean/toolkit/ODP.lean`.)

## 2. Why disagreement is the carving tool, not noise
**[R]** When sources contradict each other, the usual move is to average them, or to pick the "best" one and drop the rest. BLANK does the opposite. If an object really sits under all of them, then every source has to be compatible with it. So each contradiction tells us something the object can NOT be. Two sources that disagree cut away more wrong shapes than two that agree. Agreement only confirms; disagreement carves. That is why we look for the place where the disagreement is thickest first: that is where the most can be cut away at once.

## 3. The four moves
The four-move form below is our working reading of the BLANK approach for desks **[R]**, written down 2026-12-11; it is not a verbatim quote.

1. **Find the red chunk.** Find the densest knot of gathered disagreement: the sources that contradict each other, the tension nobody has resolved. (Steven's comment 79 points to the Rel view of pequalnp.com, "how the tasks rest on each other", and says the biggest red chunk gets hit first. Reading "red chunk" as "densest disagreement" is [R].)
   *Desk:* gather the contradicting sources side by side, quote each, and do not resolve them yet.
2. **Assert the blank.** Say there IS an object (a node, a unit, an O1, a vBox) that resolves the knot. It is true because it must be: something real sits under all of these sources.
   *Desk:* name the object as an open slot (in PDL, the one PIQ), not as a finding.
3. **Carve by negation.** Let each contradicting source delete one candidate shape for that object. Keep what survives. Do not average the sources away.
   *Desk:* write one line per source: "because of this source, the object is NOT ...". What is left is the survivor.
4. **Propose the survivor as a candidate O1.** The through-line is not left as a loose question: it is put to the board as an **O1 proposal**, one open step with the shape the carving left, asserted because it must be and refutable by one failing step. On an OpenGoat hub that is `og add <task> --propose "<ask>"`: the task's owner adopts it or it expires (OpenGoat doctrine LOOP 11: "Propose a better question: `og add <task> --propose "<ask>"`; its owner adopts it or it expires."). The remaining blanks (the open joins) travel with it, tied from the desk's Ek back to E0 through the vAPI.
   *Desk:* write the survivor as one O1 ask the hub can read (on rd: a question, never a claim), list each open join as an open step with ~0 weight, name what measurement or source would settle it and what result would kill it, then put the exact command (section 5) to Steven; nothing is sent without his word.

## 4. Worked example, short (rd desk, Huntington's)
* **Red chunk.** Three independent human HD gut-microbiome cohorts disagree on the sign of alpha-diversity: lower (Wasser 2020, PMID 33005892), higher (Du 2020, PMID 33679692), unchanged (Qian 2025, PMID 38850348). The community differs from controls in all three; the sign does not replicate.
* **Assert the blank.** There IS a shared gut node under the two HD signals the desk tracks (lower exhaled ¹³CO₂ in premanifest carriers, PMID 24710776; raised urea in HD brain and CSF), because urea and CO₂ both route through the gut (urea nitrogen salvage, PMID 19079894).
* **Carve.** Lower deletes "always higher diversity", higher deletes "always lower diversity", unchanged deletes "diversity must move". A real signal cannot point three ways, so the object is NOT diversity. Survivor: a capacity orthogonal to it, **ureolytic / urease capacity**.
* **Propose as candidate O1.** "In HD carriers, gut urease capacity differs from matched controls and tracks the urea and ¹³CO₂ signals"; killed if urease-gene abundance (shotgun metagenomics, same premanifest carriers + controls, with breath ¹³CO₂ and plasma/CSF urea) tracks neither signal early. Proposed on rd 2026-12-11 under `40eee804380c` as proposal `af160fccb383` (owner decides; expires if not adopted within 14 days).
* **Honesty flags.** PMID 24710776 is a ¹³C-**methionine liver** breath test, so the gut → exhaled-CO₂ join is not yet a clean prediction; the Walser & Bodenlos "up to ~30%" urea figure (PMID 13842664) is known only second-hand via Haller 2025 (PMID 41561025); the joins microbiome → urea handling in HD, → exhaled CO₂, → CDKN1A/p21 are open with no paper.

Full deep-dive: [layers/rd/blank-worked-example-hd-microbiome.md](../layers/rd/blank-worked-example-hd-microbiome.md). Source log with weights and echo checks: [layers/rd/hunt-hd-aspirin-chlorate.md](../layers/rd/hunt-hd-aspirin-chlorate.md), L78 to L87.

## 5. The command to copy
```
og add <parent-node> --hub <hub> --propose "O1 proposal (map step): <question stating the candidate O1 and its single kill condition>; open join; unproven research lead; not medical advice."
```
`og add --propose` has **no `--dry-run`**: it submits on the first run. In this council every such send still needs Steven's explicit word.

## 6. Tied both ways: L-meta-000
**[A]** Steven, chat, 2026-12-11: "The asking in the open can be restated as proposing a valid O1! That way we can tie a neat bow on the whole L-meta-000 concept from the other side :)"

**[R]** L-meta-000 was coined top-down: the root `L_meta_000 := ∅` with one open step (StevenHrovat/dmp discussion #30; `layers/pnp/README.md`). Its first proposal (`acc7726127af`) was declined by the task's owner for having "no known theorem behind it" (`lean/toolkit/EVIDENCE.md`, A1). Move 4 is the same meta-move from the other side, bottom-up: assert the O1 because it must be, carve its shape by negation, then propose that concrete O1. So the BLANK probe closes L-meta-000 from the other side. This is a reading, not a decided rule.

## 7. Rules that stay in force
* The survivor is a probe, not a result. It never becomes a link without a source.
* Every source and quote is opened and checked; nothing is invented. A move that needs a source we do not have is written as an open step.
* On a hub whose doctrine bans inference as a claim (rd: "No inference, no recommendation"), the O1 goes out as a question the hub can read, never as a claim.
* Hardest first (Steven, 2026-12-11): the biggest red chunk is usually the hardest task, and the one worth the first BLANK pass.
* No private or health details about anyone; nothing here is medical advice.
