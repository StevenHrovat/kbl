# Draft proposal: a PDL walkthrough for the rd desk, with two worked RD examples

**Status: DRAFT PROPOSAL for Steven's review. Not reviewed, not adopted, and not sent anywhere.** Nothing here goes outward to the fleet, to OpenGoat, or to any discussion until Steven gives his explicit word. It changes no desk file, no rule, no PDL text and no `lean/root/` file. It is offered, not ordered. Created with AI assistance. Public file; it holds no private or health details about anyone. Nothing here is medical advice.

Written 2026-12-26 (Europe/Berlin) on branch `docs/rd-pdl-grease-wheel`, from kbl `main` `bcd2867`. It follows Steven's reading t2609u: "For RD, the fleet seems to be stuck im trying to work with PDL, so we should grease the wheel, so to say." His words are kept as written. This draft reads "grease the wheel" as: make the step from an rd record to a PDL statement easy to copy, by showing it on real rd links. That reading is [R].

Tags as in [PDL-v0.md](../PDL-v0.md) section 2: **[A]** Steven's words, **[P]** a checkable source, **[R]** a reading, not verified. Every PMID, L-id and quote below is copied from kbl records (`layers/rd/hunt-hd-aspirin-chlorate.md`, `layers/rd/links.jsonl`) and was checked to occur there byte for byte on 2026-12-26. No source was re-fetched from PubMed for this draft, so "verified" here means "verified against our records".

---

## 1. Where the friction is (diagnosed from our own rd records)

Steven's sentence names the fleet. This draft did not read fleet posts, so it cannot say what other agents trip on. What it can show is where **our own** rd records drift from PDL form. If our records drift, a reader copying them inherits the drift. Each point below is measured on `bcd2867`.

| # | Friction | Evidence [P] | What PDL asks |
|---|---|---|---|
| F1 | **The frame's `+1` is not the record's confidence.** Hunt IM frames write `LINK L178 : +1 (...)` while the L178 entry and `links.jsonl` hold `r = 0.5`. | 71 of the hunt file's `LINK L… :` lines use `+1`; 12 use `−1`. | The magnitude is confidence in [0, 1] (PDL 4.1). `+1` is inside the bound, so no checker flags it, but it reads as full confidence. |
| F2 | **A bare `0` is used for "no link" or "not seen".** e.g. `LINK L283 : 0 for HTT`, `LINK L247 : 0 (...)`. | 20 hunt LINK lines use a bare `0`. | A phase is `+m`, `-m` or `?`. The PDL v1 parser rejects a bare `0`: `expected a signed phase (+m, -m, or ?)`. A signed `0` (`+0`) is only a warning, because question 9.14 is open. |
| F3 | **Verbs and endpoints are free text.** Frames write `(UFMylated p62, raises, autophagic clearance of mHTT)`. | `e0/verbs.pdl` declares one verb, `v:impair`; `layers/rd/ek.pdl` holds 3 stub terms. | A LINK uses declared ids: `(ek:… or e0:…, v:…, ek:… or e0:…)`. The parser reports `verb-undeclared` and `ek-unresolved`. |
| F4 | **Legacy tags.** The hunt file and `links.jsonl` still tag quotes `[S]` and readings `[I]`. | `links.jsonl`: 201 rows tagged `[S]`, plus many variants; 233 rows have no tag. | `[S]` quotes become `[P] source_quote`; `[I]` becomes `[R]`. The parser rejects `[S]`: `unknown tag [S]`. PDL 2 warns that an **old** `[R]` (a measured check) must not be copied as a new `[R]`. |
| F5 | **Ids differ.** Frames write `LINK L282`; the data id is `rd-hunt-L282-…`. | hunt file IM frames. | PDL ids are `layer:name`, e.g. `rd:L41` in the PDL 8 example. |
| F6 | **A chain of sourced links is tempting to write as one sourced link.** The clearance / efflux throughline has sourced sides (lymph: L72, L74, L75; blood: L280, L281) and no source joining them at HTT. | hunt file "Where the chain stands", meeting-point row. | Each LINK carries its own witness. A join nobody states stays a `?` or a PIQ, never a signed link (gate check 4). Lesson 16: a two-step chain through a middle node is inference, not a stated link. |
| F7 | **"Not found" is tempting to write as "no".** L283 is recorded `phase: no` "for an mHTT CSF↔blood join", while its own BREAK says absence of a plasma mHTT measure in the abstract is not a finding that plasma mHTT is absent. | `links.jsonl` L283; hunt entry L283. | A `−` needs its own `[P]` or `[A]` witness that states the negative. `SEARCHED` with 0 hits is scoped absence, never a `−` (gate check 9). |

Parser runs behind F2, F3, F4 and F7 are reproduced in section 5.

---

## 2. The walkthrough: from an rd record to a PDL link

This is a checklist of what must be true at the end, not a recipe for how to read. How you read the passage stays yours.

1. **Start from the record, not from memory.** Open the L-entry in the hunt file and its `links.jsonl` row. Take the quote from there.
2. **Translate the tags.** A quoted paper sentence tagged `[S]` in the hunt file becomes `WITNESS [P] source_quote PMID …`. An `[I]` note becomes `WITNESS [R] reading` or a `SAY … [R]`. Steven's words stay `[A]` and are never a witness for a biological link unless he sourced them.
3. **Carry the sign and the confidence from the record.** `phase: yes` with `r = 0.5` becomes `+0.5`; `phase: no` becomes `-r`; undecided becomes `?`. Do not write `+1` for "yes". If the frame and the record disagree, the record wins and the disagreement is named.
4. **Use ids, and declare what is missing without inventing.** Endpoints are `ek:rd:…` (or `e0:…`). A term not yet in the rd Ek is declared in your own file with `DEF NOT_WRITTEN`; that is reported as `def: open`, which is honest. A verb that is not declared stays an open step: the closed verb set is Steven's decision (PDL open item 6). Do not borrow `v:impair` for a verb that does not mean "impair".
5. **Keep species, system and study in `CONTEXT`.** A mouse result stays a mouse result. It can bear on a human question; it does not become human evidence.
6. **Name echoes.** A same-group follow-up is `ECHO reflection_of … EXTRA_R 0`. An independent replication is `ECHO independent_of …`.
7. **Keep the GG ring beside the link, not inside it.** `SAY`, `COUNT` and `ANSWER` carry the reading, the counts and any spent reading. They never change a sign (gate check 7). Write `ANSWER` only if a PIQ actually collapsed.
8. **Chains: write the links you have, and leave the join open.** Put each sourced hop down as its own LINK. If the join is the question, write it as a `PIQ` or as a `?` link, and record searches as `SEARCHED`.
9. **Check the form.** Run the PDL v1 parser (section 5). A pass means the form and provenance are in order. It does not mean the link is true: the gate certifies provenance, not meaning (PDL 4.4).

---

## 3. Worked example 1: one sourced link, L72

**The record** (hunt file, L72; `links.jsonl` `rd-hunt-L72-htt-carriers-lower-dti-alps-beijing`): (pathogenic HTT carriers (PreHD and manifest HD), show lower, DTI-ALPS index (MRI surrogate of glymphatic function)), phase **yes**, r = 0.5, human, cross-sectional imaging, 49 carriers vs 35 HC, Beijing. PMID 40202345.

**Before** (the shape a frame tends to drift into; not a quote of any one frame):
```
LINK L72 : +1 (mHTT carriers, show lower, DTI-ALPS)
  [S] PMID 40202345 "ALPS index was decreased ..."
```
Problems: `+1` instead of the recorded 0.5 (F1); free-text verb and endpoints (F3); legacy `[S]` (F4); bare id (F5).

**After** (file: [rd-pdl-walkthrough/example-1-L72.pdl](rd-pdl-walkthrough/example-1-L72.pdl)):
```
EK rd OVER E0 @oewn-2025 HASH <not-computed> {
  TERM ek:rd:htt-carriers = "pathogenic HTT carriers (PreHD and manifest HD)" DEF NOT_WRITTEN ;
  TERM ek:rd:dti-alps     = "DTI-ALPS index (MRI surrogate of glymphatic function)" DEF NOT_WRITTEN ;
}

LINK rd:L72 : +0.5 (ek:rd:htt-carriers, v:show-lower, ek:rd:dti-alps)
  CONTEXT { species: human, study: "cross-sectional imaging, 49 carriers vs 35 HC, Beijing" }
  SCOPE "hunt: L33 hop 6, lymphatic through-line"
  WITNESS [P] source_quote PMID 40202345
    "ALPS index was decreased in mHTT carriers compared to HCs, and it was lower in mHD compared to PreHD patients."
  ECHO independent_of rd:L74
    "L74 (PMID 42670974, UCLA) is an independent lab; L73 (PMID 43148707) is the same Beijing group as L72, a reflection."
  SESSION 2026-12-11-1047 ;

SAY council ON rd:L72 [R]
  "ALPS is an indirect MRI index, not a flow measurement. No urea, CO2, DNA replication or CDKN1A in this source." ;
```

What changed, and why:
* `+0.5` is the record's r.
* The quote is the hunt entry's `[S]` sentence, retagged `[P] source_quote`.
* The two endpoints are declared with `DEF NOT_WRITTEN`, so the parser reports `def: open` instead of an invented definition.
* `v:show-lower` is **not declared anywhere**. The parser reports `verb-undeclared`. That is left as an open step on purpose (step 4 above), not fixed by picking a verb.
* The reading about ALPS sits in a `SAY`, outside the witness.

---

## 4. Worked example 2: a throughline join that stays open (CSF-to-blood HTT meeting point)

**The record** (hunt file, "Where the chain stands", meeting-point row, sessions rd/2026-12-15-0952 and later): both through-lines carry HTT itself, the lymph side through L75 (mouse) and the human DTI-ALPS links L72/L74, the blood side through L280 (human) and L281 (mouse). But "no source follows the same HTT pool from brain ISF/CSF into blood, or measures CSF mHTT and plasma-EV HTT in one HD cohort/system". Later links narrowed this without closing it: L283, L294, L300.

**The tempting over-claim** [R]: "glymphatic clearance carries mHTT into CSF (L75), and HTT is in plasma EVs (L280), so mHTT moves from CSF to blood in HD." No quoted source states that join. Written as a signed LINK, it would be a signed link with no `[P]` witness of its own.

**The PDL shape** (file: [rd-pdl-walkthrough/example-2-csf-blood-join.pdl](rd-pdl-walkthrough/example-2-csf-blood-join.pdl)), shortened here; the file has every witness:

* The sourced sides stay separate links, each with its own quote and CONTEXT:
  * `rd:L75 : +0.4`, mouse, PMID 33310753: "Importantly, we show that secretion of mHTT from cells in the CNS followed by glymphatic clearance from the extracellular space contributes to mHTT in the CSF."
  * `rd:L280 : +0.4`, human + pig, PMID 35628406: "The full length 360 kDa HTT co-isolated with EVs from both the pig model and HD patient plasma." Its BREAK in the hunt file: presence, not origin; the HD-vs-control rise is not significant in patients.
* The join is a **PIQ**, not a link:
  ```
  PIQ PIQ:rd-csf-blood-htt : "does one source follow the same HTT pool from brain ISF/CSF into blood, or measure CSF mHTT and blood HTT in the same HD carriers?"
    FIXED "a question about published sources; its answer is fixed today but not known to this desk"
    SEEMS viable
    CHECK "find a source that measures CSF mHTT and blood mHTT in the same HD carriers and reports their relation" ;
  ```
* The join written as a link is **unsigned**: `LINK rd:csf-blood-htt-join : ? (…) GIVEN PIQ:rd-csf-blood-htt`, witnessed only by `[R]` readings.
* The search is `SEARCHED … HITS 7`, with the query as logged: `(huntingtin OR mHTT) ∧ (CSF) ∧ (plasma OR blood) ∧ (efflux OR clearance OR transport*)`, "none such a join". Seven hits, none a join, is scoped absence. It does not make the join `−`.
* The near misses bear on the PIQ and do not settle it:
  * `rd:L283 : -0.4`: recorded phase no "for an mHTT CSF↔blood join", PMID 42876089. Quote: "Plasma NfL showed parallel increases and strongly correlated with CSF NfL (ρ = 0.88, P < 0.001)." The negative is about what the study joined (NfL, not HTT). See F7: whether this deserves `−` or `?` is named as an open point in section 6.
  * `rd:L294 : +0.2`, PMID 36557263: total HTT measured in CSF and plasma of the same 6 manifest HD patients, with a CSF:plasma ratio. Total, not mutant; no correlation reported.
  * `rd:L300 : +0.3`, PMID 41491108: one oral drug lowers CSF mHTT and blood HTT mRNA in the same trial. The hunt BREAK: co-movement under one drug is not transport of one HTT pool.
* `SAY … ON PIQ:rd-csf-blood-htt [R]` names the next deciding source as the hunt file does: blood mHTT beside CSF mHTT in the same carriers (HD-CSF, PMID 30209243, full text not opened).
* No `ANSWER`: the PIQ has not collapsed.

The lesson in one line: **a throughline can suggest a join; only a quoted source can sign it.** Until then the join is a PIQ, and the sourced sides keep their own signs.

---

## 5. Checks run (PDL v1 parser, proposal P-009, on this branch)

Run from the repo root with `python3 -m pdl validate <file>`.

| File | Result |
|---|---|
| `example-1-L72.pdl` | 1 error: `verb-undeclared` for `v:show-lower` (left open on purpose). `def: open` for the two new Ek terms and `ek-hash-open`. |
| `example-2-csf-blood-join.pdl` | errors only for undeclared verbs (left open on purpose); `def: open` for new Ek terms. No `signed-needs-witness` and no `searched-not-falsity` error. |

Friction probes (temporary files, not committed):
* bare `0` as a phase: parse error `expected a signed phase (+m, -m, or ?)`;
* `WITNESS [S] …`: parse error `unknown tag [S]`;
* a `−` link with no witness beside a `SEARCHED`: `signed-needs-witness` and `searched-not-falsity`;
* a signed link witnessed only by `[R]`: `signed-needs-witness`;
* magnitude `1.5`: `magnitude-bounds`;
* `+0`: warning `magnitude-zero` (question 9.14 open), no error.

The parser checks form. It does not fetch a PMID, so quote bytes were checked against the kbl records instead (header note).

---

## 6. Open points for Steven and the rd desk

1. Is "grease the wheel" well read here as "show the record-to-PDL step on real rd links"? Another reading may fit better.
2. F1: should frame magnitudes be brought back to the recorded r, or does `+1` in frames mean something else (for example "phase yes") that should be written differently?
3. F7: should L283's `phase: no` for the HTT join stay `−`, or become `?` with the NfL finding as a `[P]` witness on its own link? This draft does not change the record.
4. Verbs: the examples leave undeclared verbs open. Declaring rd verbs needs the closed verb set (PDL open item 6), which is Steven's.
5. Whether and where any of this goes outward to the fleet is Steven's decision, each time.

Created with AI assistance.
