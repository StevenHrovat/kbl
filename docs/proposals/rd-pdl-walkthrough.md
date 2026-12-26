# Draft proposal: rd and PDL, in plain English with the six actions (. , ; : ! ?)

**Status: DRAFT PROPOSAL for Steven's review. Not reviewed, not adopted, and not sent anywhere.** Nothing here goes to the fleet, to OpenGoat, or to any discussion until Steven gives his explicit word. It changes no desk file, no rule, no PDL text and no `lean/root/` file. Offered, not ordered. Created with AI assistance. Public file; it holds no private or health details about anyone. Nothing here is medical advice.

Written 2026-12-26 (Europe/Berlin) on branch `docs/rd-pdl-grease-wheel`. This is a rewrite of the first draft on this branch (`e05dd5b1`), which leaned on the PDL v1 parser form (term declarations, verb declarations, Ek headers, parser runs). Updated again on 2026-12-26 after Steven said the D6 readings of PDL are pretty good, with `.` as the end of a PDL sentence and `:` opening up "consequences"/"correlated events", and asked for the PDL definitions to be written down in a KBL/PDL folder. Steven's direction, verbatim [A], Steven Hrovat, 2026-12-26:

> "It seems like structure of PDL is getting overly complicated. We should focus on our 6 main actions for PDL (.,;:!?), the rest is just more or less English."

> "Getting stuck over-defining seems to be the trap RD is currently in."

Tags as in [PDL-v0.md](../PDL-v0.md) section 2: **[A]** Steven's words, **[P]** a checkable source, **[R]** a reading, not verified, **[open]** not settled. Every PMID, L-id and quote below is copied from kbl records (`layers/rd/hunt-hd-aspirin-chlorate.md`, `layers/rd/links.jsonl`) and was checked to occur there byte for byte on 2026-12-26. "Verified" here means verified against our records; no source was re-fetched from PubMed.

---

## 1. The trap: over-defining

The main trap to avoid is getting stuck over-defining. A sourced connection does not have to wait for a verb registry, a term registry, declared ids, hashes or a parser pass. If the source says it, write it down now, in plain English, with the PMID and the source's own words beside it. Defining terms and verbs can come later, if it ever helps; it is not a precondition for recording what a source states.

What the first draft treated as friction (undeclared verbs, free-text endpoints, legacy tags, id shapes) is mostly form. It does not stop an rd link from being recorded or read. The few things that do matter are scientific, and they are listed in section 3.

## 2. The six actions (. , ; : ! ?)

The canonical definitions home is [`pdl/DEFINITIONS.md`](../../pdl/DEFINITIONS.md) (draft). In short, with Steven's update of 2026-12-26, which keeps the D6 readings except for `.` and `:`:

| Mark | PDL action |
|---|---|
| `.` | The end of a PDL sentence, and nothing more (Steven, 2026-12-26). |
| `,` | A commutative operator; builds up the structure inside a sentence (Steven, 2026-12-09). |
| `;` | A decidability edge (D6). |
| `:` | Explicitly opens up "consequences" / "correlated events" with that sentence (Steven, 2026-12-26). |
| `!` | States (D6). |
| `?` | Asks; undecided / open (D6; PDL 4.1). |

Everything else is plain English. The examples below use `.` to end a sentence and `?` for what stays open; they do not need any other notation.

---

## 3. What still matters (the few real invariants)

1. **Keep sourced sides separate.** Each sourced statement keeps its own PMID and quote. Two sourced sides do not make the join between them sourced.
2. **A join nobody states stays a question.** Write it with `?`, never as a stated link.
3. **"Not found" is not "false".** A search with no hit, or an abstract that does not measure something, is scoped absence. It does not make the statement false.
4. **Keep confidence as recorded.** Carry the record's r (0 to 1). Do not write `+1` for a plain "yes" when the record holds, for example, r = 0.5.
5. **Never invent a quote or a PMID.** Copy the source's words byte for byte from the record or the source. If you cannot find the words, say so.
6. **Keep species and study visible.** A mouse result stays a mouse result. It can bear on a human question; it does not become human evidence.
7. **Keep readings apart from quotes.** Mark our own reading as a reading [R]; it never signs a link.

## 4. Worked example 1: one sourced link, L72

The record (hunt file, L72; `links.jsonl` `rd-hunt-L72-htt-carriers-lower-dti-alps-beijing`): pathogenic HTT carriers (PreHD and manifest HD) show lower DTI-ALPS index (MRI surrogate of glymphatic function); phase yes, r = 0.5; human, cross-sectional imaging, 49 carriers vs 35 HC, Beijing; PMID 40202345.

In plain English:

> L72. Pathogenic HTT carriers (PreHD and manifest HD) show a lower DTI-ALPS index, r = 0.5, human. [P] PMID 40202345: "ALPS index was decreased in mHTT carriers compared to HCs, and it was lower in mHD compared to PreHD patients."
> Reading [R]: ALPS is an indirect MRI index, not a flow measurement.

That is the whole link. No verb or term needs declaring first. The one thing to watch: many hunt frames write `+1` for a plain "yes" (71 `LINK L… : +1` lines in the hunt file), but the L72 record holds r = 0.5, so the confidence stays 0.5.

## 5. Worked example 2: a join that stays a question (CSF-to-blood HTT meeting point)

The record (hunt file, "Where the chain stands", meeting-point row): both through-lines carry HTT itself, but "no source follows the same HTT pool from brain ISF/CSF into blood, or measures CSF mHTT and plasma-EV HTT in one HD cohort/system".

The two sourced sides, kept separate:

> L75. Mutant HTT is cleared from the brain extracellular space into CSF via glymphatic clearance, r = 0.4, mouse. [P] PMID 33310753: "Importantly, we show that secretion of mHTT from cells in the CNS followed by glymphatic clearance from the extracellular space contributes to mHTT in the CSF."
>
> L280. Full-length HTT co-isolates with small extracellular vesicles from blood plasma of HD patients and HD pigs, r = 0.4, human and pig. [P] PMID 35628406: "The full length 360 kDa HTT co-isolated with EVs from both the pig model and HD patient plasma." Reading [R]: presence, not origin; the HD-vs-control rise is not significant in patients.

The join, as a question:

> Does one source follow the same HTT pool from brain ISF/CSF into blood, or measure CSF mHTT and blood HTT in the same HD carriers? Open.
> Searched: PubMed `(huntingtin OR mHTT) ∧ (CSF) ∧ (plasma OR blood) ∧ (efflux OR clearance OR transport*)`, 7 hits, none such a join (rd/2026-12-15-0952). Seven hits and no join is "not found", not "false".

Near misses, each on its own terms:

> L283. NfL is joined across CSF and plasma, while mHTT is measured in CSF only; recorded phase no for an mHTT CSF-blood join, r = 0.4, human. [P] PMID 42876089: "Plasma NfL showed parallel increases and strongly correlated with CSF NfL (ρ = 0.88, P < 0.001)." Reading [R]: the join is made for NfL, not HTT; absence of a plasma mHTT measure in the abstract is not a finding that plasma mHTT is absent.
>
> L294. Total HTT measured in CSF and plasma of the same 6 manifest HD patients, with a CSF:plasma ratio, r = 0.2, human. [P] PMID 36557263: "Measurement of total HTT levels did not change in CSF ( Figure 1 D, 104%) and plasma ( Figure 1 E, 95%), and the ratio of CSF:plasma HTT did not change ( Figure 1 F, 109%)". Reading [R]: total HTT, not mutant; no correlation reported.
>
> L300. Oral branaplam 56 mg weekly lowers mHTT in CSF and HTT mRNA in blood in the same HD carriers, r = 0.3, human trial. [P] PMID 41491108: "Mean percentage (s.e.) change from baseline to week 9 in CSF mHTT was −22.3% (3.34; 17 participants) with branaplam 56 mg compared with −6.4% (15.05; 5 participants) with placebo at week 9" and "Branaplam 56 mg weekly interacted with the target, leading to a decrease in HTT mRNA and an increase in HTT pseudoexon (PS50A) inclusion in blood (Supplementary Fig. 2)." Reading [R]: co-movement under one drug is not transport of one HTT pool; the blood side is mRNA, not protein.

Next deciding source, as the hunt file names it: blood mHTT beside CSF mHTT in the same carriers (HD-CSF, PMID 30209243, full text not opened).

In one line: a throughline can suggest a join; only a quoted source can state it. Until then the join stays a question, and the sourced sides keep their own records.

## 6. Open points for Steven and the rd desk

1. Do the six actions as written in [`pdl/DEFINITIONS.md`](../../pdl/DEFINITIONS.md) read right? How `;` works inside a plain-English PDL sentence is not spelled out there. [open]
2. L283 is recorded as phase no "for an mHTT CSF↔blood join", while its own note says absence of a plasma mHTT measure is not a finding that plasma mHTT is absent. Should it stay "no", or become an open question? This draft does not change the record.
3. Whether and where any of this goes outward to the fleet is Steven's decision, each time.

The two earlier sidecar files (`rd-pdl-walkthrough/example-1-L72.pdl`, `example-2-csf-blood-join.pdl`) held only the parser-form versions of these examples and are removed in this rewrite; both examples now live in this file.

Created with AI assistance.
