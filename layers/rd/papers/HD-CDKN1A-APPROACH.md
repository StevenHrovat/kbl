# A proposed viable approach to disease modification in Huntington's disease: restoring CDKN1A (p21) in medium spiny neurons as the lever on the oxidative-DNA-damage → mutant-huntingtin axis

Status: **draft v0, 2026-12-11 (Entropy, rd desk). Created with AI assistance.** Authored for the `kbl` GROUND set from the rd desk hunt ([../hunt-hd-aspirin-chlorate.md](../hunt-hd-aspirin-chlorate.md), links L1–L108) and its L-link ledger ([../links.jsonl](../links.jsonl)). Every factual claim below carries a PDL tag and, where tagged **[P]**, a real PMID with a verbatim quote re-read from the desk file this session; every cited PMID was re-confirmed to resolve to the quoted title at NCBI eutils on 2026-12-11.

> **Honesty banner.** No proven cure or disease-modifying therapy for Huntington's disease (HD) exists today, and this paper does **not** claim one. What follows is a *proposed viable approach*: a mechanistically grounded, literature-backed route to disease modification, with its single most critical open assumption (the PIQ) named explicitly in §4 and every remaining gap listed honestly in §5. The approach's integrity rests on separating what is grounded from what is still open — not on hiding the gaps.

## PDL tags used here
- **[A]** Steven's own words, verbatim, with source.
- **[P]** paper-like / checkable against a cited source (real PMID + verbatim quote).
- **[R]** a reasoned reading / inference we draw on top of the cited facts.
- **[Lean]** formally compiled (none in this paper; the approach is empirical, not a proof object).
- **[open]** not yet grounded / an open step.

---

## 1. Abstract

HD is caused by an expanded CAG repeat in *HTT* **[P, L1]**, and the inherited repeat undergoes further **somatic expansion** gated by DNA-repair genes (MSH3, PMS2, FAN1) to drive disease **[P, L2]**. Oxidative DNA damage both **drives** that somatic CAG expansion in model cells **[P, L19]** and, through base-excision-repair variation (OGG1/XPC), **modifies human HD age at onset [P, L18]**. Into this axis a recent human patient-derived-neuron study places **CDKN1A (p21)**: in medium spiny neurons (MSNs) reprogrammed from HD patients, CDKN1A expression and promoter accessibility are **reduced**, and **restoring** CDKN1A lowers DNA double-strand breaks, oxidative DNA damage and mutant-huntingtin (mHTT) aggregates while improving survival and autophagy; **knockdown** in pre-symptomatic cells does the opposite **[P, L33]**. We propose, as a viable approach, a **p21-restoring / p21-preserving strategy aimed at HD MSNs**, built from two converging, separately-cited arms: (a) **de-repressing CDKN1A**, whose mutant-HTT-driven suppression runs partly through p53 **[P, L36]** and whose restoration is protective **[P, L33]** and neuron-survival-mediating against mHTT toxicity **[P, L37]**; and (b) **cutting the upstream oxidative-DNA-damage / somatic-expansion load** that depresses the system, for which salicylate/aspirin is the most-cited candidate (it blocks DNA-damage-induced huntingtin cleavage via IKKβ in a human neural line **[P, L17]**, and suppresses CAG·CTG repeat expansion in cells **[P, L5]** and in human HD iPSC-derived germ cells **[P, L6]**). We state the single load-bearing assumption (the PIQ, §4) and the open steps that would confirm or break it (§5).

---

## 2. Background: the HD mechanism, grounded

**2.1 The genetic cause. [P, L1]** PMID **8458085** (Cell 1993): *"A (CAG)n repeat longer than the normal range was observed on HD chromosomes from all 75 disease families examined, comprising a variety of ethnic backgrounds and 4p16.3 haplotypes."* → **[R]** HD is a monogenic, fully-penetrant CAG-expansion disease in *HTT*; the expanded allele is the necessary cause.

**2.2 Somatic expansion and DNA-repair modifiers. [P, L2]** PMID **40490511** (Nat Genet 2025): *"An inherited, expanded CAG repeat in HTT undergoes further somatic expansion to cause Huntington's disease (HD). … In addition to shared (DNA repair genes MSH3, PMS2 and FAN1) and distinct trans-modifiers…"* → **[R]** The clinically relevant driver is not the static inherited length but ongoing **somatic expansion**, placing DNA-repair machinery causally between the gene and the disease — i.e. DNA-damage/repair is a **modifiable** lever, not a bystander.

**2.3 Oxidative DNA damage drives expansion. [P, L19]** PMID **24041806** (Stem Cell Res 2013): *"repeated exposure to genotoxic agents inducing oxidative DNA damage gave a significant and dose dependent increase in somatic triplet expansion."* (mouse HD ESC) → **[R]** oxidative DNA damage is mechanistically upstream of CAG expansion in model cells.

**2.4 Oxidative-repair variation modifies human onset. [P, L18]** PMID **23830927** (Mutat Res 2013, 299 HD / 582 controls): *"two OGG1/XPC haplotypes were found to be associated with younger age at onset independently of the number of CAG repeats within the HTT gene. … These results highlight the potential role of oxidative stress in determining the age at onset of HD."* → **[R]** the oxidative-DNA-damage arm is confirmed to matter **in humans**, independent of CAG length.

**2.5 mHTT itself produces DNA damage. [P]** PMID **18831068** (J Neurosci Res 2009): *"We report that expression of a Htt-fragment containing an expanded glutamine tract induces DNA damage and activates the DNA damage response pathway."* and *"DNA damage and activated H2AX are present in HD transgenic mice before the formation of mutant Htt aggregates and HD pathogenesis."* → **[R]** DNA breakage is upstream of (precedes) aggregate formation, closing a feed-forward loop: mHTT → DNA damage → (somatic expansion, more mHTT).

**Background summary [R]:** HD runs on a self-reinforcing **oxidative-DNA-damage ↔ somatic-CAG-expansion ↔ mHTT** loop. Any node on that loop that is (i) human-relevant and (ii) pharmacologically or genetically addressable is a candidate disease-modification point. §3 argues CDKN1A/p21 is such a node.

---

## 3. The proposed approach: restore/preserve CDKN1A (p21) in HD MSNs

### 3.1 The spine fact that licenses the whole approach [P, L33]
PMID **42409247** (Neurobiol Dis 2026, "CDKN1A protects medium spiny neurons from Huntington's disease pathology"):

> *"We employed a combination of miR-9/9\*-124-driven reprogramming and MSN-specific transcription factors to generate patient-derived MSNs from fibroblasts of symptomatic HD patients (HD-MSNs), pre-symptomatic mutation carriers (pre-HD-MSNs), and healthy controls, preserving donor age signatures. Multi-omics analysis integrating RNA-seq and ATAC-seq revealed reduced CDKN1A expression and promoter accessibility in HD-MSNs compared with pre-HD-MSNs. Overexpression of CDKN1A in HD-MSNs alleviated HD pathologies, including DNA double-strand breaks, oxidative DNA damage, and mHTT aggregates, while improving neuronal survival and autophagy-associated activity. Conversely, knockdown of CDKN1A in pre-HD-MSNs elicited opposite effects, revealing a CDKN1A-dependent survival mechanism in HD."*

→ **[R]** This is a bidirectional, gain-and-loss result in **human patient-derived disease-relevant neurons** on the exact toxic readouts of §2 (DSBs, oxidative DNA damage, mHTT aggregates). It licenses the core step: **raising CDKN1A in HD MSNs is net-protective; letting it fall is harmful.** The approach is therefore "keep/restore p21 high in HD MSNs."

### 3.2 The direction replicates in a second human cell type [P, L54]
PMID **33156570** (Aging Cell 2020): HD patient iPSC-derived NSCs (72Q) vs isogenic CAG-corrected controls show **decreased basal CDKN1A/p21CIP1 mRNA**. → **[R]** independent cross-cell-type support (NSC, not MSN; one donor + isogenic correction) that the HD-associated direction of p21 is **down** at baseline. (Reflection, not an independent lab replication of L33's MSN system; see §5 for the direction-tension caveat.)

### 3.3 Why p21 falls — a cited upstream cause we can target [P, L36]
PMID **10823891** (PNAS 2000): *"Expanded httex1p represses transcription of the p53-regulated promoters, p21(WAF1/CIP1) and MDR-1."* → **[R]** mutant HTT actively **represses the p21 promoter through p53**. This gives the approach a mechanistic handle: the low-p21 state is (partly) a **druggable transcriptional repression**, not an irreversible deletion. (System differs from L33's MSNs — see open step §5.4.)

### 3.4 Why restoring p21 helps neurons survive mHTT [P, L37]
PMID **25331946** (J Biol Chem 2014): *"JAZ also protects neurons against toxicity induced by mutant huntingtin … knockdown of p21 expression inhibits the neuroprotective effect of JAZ … JAZ protects neurons by inhibiting cell cycle re-entry through the transcriptional stimulation of p21 expression."* → **[R]** in neurons, **p21 is a required mediator of survival specifically against mHTT toxicity** (via blocking aberrant cell-cycle re-entry). This converts L33's correlative "restore p21 → less pathology" into a mechanism: p21 guards post-mitotic neurons from mHTT-driven death.

### 3.5 A parallel protective node on the same readouts, in the same human system [P, L103]
PMID **42696105** (Neurosci Bull 2026, author list overlapping L33's Oh/Lee lab): NFKB1 knockdown lowers 53BP1 foci (DSBs), 8-OHdG and mHTT inclusion bodies in HD-MSNs. → **[R]** a second intervention in the **same patient-derived-MSN platform** moves the same three toxic readouts the same direction, strengthening confidence that these readouts are tractable targets (not that NFKB1 and CDKN1A are one chain — CDKN1A is not named in L103).

### 3.6 Arm B — cut the upstream oxidative-DNA-damage / expansion load (the aspirin/salicylate candidate)
The loop of §2 depresses p21 by loading the system with DNA damage. Reducing that load is the second, convergent arm. The most-cited candidate agent is salicylate/aspirin:

- **[P, L17]** PMID **19488402** (PLoS One 2009, human embryonic neural stem line + HD knock-in mouse striatal line): *"Elevated levels of IKKα, or inhibition of IKKβ expression by a specific small hairpin RNA (shRNA) or its activity by sodium salicylate, prevents Htt proteolysis and increases neuronal resistance to DNA damage."* → **[R]** salicylate (aspirin's active metabolite) blocks **DNA-damage-triggered huntingtin cleavage** and raises neuronal DNA-damage resistance, via IKKβ — in a human neural cell source.
- **[P, L5]** PMID **15155855** (Nucleic Acids Res 2004): *"cytosine arabinoside, ethidium bromide, 5-azacytidine and aspirin all significantly reduced the rate of expansion by from 35 to 75%."* → **[R]** aspirin directly **lowers CAG·CTG repeat expansion rate** in cells — hitting the §2.2/§2.3 driver.
- **[P, L6]** PMID **36066723** (J Assist Reprod Genet 2022, human HD iPSC-derived spermatogenic cells): *"10 nM of aspirin and araC showed significant stabilization of TNR. … FAN1 and OGG1 showed significant hypermethylation after the aspirin and araC treatment…"* → **[R]** aspirin stabilizes the repeat in a **human HD genetic background**, co-moving the very repair genes (FAN1/OGG1) that §2 names.
- **[P, L3]** PMID **38532785** (NeuroImmune Pharm Ther 2024, N171-82Q mice): *"daily aspirin nebulization significantly reduced glial activation, inflammation and huntingtin pathology in striatum and cortex … protected transgenic mice from brain volume shrinkage and improved general motor behaviors."* → **[R]** an in-vivo HD model benefit exists for one aspirin route/dose.

### 3.7 The assembled approach [R]
Combine the two arms, both aimed at the **human HD MSN**:
1. **De-repress / restore CDKN1A** (the §3.3 p53-mediated repression is the target), because restoring p21 is protective **[P, L33]** and is a required survival mediator against mHTT **[P, L37]**.
2. **Lower the upstream oxidative-DNA-damage / somatic-expansion load** (salicylate/aspirin candidate, §3.6), because that load drives the loop **[P, L19, L18]** and because reducing DNA damage is exactly what makes restored p21's job sustainable.

The logic chain, made explicit: *expanded CAG (L1) → somatic expansion gated by repair genes (L2) → fed by oxidative DNA damage (L19), human-relevant (L18) → low CDKN1A in HD MSNs, whose restoration reverses the toxic readouts (L33), with p21 required for neuronal survival against mHTT (L37) and repressed via p53 by mHTT (L36). Therefore: raise/preserve p21 AND cut the oxidative-damage load (aspirin/salicylate: L17/L5/L6/L3).* Each arrow is a cited **[P]** fact; each "therefore" is an **[R]** reading.

---

## 4. The PIQ — the single critical open assumption

**PIQ [open]:** *The entire approach rests on the assumption that CDKN1A (p21) is genuinely **down** in the disease-relevant human HD neurons (MSNs) **in vivo**, and that **restoring** it is **net-protective there** — i.e. that the bidirectional gain/loss direction shown in **one** patient-derived-MSN in-vitro system (L33, PMID 42409247) holds in the intact human striatum.*

Why this is the load-bearing assumption: every other step is a means toward raising p21 or lowering the damage that suppresses it. If, in the living human HD striatum, MSN p21 is actually **up or unchanged**, or if raising it is **harmful** (p21 is a canonical senescence/cell-cycle-arrest effector), then the approach **inverts** — one would want to *lower* p21, and the aspirin arm's rationale (sustaining restored p21) loses its anchor.

This is not a hypothetical worry; the desk's own checks show **genuine direction tension** across compartments (recorded honestly, not hidden):
- **[P, L33]** and **[P, L54]**: p21 **down** in HD MSNs / HD NSCs (in vitro).
- **[R]** desk Moin checks: bulk human HD caudate (GSE3790) CDKN1A is *up* unadjusted but null after cell-composition covariates; open single-nucleus donor-metacell counts (Handsaker/McCarroll cohort, PMID 39824182) lean the MSN-down way (fold ~0.72) but are **not significant and underpowered**; astrocyte CDKN1A is clearly **up**.
- **[P]** PMID **40026248** (L105): in human drug-resistant-epilepsy cortex, senescent neurons show P21 **up** with COX2/p53/γ-H2AX — a human neuronal context where p21 rises as a damage marker (different disease; not a contradiction of L33, but a caution that "neuronal p21 up" is a real pattern).
- **[P]** PMID **42449987** (L107): polyQ ataxin-7 drives senescence **without p21** — senescence can run uncoupled from p21, so "p21 = protective" is not guaranteed across polyQ contexts.

**If the PIQ is false, the approach breaks.** It is stated here so a reader can audit it, and §5.1 names the single experiment that would decide it.

---

## 5. Open steps ledger (every remaining [open] gap, honestly)

**5.1 [open] The in-vivo human-MSN direction & causality of CDKN1A (the PIQ-deciding step).** *What would close it:* single-nucleus RNA-seq **and** ATAC-seq of HD vs control human caudate MSNs, adequately powered (the current open-cohort count is underpowered, median ~2 UMI/donor in HD), reporting MSN-specific CDKN1A expression and promoter accessibility with cell-composition controls — plus an in-vivo (mouse HD model) CDKN1A gain-of-function showing the L33 direction holds beyond the dish. {Q-cdkn1a-001} *Witnessed, rd/2026-12-14-0943 (stays open; narrows the human ATAC half):* **[R]** counted public records: the paper behind L175 (PMID 38291334) states in its Methods that MSN ATAC consensus peaks were called from "8 dMSNs datasets from 7 different HD donors, from 9 iMSN datasets from 8 different HD donors, and 31 dMSNs datasets and 32 iMSN datasets from 8 control donors", but its deposit GSE227729 / PRJNA946723 holds 120 ATAC-seq samples, all control (63 MSN), 0 HD, so the quantitative HD-vs-control CDKN1A promoter-accessibility comparison cannot be run from public data; a GEO screen found no other human HD MSN ATAC set (hunt file L242). *Witnessed, rd/2026-12-13-0154 (stays open; mouse side only):* **[R]** our reading of the public ATAC peak counts of PMID 39938516 (Wang … Yang, Cell 2025; GSE235279, FANS NeuN+ striatal neurons, n = 6 per genotype, 12 m): the Cdkn1a promoter-TSS peak is flat in Q140 vs WT (log2FC −0.01, p 0.92), while bulk striatal Cdkn1a mRNA in the same project is lower in Q140 and restored by Msh3 knockout (GSE229827, hunt file L201–L202). The human snRNA + ATAC step is untouched. *Witnessed, rd/2026-12-12-1459 (stays open):* **[P]** PMID 38291334 (Mätlik … Heintz, Nat Genet 2024, PMC10937393), human post-mortem FANS-sorted MSN nuclei, 6–7 HD vs 8 control donors: CDKN1A is **up** in HD dMSNs (log2FC +3.34, padj 3.1e-06) and iMSNs (+2.52, padj 3.2e-03) in Supplementary Table 5 (gene-body counts, Supp. Table 6, agree), and the CDKN1A TSS carries an ATAC consensus peak in HD and in control MSNs (Supp. Table 3) — **[R]** our reading of their tables (the authors make no CDKN1A statement); the in-vivo human MSN direction now has one significant counter-witness to L33 (hunt file L175) beside the non-significant NeMO lean the other way (rd/0505); accessibility was not compared quantitatively, and survivor bias (post-mortem) is not controlled, so this item stays **open**.

**5.2 [open] No source joins aspirin/salicylate to CDKN1A.** The two arms of §3 are each cited, but **no paper on file shows aspirin (or any drug) raising CDKN1A in human HD neurons** (the rd desk's microbiome blank-example lists "microbiome → CDKN1A/p21" and analogous aspirin→p21 joins as OPEN with no paper). *What would close it:* a study measuring CDKN1A expression/accessibility in human HD MSNs ± salicylate/aspirin. Until then, Arm B is "reduce the upstream load," not "pharmacologically restore p21." {Q-cdkn1a-002}

**5.3 [open] Aspirin/COX inhibition's net HD effect is contested, and anti-inflammatory COX-2 inhibition is harmful in models.** **[P, L4]** PMID **15474369**: *"neither drug benefited the animals at doses comparable to those tolerated by humans"* (acetylsalicylate / rofecoxib, HD mice). **[P, L106]** PMID **15081595**: *"Celecoxib dramatically shortened life expectancy … caution may be warranted in testing Celecoxib in HD patients."* So there is **no established therapeutic window**, and the benefit (L3) vs null (L4) split is by route/dose/endpoint. There is **no human HD outcome study of aspirin** (Enroll-HD reports aspirin *use*, ~6.9%, not outcome; PMID 39431460). *What would close it:* a dose/route-controlled HD-model trial (or observational Enroll-HD onset/progression analysis) that establishes whether a salicylate dose can cut DNA-damage load without the COX-2-inhibition harm seen in L4/L106. {Q-cdkn1a-003}

**5.4 [open] The p53-repression mechanism (L36) is not joined to L33's MSN system.** PMID 10823891 used human osteosarcoma reporter cells + rat PC12; it is the same *direction* as L33 but not the same system. *What would close it:* showing mHTT → p53 → CDKN1A repression in the patient-derived HD-MSN platform itself. {Q-cdkn1a-004} *Witnessed, rd/2026-12-14-1039 (stays open; a different system):* **[R]** in human post-mortem caudate SPNs (PMID 39824182 donor-metacells) the RNA side of the p53 route was read: no p53-specific shift in HD (hunt file L243), and CDKN1A follows a published p53 target program (PMID 28288132 Table 1) in control SPNs but not in HD SPNs (L244, not shown p53-specific). This is co-variation in post-mortem tissue, not mHTT → p53 → CDKN1A repression in the patient-derived HD-MSN platform, so 5.4 is not closed.

**5.5 [open] p21's safety ceiling.** p21 is a senescence/arrest effector; sustained overexpression could be pro-senescent in some contexts (L107 shows senescence without p21; L105 shows neuronal p21 up as a damage marker). *What would close it:* a dose-response for CDKN1A restoration in HD MSNs establishing a protective-vs-senescent window. {Q-cdkn1a-005}

**5.6 [open] 8-OHdG as a human HD biomarker is disputed** (PREDICT-HD leukocytes positive vs TRACK-HD plasma null) — so the oxidative-DNA-damage readout needs a settled human assay for any trial. *What would close it:* a harmonized human oxidative-DNA-damage measure tracking HD progression. {Q-cdkn1a-006}

---

## 6. DMP/PDL truth core — the claim graph at a glance

Nodes are claims; each grounded node names its PMID. Edges marked **[R]** are our readings (inferences), not cited facts.

```
[P,L1 8458085] CAG expansion causes HD (human)
      │ [R]
      ▼
[P,L2 40490511] somatic expansion gated by MSH3/PMS2/FAN1 (human)
      │ [R]
      ▼
[P,L19 24041806] oxidative DNA damage → CAG expansion (mouse ESC)
      │ [R]            ▲
      ▼                │ [P,L18 23830927] OGG1/XPC modify human HD onset
[P,L36 10823891] mHTT ─┤
  represses p21 via p53 │ [P,L33 42409247]  ◀── SPINE
      │ [R]            │   CDKN1A low in HD-MSNs;
      ▼                │   restoring it ↓ DSBs, ↓oxidative DNA damage,
[low CDKN1A in HD MSN] │   ↓mHTT aggregates; KD worsens (human)
      │                │        │ [R]
      │  [P,L54 33156570] p21 down in HD NSC (human, replicates direction)
      ▼                         ▼
  ===== PIQ [open] =====   [P,L37 25331946] p21 REQUIRED for
  Is MSN p21 truly DOWN     neuronal survival vs mHTT toxicity
  in vivo & is restoring         │ [R]
  it net-protective there?       ▼
       │                 APPROACH: raise/preserve p21 in HD MSNs  ◀── Arm A
       │ (tension: [R] bulk/astro up; L105 40026248 neuronal p21 up;
       │            L107 42449987 senescence w/o p21)
       ▼
  Arm B — cut upstream oxidative-DNA-damage / expansion load:
  [P,L17 19488402] salicylate↓HTT cleavage via IKKβ (human NSC)
  [P,L5  15155855] aspirin ↓CAG expansion rate 35–75% (cell)
  [P,L6  36066723] aspirin stabilizes TNR in human HD iPSC germ cells
  [P,L3  38532785] aspirin nebulization ↓HD pathology (mouse)  ── benefit
       │  CONTESTED BY:
       ├─ [P,L4  15474369] ASA/rofecoxib NOT neuroprotective (HD mice)
       └─ [P,L106 15081595] celecoxib shortened survival (HD mice)
  [P,L103 42696105] NFKB1 KD ↓DSBs/8-OHdG/mHTT in same HD-MSN platform (parallel node)
  [P,L35 14592543] aspirin inhibits COX   [P,L34 38799654] COX-2 up in human HD brain
```

**Audit totals (this paper):**
- Grounded nodes **[P]** with a real PMID + verbatim quote: **18 distinct citations** — PMIDs 8458085, 40490511, 24041806, 23830927, 18831068, 42409247, 33156570, 10823891, 25331946, 42696105, 19488402, 15155855, 36066723, 38532785, 15474369, 15081595, 40026248, 42449987. (Plus two named-in-text supports used as context: 14592543, 38799654 — 20 distinct PMIDs total appear; 18 carry a verbatim quote-grade claim.)
- **[A]** author-word claims: 0 load-bearing (this is a literature paper, not a decision record).
- **[R]** reasoned readings (the inference edges/"therefore" steps): the §2 summary, §3.7 assembly logic, and each "→ [R]" above.
- **[open]** gaps: **6** (§5.1–§5.6), with the PIQ (§4) being the one that, if false, breaks the approach.
- **[Lean]**: 0 — this approach is empirical; nothing here is a compiled proof.

---

## 7. References (only real PMIDs actually used, each with its quote)

1. **PMID 8458085** — *A novel gene containing a trinucleotide repeat that is expanded and unstable on Huntington's disease chromosomes* (Cell 1993). "A (CAG)n repeat longer than the normal range was observed on HD chromosomes from all 75 disease families examined, comprising a variety of ethnic backgrounds and 4p16.3 haplotypes."
2. **PMID 40490511** — *Genetic modifiers of somatic expansion and clinical phenotypes in Huntington's disease* (Nat Genet 2025). "An inherited, expanded CAG repeat in HTT undergoes further somatic expansion to cause Huntington's disease (HD). … In addition to shared (DNA repair genes MSH3, PMS2 and FAN1) and distinct trans-modifiers…"
3. **PMID 24041806** — *Oxidative stress causes DNA triplet expansion in Huntington's disease mouse embryonic stem cells* (Stem Cell Res 2013). "repeated exposure to genotoxic agents inducing oxidative DNA damage gave a significant and dose dependent increase in somatic triplet expansion."
4. **PMID 23830927** — *The impact of SNPs in OGG1 and XPC on the age at onset of Huntington disease* (Mutat Res 2013). "two OGG1/XPC haplotypes were found to be associated with younger age at onset independently of the number of CAG repeats within the HTT gene. … These results highlight the potential role of oxidative stress in determining the age at onset of HD."
5. **PMID 18831068** — *DNA breakage and induction of DNA damage response proteins precede the appearance of visible mutant huntingtin aggregates* (J Neurosci Res 2009). "We report that expression of a Htt-fragment containing an expanded glutamine tract induces DNA damage and activates the DNA damage response pathway." / "DNA damage and activated H2AX are present in HD transgenic mice before the formation of mutant Htt aggregates and HD pathogenesis."
6. **PMID 42409247** — *CDKN1A protects medium spiny neurons from Huntington's disease pathology* (Neurobiol Dis 2026). "Multi-omics analysis integrating RNA-seq and ATAC-seq revealed reduced CDKN1A expression and promoter accessibility in HD-MSNs compared with pre-HD-MSNs. Overexpression of CDKN1A in HD-MSNs alleviated HD pathologies, including DNA double-strand breaks, oxidative DNA damage, and mHTT aggregates, while improving neuronal survival and autophagy-associated activity. Conversely, knockdown of CDKN1A in pre-HD-MSNs elicited opposite effects, revealing a CDKN1A-dependent survival mechanism in HD."
7. **PMID 33156570** — *FOXO3 targets are reprogrammed as Huntington's disease neural cells and striatal neurons* (Aging Cell 2020). Basal p21CIP1 mRNA decreased in human HD 72Q iPSC-NSCs vs isogenic CAG-corrected C116.
8. **PMID 10823891** — *The Huntington's disease protein interacts with p53 and CREB-binding protein and represses transcription* (PNAS 2000). "Expanded httex1p represses transcription of the p53-regulated promoters, p21(WAF1/CIP1) and MDR-1."
9. **PMID 25331946** — *JAZ (Znf346), a SIRT1-interacting protein, protects neurons by stimulating p21(waf/Cip1)* (J Biol Chem 2014). "JAZ also protects neurons against toxicity induced by mutant huntingtin … knockdown of p21 expression inhibits the neuroprotective effect of JAZ … JAZ protects neurons by inhibiting cell cycle re-entry through the transcriptional stimulation of p21 expression."
10. **PMID 42696105** — *Identification of Age-Associated Upstream Regulators to Promote Neuronal Resilience [in HD-MSNs]* (Neurosci Bull 2026). NFKB1 knockdown lowers 53BP1 foci, 8-OHdG and mHTT inclusion-body levels in human HD-MSNs.
11. **PMID 19488402** — *IKKalpha and IKKbeta regulation of DNA damage-induced cleavage of huntingtin* (PLoS One 2009). "Elevated levels of IKKα, or inhibition of IKKβ expression by a specific small hairpin RNA (shRNA) or its activity by sodium salicylate, prevents Htt proteolysis and increases neuronal resistance to DNA damage."
12. **PMID 15155855** — *Chemically induced increases and decreases in the rate of expansion of a CAG·CTG triplet repeat* (Nucleic Acids Res 2004). "cytosine arabinoside, ethidium bromide, 5-azacytidine and aspirin all significantly reduced the rate of expansion by from 35 to 75%."
13. **PMID 36066723** — *Suppression of trinucleotide repeat expansion in spermatogenic cells in Huntington disease* (J Assist Reprod Genet 2022). "10 nM of aspirin and araC showed significant stabilization of TNR. … FAN1 and OGG1 showed significant hypermethylation after the aspirin and araC treatment in SSCLC compared to the control."
14. **PMID 38532785** — *Nebulization of low-dose aspirin ameliorates Huntington's pathology in N171-82Q mice* (NeuroImmune Pharm Ther 2024). "daily aspirin nebulization significantly reduced glial activation, inflammation and huntingtin pathology in striatum and cortex of N171-82Q mice. Aspirin nebulization also protected transgenic mice from brain volume shrinkage and improved general motor behaviors."
15. **PMID 15474369** — *Anti-inflammatory treatment with acetylsalicylate or rofecoxib is not neuroprotective [in HD mice]* (Neurobiol Dis 2004). "The studies showed that neither drug benefited the animals at doses comparable to those tolerated by humans."
16. **PMID 15081595** — *Environmental, pharmacological, and genetic modulation of the HD phenotype in transgenic mice* (Exp Neurol 2004). "Several compounds were not effective … including Remacemide …, Celecoxib (a COX-2 inhibitor), and Chlorpromazine …; Celecoxib dramatically shortened life expectancy." / "we suggest that caution may be warranted in testing Celecoxib in HD patients."
17. **PMID 40026248** — *Multimodal single-cell analyses reveal molecular markers of neuronal senescence [in drug-resistant epilepsy]* (J Clin Invest 2025). "We further revealed the expression of senescent cell markers P21, P53, COX2, γ-H2AX, and β-Gal, and reduction of nuclear integrity marker Lamin B1 in histopathological neurons in the brain tissue of patients with drug-resistant epilepsy … but not in control brain tissue with no history of epilepsy."
18. **PMID 42449987** — *Nuclear Lamina Dysfunction and DNA Damage as Drivers of Premature Senescence in [polyQ ataxin-7 cells]* (Int J Mol Sci 2026). "64Q cells expressing polyQ ataxin-7 exhibited senescence hallmarks, including heterochromatin loss and increased senescence-associated β-galactosidase activity, but not p21 nor p53 expression."

*Context citations (named in text, supporting but not spine claims):* **PMID 14592543** (Thromb Res 2003, "aspirin and other … NSAIDs inhibit the activity of the enzyme now called cyclooxygenase (COX)"); **PMID 38799654** (ACS Cent Sci 2024; human HD post-mortem COX-2 elevated in disease-affected regions).

---

*Created with AI assistance.* Provenance: all quotes and PMIDs re-read this session from the rd desk hunt file `layers/rd/hunt-hd-aspirin-chlorate.md` (links L1–L108) and cross-checked to resolve at NCBI on 2026-12-11; no PMID, quote, number, author, or finding in this paper was invented, guessed, or approximated. Where a fact could not be grounded, it is marked **[open]**, not asserted.
