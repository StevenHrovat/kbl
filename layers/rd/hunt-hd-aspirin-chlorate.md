# Hunt: DNA / Huntington / Huntingtin / Aspirin / Kaliumchlorat (potassium chlorate)

Status: **v0, started 2026-12-10 19:47 CET** by Front B (Moin + Opus worker), session `council/opengoat/sessions/rd/2026-12-10-1941/`. Built from PubMed E-utilities and Europe PMC searches stamped in that session's `hunt/` folder. Every link below has a witness (PMID + verbatim quote from the abstract or open full text). **Never invent a PMID.** Steven's uncited readings stay tagged as his readings, never as links.

Layer model: DESIGN-v0 (link = (A, why, B) with phase yes/no and graded yes-state r in 0..1; remainder undecided). Species and study type recorded per link. Tags: **[S]** source quote, **[R]** check, **[I]** interpretation (per layers/rd/README.md).

## Where the chain stands

| Link (pair) | Human published source? | Model / cell only? | Absent / not found? | Notes |
|---|---|---|---|---|
| HTT ↔ HD (DNA CAG expansion) | **yes** | — | — | Foundational; human families |
| DNA (CAG somatic instability) ↔ HD / HTT | **yes** | mouse / cell also | — | MMR genes MSH3, FAN1, PMS2 as modifiers (human GWAS + models) |
| Aspirin ↔ HD pathology | — | **mouse** (mixed: benefit and null) | human outcome study not found | Two mouse papers contradict each other on neuroprotection |
| Aspirin ↔ HTT (protein) | — | **mouse** (huntingtin pathology reduced) | no human | Nebulized aspirin in N171-82Q |
| Aspirin ↔ DNA / CAG instability | — | **cell** (mammalian; HD iPSC spermatogenic) | human HD not found | Aspirin reduced expansion rate in vitro / iPSC |
| Aspirin ↔ MMR / MSI (via Lynch) | **yes** (human RCT CAPP2; cell) | cell | — | Middle node only: aspirin ↔ MMR phenotype in Lynch / MSI cells, **not** tested in HD |
| Kir4.1 / K+ buffering ↔ HD | **partial** (human cortex Kir4.1 **unchanged** in one study; Tong cites subtle Kir4.1 mRNA drop in Grade 3 HD via Strand 2007 — Strand full text not opened here) | **mouse** strong (Tong 2014) | — | Model rescue clear; human Kir4.1 loss **not** confirmed by the 2024 human cortex study |
| Aspirin / salicylate ↔ Kir4.1 | — | — | **not found** (PubMed 0; EPMC title/abs 0 for aspirin+Kir4.1) | Salicylate activates **KATP** (not Kir4.1) in rat DCN neurons |
| Potassium chlorate ↔ HD / HTT | — | reagent only (HSPG sulfation block; huntingtin fibrils **not** taken up via that path) | no disease link | One paper uses chlorate as a tool; huntingtin fibrils differ from tau/α-syn |
| Potassium chlorate ↔ DNA / aspirin / HD chain | — | — | **not found** as a disease link | Chlorate literature is mostly plant N-use, explosives, microbial genetics, one fatal poisoning case |

**Single most promising testable next step (open, not a claim):** measure whether aspirin (or salicylate) changes **somatic CAG expansion rate** or **MSH3/FAN1 pathway activity** in a human HD cell system (fibroblasts / iPSC neurons), building on the cell CAG-suppression result (PMID 15155855) and the HD iPSC spermatogenic result (PMID 36066723), **without** assuming a Kir4.1 or chlorate step. Human Kir4.1 in striatum (not only cortex) remains an open measurement.

Steven's reading (discussion #27; **not** a link): a med-data search suggested a link between Aspirin, Huntington Disease and Huntingtin; Kaliumchlorat named. This file is the council's hunt of published sources against that reading.

---

## Links (each with witness)

### L1. (HTT CAG expansion, causes, HD) — phase **yes**, r = 0.8 (placeholder; single foundational witness, human)

- Species: **human**. Study: gene identification / family chromosomes.
- **[S]** PMID 8458085 (1993) Cell: "A (CAG)n repeat longer than the normal range was observed on HD chromosomes from all 75 disease families examined, comprising a variety of ethnic backgrounds and 4p16.3 haplotypes."
- **[I]** Human-sourced; IT15 = huntingtin. Desk sessions also passed HTT~HD readings (e.g. tasks 074ad05317ab, bfe78d4884a0).

### L2. (somatic CAG expansion / MMR modifiers, associated_with, HD clinical trajectory) — phase **yes**, r = 0.67

- Species: **human** (GWAS). Study: genetic modifiers.
- **[S]** PMID 40490511 (2025) Nat Genet: "An inherited, expanded CAG repeat in HTT undergoes further somatic expansion to cause Huntington's disease (HD). … In addition to shared (DNA repair genes MSH3, PMS2 and FAN1) and distinct trans-modifiers…"
- **[I]** Places DNA repair between the expanded HTT allele and clinical HD. Does **not** name aspirin.

### L3. (aspirin, treats / ameliorates pathology, HD) — phase **yes**, r = 0.5 — **mouse only**

- Species: **mouse** (N171-82Q). Study: animal.
- **[S]** PMID 38532785 (2024) NeuroImmune Pharmacol Ther: "daily aspirin nebulization significantly reduced glial activation, inflammation and huntingtin pathology in striatum and cortex of N171-82Q mice. Aspirin nebulization also protected transgenic mice from brain volume shrinkage and improved general motor behaviors."
- **[I]** Model-only. Dose/route are experimental (nebulized low-dose).

### L4. (acetylsalicylate / rofecoxib, treats, HD) — phase **no** (null in the same class of models), r = 0.5 — **published contradiction of L3's class**

- Species: **mouse** (R6/2 and N171-82Q). Study: animal.
- **[S]** PMID 15474369 (2004) Neurobiol Dis: "The studies showed that neither drug benefited the animals at doses comparable to those tolerated by humans." (acetylsalicylate and rofecoxib from weaning; weight, behavior, atrophy endpoints.)
- **[I]** **Clear published contradiction** of a simple "aspirin is neuroprotective in HD mice" claim when oral/anti-inflammatory dosing is used. L3 and L4 differ in route, dose, endpoint and year; both are mouse. Neither is human.

### L5. (aspirin, suppresses expansion of, CAG*CTG / TNR) — phase **yes**, r = 0.5 — **cell**

- Species: mammalian cells (in vitro). Study: in_vitro.
- **[S]** PMID 15155855 (2004) Nucleic Acids Res: "cytosine arabinoside, ethidium bromide, 5-azacytidine and aspirin all significantly reduced the rate of expansion by from 35 to 75%." Context: somatic mosaicism of repeat length in HD and myotonic dystrophy named in the opening.
- **[I]** Direct aspirin↔DNA-repeat link in cells. Not a human HD trial.

### L6. (aspirin, stabilizes / suppresses, TNR in HD spermatogenic cells) — phase **yes**, r = 0.5 — **human iPSC → germ-like cells**

- Species: **human** cells (HD hiPSC lines, 44Q and 180Q) differentiated toward spermatogonial stem cell-like cells. Study: in_vitro.
- **[S]** PMID 36066723 (2022) J Assist Reprod Genet: "In HD2, 10 nM of aspirin and araC showed significant stabilization of TNR. … When the methylation profile of HD cells was analyzed, FAN1 and OGG1 showed significant hypermethylation after the aspirin and araC treatment in SSCLC compared to the control."
- **[I]** Closest published step from aspirin to HD DNA instability in a human genetic background. Germ-line / spermatogenic context, not striatal neurons. FAN1 methylation change is reported; mechanism open.

### L7. (aspirin, suppresses MSI / mutator phenotype, MMR-deficient cells) — phase **yes**, r = 0.5 — **cell; middle node**

- Species: human cancer cell lines (MMR-deficient). Study: in_vitro.
- **[S]** PMID 9736731 (1998) PNAS: "microsatellite instability (MSI) in colorectal cancer cells deficient for a subset of the human mismatch repair (MMR) genes (hMLH1, hMSH2, and hMSH6), is markedly reduced during exposure to aspirin or sulindac … This effect was reversible, time and concentration dependent, and appeared independent of … cyclooxygenase function."
- **[I]** Bridges aspirin to MMR/MSI. **Not** HD. Useful only as a middle-node hypothesis toward L5/L6.

### L8. (aspirin, reduces colorectal cancer incidence, Lynch syndrome carriers) — phase **yes**, r = 0.67 — **human RCT**

- Species: **human**. Study: rct (CAPP2).
- **[S]** PMID 22036019 (2011) Lancet: "600 mg aspirin per day for a mean of 25 months substantially reduced cancer incidence after 55.7 months in carriers of hereditary colorectal cancer."
- **[I]** Human aspirin↔MMR-related disease. **Not** HD. Do not promote to an HD link.

### L9. (astrocyte Kir4.1 deficit / elevated extracellular K+, associated_with / contributes to, HD neuronal dysfunction) — phase **yes**, r = 0.5 — **mouse**

- Species: **mouse** (R6/2, Q175). Study: animal.
- **[S]** PMID 24686787 (2014) Nat Neurosci (open PMC4064471): abstract: "symptom onset in R6/2 and Q175 HD mouse models was not associated with classical astrogliosis, but was associated with decreased Kir4.1 K(+) channel functional expression, leading to elevated in vivo striatal extracellular K(+), which increased MSN excitability in vitro. Viral delivery of Kir4.1 channels to striatal astrocytes restored Kir4.1 function, normalized extracellular K(+), ameliorated aspects of MSN dysfunction, prolonged survival and attenuated some motor phenotypes in R6/2 mice."
- Full-text note (PMC4064471, opened 19:51 CET): "implying that mHTT–Q145 does not directly affect Kir4.1 ion channel function" (HEK-293 coexpression).
- **[I]** Strong model link potassium buffering ↔ HD signs. mHTT does not directly block Kir4.1 in HEK assay (same paper).

### L10. (Kir4.1 protein immunoreactivity, associated_with, human HD cortex) — phase **no** (unchanged), r = 0.5 — **human; contradicts a simple "human Kir4.1 loss" reading of L9**

- Species: **human** (postmortem MTG; 29 HD, 35 controls). Study: case_control / tissue array.
- **[S]** PMID 38844243 (2024) Neurobiol Dis: "In contrast, Kir4.1, GLT-1, and AQP4 immunoreactivity levels were unchanged in HD."
- **[I]** **NEW human published source against** cortical Kir4.1 loss. Does not measure striatum/caudate; does not measure function.

### L11. (Kir4.1 mRNA, reduced in, human HD Grade 3) — phase **yes**, r = 0.33 — **human, secondary citation only**

- Species: **human** (as cited). Study: cited transcriptome (Strand et al. 2007, PMID 17959817).
- **[S]** Tong et al. 2014 full text (PMC4064471): "This recalls transcriptome analysis of R6/2 mice at ∼P63, but differs from human postmortem analysis, where Kir4.1 mRNAs were significantly, albeit subtly, reduced in Grade 3 stages of HD 28." Ref 28 = PMID 17959817.
- **[R]** Strand 2007 abstract (opened) does **not** name Kir4.1; Strand full text was not successfully opened this session (PMC XML thin). **Open step:** verify the Kir4.1 mRNA claim in Strand's data tables/supplement before raising r.
- **[I]** Weak until Strand is checked. Tong's own mouse Kir4.1 mRNA was **not** significantly reduced; protein/function was.

### L12. (extracellular K+ elevated, associated_with, HD and other neurodegeneration models) — phase **yes**, r = 0.5 — **mouse**

- Species: **mouse** (R6/2 among others). Study: animal.
- **[S]** PMID 38462589 (2024) Brain: "cortical [K+]e was consistently elevated in Alzheimer's disease (APP/PS1), amyotrophic lateral sclerosis (ALS) (SOD1G93A) and Huntington's disease (R6/2) models. … In particular, the inwardly rectifying potassium channel Kcnj10 was downregulated in ALS and Huntington's disease models but not in normal ageing"
- **[I]** Supports L9; still model. Names Kcnj10 (=Kir4.1).

### L13. (normal human glia transplant, restores interstitial K+ homeostasis, R6/2 HD mice) — phase **yes**, r = 0.5 — **chimera (human glia in mouse)**

- Species: human glial progenitors in mouse host. Study: animal / cell transplant.
- **[S]** PMID 27273432 (2016) Nat Commun: "striatal transplantation of normal glia rescues aspects of electrophysiological and behavioural phenotype, restores interstitial potassium homeostasis, slows disease progression and extends survival in R6/2 HD mice."
- **[I]** Ties human glia potassium handling to HD mouse phenotype. Not an aspirin or chlorate link.

### L14. (chlorate, blocks HSPG-mediated uptake of, tau / α-synuclein fibrils — **not** huntingtin fibrils) — phase **no** for huntingtin uptake via HSPG, r = 0.5 — **cell / in vivo tool**

- Species: cultured cells, primary neurons, in vivo mouse (tau). Study: in_vitro / animal.
- **[S]** PMID 23898162 (2013) PNAS: "This is blocked in cultured cells and primary neurons by heparin, chlorate, heparinase, and genetic knockdown of a key HSPG synthetic enzyme, Ext1. … Finally, uptake and seeding by α-synuclein fibrils, but not huntingtin fibrils, occurs by the same mechanism as tau."
- **[I]** The **only** PubMed hit for chlorate AND (huntington* OR huntingtin). Chlorate is a sulfation inhibitor here. Huntingtin fibrils are explicitly **excluded** from the HSPG uptake path. **Not** a disease link to Kaliumchlorat.

### L15. (salicylate, activates, KATP channels) — phase **yes**, r = 0.5 — **rat; not Kir4.1**

- Species: **rat** DCN cartwheel neurons. Study: animal / slice.
- **[S]** PMID 35569546 (2022) Eur J Pharmacol: "We concluded that salicylate in millimolar concentrations opens KATP channels in DCN cartwheel neurons, inhibiting spontaneous firing of these neurons, probably by activating AMPK and reducing mitochondrial ATP synthesis."
- **[I]** Potassium-channel pharmacology of salicylate exists, but for **KATP**, not Kir4.1. PubMed: `salicylate AND (Kir4.1 OR KCNJ10)` → **0**; `aspirin AND (Kir4.1 OR KCNJ10)` → **0** (searches 19:47 CET).

### L16. (aspirin acetylation, impedes aggregation of, neurodegenerative proteins including HD models) — phase **yes**, r = 0.5 — **cell / C. elegans**

- Species: human neuroblastoma cells; C. elegans models. Study: in_vitro / animal.
- **[S]** PMID 28537433 (2017) Antioxid Redox Signal: "Aspirin was substantially more effective than salicylate in reducing or delaying aggregation in human neuroblastoma cells grown in vitro, and in Caenorhabditis elegans models of human neurodegenerative diseases in vivo." Aims name Huntington's disease among the disorders characterized by aggregates.
- **[I]** Aggregation / acetylation path, not Kir4.1 or chlorate. PubMed `aspirin acetylation huntingtin` → **0** direct hits (19:48 CET).

---

## Absent pairs (witnessed "not found")

| Query (PubMed E-utilities unless noted) | Count | Stamp (CET) |
|---|---|---|
| salicylate AND (Kir4.1 OR KCNJ10) | 0 | 19:47:04 |
| aspirin AND (Kir4.1 OR KCNJ10) | 0 | 19:47:04 |
| aspirin acetylation huntingtin | 0 | 19:48:49 |
| Enroll-HD concomitant medication anti-inflammatory | 0 | 19:48:50 |
| EPMC TITLE_ABS:"Kir4.1" AND (aspirin OR salicylate OR acetylsalicylic) | 2 hits, neither is aspirin–Kir4.1 disease link (ketamine–Kir4.1; Pax3 cochlea) | 19:53:48 |
| chlorate AND (huntington* OR huntingtin) | 1 (= L14 only) | 19:47:02 |
| (serum potassium OR hypokalemia OR hyperkalemia) AND huntington disease | 16, none establishing a human HD–serum-K therapeutic link on title scan; Westphal / Na/K-ATPase historical items only | 19:48:48 |

---

## Hunt method (this session)

- PubMed: `esearch` + `esummary` + `efetch` via E-utilities (`hunt/es.py`, `hunt/ef.py`); query logs `q1.txt`–`q4.txt`; abstracts `abs1.txt`–`abs6.txt`.
- Europe PMC: REST search (`epmc1.txt`, `epmc2.txt`).
- Full text opened: Tong 2014 PMC4064471 (`tong2014.xml` via NCBI PMC efetch). Strand 2007 PMC full text not usable this run.
- No PMID invented; every positive link quotes a fetched abstract or open full text.

## Open steps

1. Open Strand 2007 (PMID 17959817) data for the Kir4.1 mRNA claim Tong cites (L11).
2. Search human HD striatum/caudate for Kir4.1 protein/function (L10 is cortex MTG only).
3. Human observational data on aspirin use vs HD onset/progression (Enroll-HD meds) — not found under the queries above.
4. Any primary literature tying **potassium chlorate** (Kaliumchlorat) to HD biology beyond the HSPG reagent use — not found.
5. Desk tasks naming HTT/HD/aspirin/Kir4.1 were scarce on the board this session; potassium–channelopathy / KCNJ11 map steps were taken instead (see session README).
