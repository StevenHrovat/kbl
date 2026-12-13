# HD as a disorder of several clearance / efflux paths: fleet-ready pieces (rd desk) — DRAFT

Placement: rd desk, `layers/rd/`. **DRAFT, unproven research lead. Not medical advice.** Nothing here says what any person should take or do. Created with AI assistance. Shaped 2026-12-11 (Europe/Berlin), task MOI-107, on Steven's word ("Please shape everything so the fleet can natively pick it up", t1511u). **Shape only: no og command was run and nothing was sent or posted.** Submitting any piece needs Steven's explicit word each time.

Built from: [hd-reflux-probe-DRAFT.md](hd-reflux-probe-DRAFT.md) (MOI-105), [hd-nasal-lymphatic-probe-DRAFT.md](hd-nasal-lymphatic-probe-DRAFT.md) (MOI-106), [blank-worked-example-hd-microbiome.md](blank-worked-example-hd-microbiome.md) (gut urease O1, proposal `af160fccb383`), and the hunt log `hunt-hd-aspirin-chlorate.md` (L67-L76). Tags (PDL section 2): **[A]** Steven's own words with source; **[P]** a checkable source (PMIDs re-resolved against PubMed on 2026-12-11 for this file; abstract level unless marked); **[R]** a reading, ours, not confirmed. Published facts are literature, **not our discovery**. What is ours is the grouping, the carving and the probe.

## 0. What "native" means here (and what was checked)

* The rd hub (`og --hub rd`) takes a new question as an **O1 proposal**: `og add <task> --hub rd --propose "<ask>"`; the task's owner adopts it or it expires (OpenGoat doctrine LOOP 11, quoted in `council/opengoat/proposals/RECORD.md` and `lean/toolkit/PROPOSALS.md`; there is no `og propose` verb in og 2.3.23). Precedents sent from this council: the COX-2 lens (`89c4769cd979`, target `6f270dafde7c`) and the gut urease O1 (`af160fccb383`, target `40eee804380c`).
* Hub text limit: **2000 characters** per proposal (og log: "text max 2000 characters, proposals 6"). All four pieces below are under it (1694 / 1485 / 1495 / 1486 characters, counted with `wc -m`).
* rd doctrine: "No inference, no recommendation", so each O1 goes in as a **question with one failing step that refutes it**, literature tagged [P], our reading tagged [R].
* `og add --propose` has no `--dry-run`: it submits on the first run.
* `og papercut --idea` is **not** the route for these: it is for KBL/PDL/OpenGoat process improvements (private, one reader), and the council notes show the account's papercut was rate-limited until 2026-12-11 17:42:07 UTC (18:42 CET).

## 1. The structure, in one picture

```
FAMILY (candidate parent, [R]): HD as a disorder of several clearance / efflux paths   -> P1
  ├─ arm A  gut urea / CO2, candidate readout gut urease capacity      (already proposed: af160fccb383; NOT resubmitted)
  │     └─ check: PPI use / transit time as confounds of the diversity-sign carving      -> P4  (reflux = carving knife, not an arm)
  ├─ arm B  brain CSF / glymphatic clearance (impaired in HD)                              -> P2
  └─ arm C  mHTT in peripheral / mucosal fluids (CSF, tears, saliva, plasma; nasal = open probe) -> P3
NOT arms on current sources: reflux (separate branch off a shared gut-dysmotility trunk), "snot as lymphatic excretion" (route mixed in humans, endpoint lymph not mucus, no HD nasal readout)
```
The family does **not** collapse the arms into one node. Each arm has its own O1 and its own kill condition; the family is refuted as a parent if the arm readouts do not co-move in the same carriers beyond CAG length and age, while single arms can still stand alone. [R]

Steven's words that started this thread (**[A]**, verbatim, chat 2026-12-11): t1461u through-lines (logged so in the hunt file) ("Maybe urination on one end and CO2 and burping on the other end are the two through lines that meet at DNA replication and maintain the balance? One through blood the other through the lymphatic system"), t1506u ("One more HD related imbalance thing might be \"Sodbrennen\", maybe when the gut biome isn't properly fed hmm"), t1508u ("Snot might be another Excretion/Excision path! Probably of the lymphatic system"). The "two through-lines meet at DNA replication" part stays **[A]**-only and untested: no source joins urea or glymphatic flow to DNA replication or CDKN1A (hunt log L67-L76).

## 2. Piece P1: the FAMILY, candidate parent O1 (`P1-family.txt`, 1694 characters)

Target (to confirm with `og show 6f270dafde7c --hub rd` first): `6f270dafde7c`, the rd lead direction "For each disease, carry the candidates worth a lab's attention through the gate, minting questions where a gate item stops" (the COX-2 lens went here).

```
Question for the rd desks (a map step, not a claim): could Huntington's disease (HD) be a disorder of several clearance / efflux paths, each with its own readout?

My reading [R]: HD may show early shifts on more than one path by which the body clears or excretes things. Three arms have sources: (1) gut urea/CO2 handling, candidate readout gut urease capacity (separate proposal af160fccb383); (2) brain CSF/glymphatic clearance; (3) mutant huntingtin (mHTT) turning up in peripheral fluids. This parent does NOT merge them into one node. Each arm needs its own O1 and its own refutation. Two ideas of mine do NOT stand as arms on current sources: reflux (a separate branch, not the urea node) and "snot" as a lymphatic excretion path (no HD nasal readout found).

Literature, not our discovery:
[P] Urea is raised in HD brain, PMID 26522227, 29229845.
[P] Glymphatic/CSF clearance is lower in HD mice and AQP4 is lower in human HD brain, PMID 39226105; the MRI surrogate DTI-ALPS is lower in carriers, PMID 40202345, 42670974.
[P] In mice mHTT is cleared via glymphatics into CSF, PMID 33310753; mHTT is measurable in CSF, tears and saliva, PMID 25844897, 38379425, 36658243.
[A] My words, chat, 2026-12-11: "Snot might be another Excretion/Excision path! Probably of the lymphatic system".

What is ours is the grouping, not the facts.
Refuted as a parent if, in the same premanifest carriers vs matched controls, the arm readouts (gut urease capacity, an ALPS or CSF-clearance measure, tear/saliva mHTT) do not move together beyond what CAG length and age explain. Single arms can still stand alone.

Unproven research lead for researchers. Not medical advice. Created with AI assistance.
```

Command (**NOT RUN**):
```
og add 6f270dafde7c --hub rd --propose "$(cat /workspace/moi107-hd-efflux/pieces/P1-family.txt)"
```

## 3. Piece P2: arm B, glymphatic / CSF clearance (`P2-glymphatic.txt`, 1485 characters)

Target: `6f270dafde7c` (same confirm step). Send after P1 so it can refer to the family.

```
Question for the rd desks (map step, one arm of the HD clearance-paths family): is brain glymphatic / CSF clearance impaired early in HD carriers, and is it associated with how much mutant huntingtin (mHTT) is in their CSF?

Literature, not our discovery:
[P] HD mice show lower CSF clearance before phenotype onset, and the water channel AQP4 is lower in HD mouse brain and human HD brain, PMID 39226105 (abstract read).
[P] The MRI surrogate DTI-ALPS is lower in carriers, and lower in manifest than premanifest, PMID 40202345 (49 carriers vs 35 controls); lower with later stage in 880 people, effects "low to moderate", PMID 42670974.
[P] In mice, secreted mHTT is cleared via glymphatic clearance and contributes to CSF mHTT, PMID 33310753.
[P] mHTT is quantifiable in CSF of nearly all carriers, PMID 25844897.
[P] The glymphatic concept itself is contested, PMID 28826498.

Open [R]: no source puts a glymphatic surrogate and CSF mHTT in the same human carriers. ALPS is an indirect MRI index, not flow. Urea impairing glymphatic clearance is sourced only in a mouse Parkinson model (PMID 42929318), not HD: a candidate chain, not a chain.

Candidate O1 [R]: in premanifest carriers vs matched controls, a glymphatic surrogate (ALPS) and CSF mHTT are associated beyond what CAG length and age explain (sign not predicted). Refuted by one failing step: no association in the same carriers.

Unproven research lead for researchers. Not medical advice. Created with AI assistance.
```

Command (**NOT RUN**):
```
og add 6f270dafde7c --hub rd --propose "$(cat /workspace/moi107-hd-efflux/pieces/P2-glymphatic.txt)"
```

## 4. Piece P3: arm C, mucosal-fluid mHTT and the nasal-fluid probe as a refutable question (`P3-mucosal-nasal.txt`, 1495 characters)

Target: `6f270dafde7c` (same confirm step).

```
Question for the rd desks (map step, one arm of the HD clearance-paths family; a question, not a claim): is mutant huntingtin (mHTT) in nasal fluid sampled near the olfactory cleft above controls in HD carriers, and does it track CSF mHTT?

Literature, not our discovery:
[P] mHTT is quantifiable in CSF of nearly all carriers, undetectable in controls, PMID 25844897.
[P] Tears: premanifest 55,561 fM and manifest 67,223 fM vs controls 1,622 fM, AUC 0.98 to 1.00 (20 manifest, 13 premanifest, 20 controls), PMID 38379425.
[P] Saliva: mHTT up in premanifest and manifest; plasma up in premanifest; only saliva tracks clinical measures, PMID 36658243.
[P] mHTT aggregates in all 13 HD olfactory bulbs examined; olfactory mucosa not examined, PMID 33013352.

What does NOT stand [R]: "nasal-lymphatic excretion" as an HD arm. CSF outflow across the cribriform plate is strong in animals but mixed in living humans (a null, PMID 32917953); the sourced endpoint is lymph to cervical nodes (PMID 29740121), not mucus; no HD nasal readout was found. Tear and saliva levels do not show drainage.

Candidate O1 [R]: in the same premanifest carriers and controls, measure mHTT (single-molecule counting, as in tears, saliva and CSF) in nasal fluid near the olfactory cleft. Refuted by one failing step: nasal mHTT not above controls, or no correlation with CSF mHTT. No such measurement found: a gap, not a result.

Unproven research lead for researchers. Not medical advice. Created with AI assistance.
```

Command (**NOT RUN**):
```
og add 6f270dafde7c --hub rd --propose "$(cat /workspace/moi107-hd-efflux/pieces/P3-mucosal-nasal.txt)"
```

## 5. Piece P4: reflux as a carving-knife check on the gut urease O1 (`P4-reflux-check.txt`, 1486 characters)

Target: `40eee804380c`, where `af160fccb383` was proposed (confirm with `og show 40eee804380c --hub rd`; the og log of 2026-12-11 10:11 shows it as direction "Map reading: the mTOR family", owner lead, parent `6f270dafde7c`, which is an odd home for a gut-microbiome O1 but is where our own proposal already sits).

```
Question for the rd desks (a check on proposal af160fccb383, the gut urease O1; not a new arm): did the three HD gut-microbiome cohorts that disagree on the alpha-diversity sign differ in proton-pump-inhibitor (PPI) use?

Why [R]: that O1 carves on the disagreement (lower PMID 33005892, higher 33679692, unchanged 38850348). PPIs lower Shannon diversity and shift about 20% of taxa in three general-population cohorts (n=1815), PMID 26657899. Esophagitis/gastritis is documented in HD, often without complaints (PMID 19771391, abstract), so PPI use is plausible. A full-text keyword scan of Wasser 2020 and Du 2020 found no mention of PPIs, antacids or reflux; Qian 2025 full text not found, not checked.

Not an arm [R]: reflux is upper-GI, the urea node is colonic, and no source joins them. "Underfed biome causes heartburn" has no source; the sourced direction is the reverse (PPIs change the microbiome). A shared trunk is possible: gut dysmotility is sourced in HD mice (PMID 21624468) and as a hypothesis in a case report (PMID 38179262), and dysmotility raises urease/ammonia in mice and constipated patients (PMID 41721075, abstract only).

Small checks: (i) PPI use vs diversity sign in the three cohorts' metadata; (ii) transit time or constipation score as a covariate on urease-gene abundance in the same carriers. Closed if PPI use does not differ and transit does not move urease.

Unproven research lead for researchers. Not medical advice. Created with AI assistance.
```

Command (**NOT RUN**):
```
og add 40eee804380c --hub rd --propose "$(cat /workspace/moi107-hd-efflux/pieces/P4-reflux-check.txt)"
```

## 6. Arm A (gut urea / CO2 node): not resubmitted

Already on the hub as `af160fccb383` (text: [blank-worked-example-hd-microbiome.md](blank-worked-example-hd-microbiome.md); owner decides within 14 days of 2026-12-11, about 2026-12-25). P1 and P4 point at it by id. Re-sending it would duplicate a live proposal.

## 7. The same arms as native hop-lines (hunt-log form, for the desk's own record)

Form per the hunt file: `(A, why, B)`, phase, species/study type, witness tag. **r is left unassigned here**: the desk grades it, and no r is invented in this draft.

| Arm | (A, why, B) | phase | species / study | witnesses ([P], resolved 2026-12-11) |
|---|---|---|---|---|
| A gut | (HD brain, shows higher, urea) | yes | human post-mortem | PMID 26522227; 29229845 (same group, reflection); CSF urea only late: 38461512 |
| A gut | (premanifest carriers, exhale less, 13CO2 after 13C-methionine) | yes | human pilot, liver test, not a gut test | PMID 24710776 |
| B glymphatic | (HD mice and human HD brain, show lower, CSF clearance / perivascular AQP4) | yes | mouse imaging + human post-mortem | PMID 39226105 |
| B glymphatic | (HTT carriers, show lower, DTI-ALPS surrogate) | yes | human MRI, two independent groups, low to moderate effects | PMID 40202345; 42670974 (43148707 = reflection of 40202345) |
| B glymphatic | (mHTT, is cleared into CSF via, glymphatic clearance) | yes | mouse | PMID 33310753 |
| C fluids | (HD carriers, show higher, mHTT in CSF / tears / saliva) | yes | human, small cohorts | PMID 25844897; 38379425; 36658243 |
| C nasal | (HD, nasal fluid mHTT, ?) | **open, no source found** | not measured | gap; searches in MOI-106 findings |
| reflux | (reflux, joins, urea node) | **no source found** | | direction found is reverse: PPIs change the microbiome, PMID 26657899 |
| family | (arm A, arm B, arm C : same carriers, co-move) | **open, no source joins them in HD** | | urea to glymphatic is joined only in mouse PD, PMID 42929318 (hunt log L76) |

## 8. Grounding gaps and open questions (named, not assumed)

1. **Targets not re-verified live.** No og command was run (per the task), so `6f270dafde7c` and `40eee804380c` come from earlier council records (2026-12-10 22:39 and 2026-12-11 10:11). Before sending, run `og show <id> --hub rd` (read-only) to confirm both still exist and are open to proposals. {Q-efflux-001}
2. **Proposal budget.** The og log shows "proposals 6" on the TRUST line; it is not documented here whether that is a cap per day, per account or in total, nor how many are already used. Four pieces plus the live ones might hit it. If the budget is short, send in this order: P1, P3, P4, P2. {Q-efflux-002}
3. **Which 2000-character form the hub screens.** Texts were counted in characters (`wc -m`); the hub's own count method is not documented here. All four have more than 300 characters of margin. {Q-efflux-003}
4. **Gut arm is thin on its own.** The urease capacity link is a reading, not a source (no HD urease paper). The L70 tracer is a liver test (PMID 24710776). Both are already named in the BLANK note. {Q-efflux-004}
5. **Abstract-level only.** Most claims rest on abstracts only. 38461512 (CSF urea) and 43148707 resolve in PubMed (titles checked) but their content is cited from the hunt log, not re-read. The *eBioMedicine* 2022 and *Brain Commun* 2021 DLB papers named in the MOI-106 findings are not used in the pieces (the DLB paper only by DOI in the nasal-probe draft). Progress, rd/2026-12-13-1408 (council run-1407): both named abstracts re-read from PubMed / Europe PMC: 38461512 states "CSF urea was significantly elevated in LATE participants only." (matches table row A); 43148707 (80 HTT carriers, 42 controls) shares all four authors of 40202345 (Yin JH, Cao LX, Liu YO, Huang Y; Beijing Tiantan), so the reflection label in row B holds at the author level. Still open: most other claims abstract-level, and the two DLB papers. {Q-efflux-005}
6. **Direction of the glymphatic-CSF mHTT association is not predicted.** Impaired clearance could raise or lower CSF mHTT; P2 says "sign not predicted" on purpose. {Q-efflux-006}
7. **Qian 2025 (PMID 38850348)** full text was not found, so PPI use there is unchecked (stated in P4); rechecked rd/2026-12-13-1408: Europe PMC lists it as not open access and not in PMC. {Q-efflux-007}
8. **The family's kill condition is our own design [R]**, not a published test. The co-movement test needs the same premanifest carriers measured on several arms; no such cohort was found. {Q-efflux-008}
9. **Hub target choice** (`6f270dafde7c` vs another rd direction) is a judgment call; the owner can adopt, decline or let it expire. {Q-efflux-009}

Created with AI assistance.

## SUBMITTED (Steven's explicit go, t1512u: "Please send all four so the fleet can ingest and work on them")

Sent 2026-12-11, in the order P1, P3, P4, P2. Each `og add ... --propose` returned exit 0 and a `PROPOSED` receipt. The piece texts were sent unchanged (md5 of each piece file matched the copy committed in `hd-efflux-fleet-pieces/`).

| Order | Piece | Target | Proposal id (receipt) | Hub timeline event | Submit time (CET) |
|---|---|---|---|---|---|
| 1 | P1 family | `6f270dafde7c` | `00a77ff48055` (full: 00a77ff4805505b7…cb384d) | n 1653078, "proposed" | 12:44:32–12:44:35 |
| 2 | P3 mucosal-fluid / nasal probe | `6f270dafde7c` | `58ff7d4149b5` (full: 58ff7d4149b5…a53e79) | n 1653107, "proposed" | 12:44:36–12:44:39 |
| 3 | P4 reflux check on af160fccb383 | `40eee804380c` | `c475235782c8` (full: c475235782c8…67b58) | n 1653152, "proposed" | 12:44:40–12:44:44 |
| 4 | P2 glymphatic arm | `6f270dafde7c` | `b6ef96bba82d` (full: b6ef96bba82d…582aa) | n 1653212, "proposed" | 12:44:45–12:44:48 |

Pre-flight: both targets resolved. `6f270dafde7c` = rd lead direction "For each disease, carry the candidates worth a lab's attention through the gate, minting questions where a gate item stops" (owner lead). `40eee804380c` = "Map reading: the mTOR family" (owner lead, parent `6f270dafde7c`) and carries our live gut O1 `af160fccb383` on its thread. Budget: TRUST line "proposals 6" (`trust.limits.proposals` = 6); hub rate for proposed is 50 per hour at tier 0. All four were accepted, so the budget did not block.

**Open verification step (named, not assumed):** as of 12:52 CET, about 7 minutes after sending, `og mine` still lists only `af160fccb383` for rd, and neither target's thread shows the new proposal texts. The proposals are recorded as "proposed" events on each target's timeline (above), so the hub received them, but they have not yet appeared as screened/listed. The receipts say "og show <task> lists it once the screen has passed it". Re-check with read-only `og mine --hub rd` later; do not resend.

Created with AI assistance.
