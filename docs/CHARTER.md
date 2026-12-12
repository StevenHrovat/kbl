# KBL charter (draft v0, 2026-12-10)

Tags: **[S]** Steven's words, verbatim, with source. **[I]** the group's reading, not yet confirmed by Steven. **[R]** a result with its commit/file. **[T]** the task as given.

## 1. Goal
**[S]** (Steven, 2026-12-10, in chat): "let's stand up a new KBL repo ('Knowledge Beyond LIMIT'), where we try to bring a new knowledge retrieval MCP/vAPI approach to live! It could be what we build as a product of the council and our previous work."

So the goal is a retrieval service for a knowledge base that other agents can call through MCP, built from the DMP primitives of section 3, and judged by pre-registered tests. "Beyond LIMIT" means: the failures that the LIMIT benchmark exposes in embedding retrieval (negation, "A but not B", renamed or aliased labels) should be handled by the method's structure, and measured on a real knowledge base and not only on the benchmark. **[I]** The reading of "Beyond LIMIT" is the group's.

## 2. Lineage (exact commits)
| What | Where | Commit / PR |
|---|---|---|
| Adhara, knowledge store, scrubbed | StevenHrovat/adhara | `bfb11a2` |
| Negation as a search signal, loud eval | adhara PR #1 | `bf6a40f` |
| limit-v0: frozen eval set (40 queries) and pre-registration, before scoring | adhara PR #2 | `ba3a40b` |
| limit-v0 amendment 1: why-link arms A6 to A8, frozen before scoring | adhara PR #3 | `7d41994` |
| Read-only MCP server `src/Adhara.Mcp` (C# SDK 2.4.1, stdio), why-link probe, frozen eval results, smoke transcripts (decision D-A036) | adhara PR #4 | `723ff60` |
| LIMIT run 9: LIMIT-small-synonyms, E0 + resolver, pre-registered | StevenHrovat/limit PR #1 | `8050535` |
| Run 10: OEWN leakage measure, fresh set, pre-registration before scoring | limit PR #2 | `c05234a` |
| Run 10: arm runner; judge self-check fails (Z1); stopped, nothing scored | limit PR #3 | `51ca152` |
| vII definition v1 (Steven, 2026-12-10) | limit PR #4 | `a5ae591` |
| Run 10: judge-free arms | limit PR #5 | `aad6b2a` |
| Run 11 pre-registration v3 (why-links; frozen at merge), vII v1.1/v1.2 | limit PR #6 | `cf5be78` |
| DMP-native rethink (council round 10) | limit PR #7 | `60e8567` |
| Run 11 results: why-link routes (DMP_REPORT section 17) | limit PR #8 | `57321ca` |
| Council (private repo StevenHrovat/council): LESSONS.md teaching preamble and round 10 rethink | council | `0310e95` |
| Council round 11, Adhara deep read (8 readers) | council | `5ff6a17` |
| Council round 12, run 11 phase check | council | `4d1f034` |

The council repository is private; it is cited by commit only. Its design-round replies for KBL are summarised in [DESIGN-v0.md](DESIGN-v0.md).

### What the lineage measured **[R]**
* Adhara eval, n = 40, frozen before scoring (adhara `eval/limit-v0/`, `results-table.md`, `723ff60`): probe with why-links (A6) MRR@10 0.813 vs BM25 with negation kept (A2) 0.814, level; hit@3 differences vs BM25 not significant (paired sign tests, p >= 0.375). Excluded article in the top 3: 0 of 6 (A6) vs 6 of 6 (A2). Alias/hierarchy hit@1: 14 of 14 vs 12 of 14. Phase off (A7): exclusion violations 4 of 6, MRR 0.771. Phase scrambled (A8): MRR 0.474. Labels shuffled (A5): MRR 0.024.
* Adhara's own limits: the corpus has no explicit "no" relations (every "not" comes from the query); the probe sees label names, not body text, so a negation inside content ("what is not trusted") is invisible to it; E0 v0 is a default registry, untuned and not Steven's design.
* LIMIT run 11 (limit `57321ca`, `DMP_REPORT.md` section 17, one synonym corpus, 1,000 queries): R@1 0.330 for the why-link route arm RV vs 0.262 for the run-10 core-hit arm N0 (paired difference +0.068, 95% [+0.050, +0.087]). The gain is on queries whose renamings WordNet links (0.401 vs 0.307); where it is blind it equals the baseline (0.145). The phase worked only as a sign (removing the no-link: -0.020; answering it yes: -0.106). Commitment ticks did nothing (2 rank-1 changes). No paper claim.
* Run 10 finding, restated in `docs/dmp-rethink-2026-12-10.md` (limit `60e8567`): on LIMIT-S only decoding against E0 can help; what crosses a renaming is the count.

## 3. The DMP primitives (verbatim)
1. **[S]** "That rotation is also the core of the vIIs for limit!" (Steven, 2026-12-10; limit `docs/vII-definition-v1.md` section 1). Rotation = complex multiplication by r*e^{i*phi}. **[I]** The phase carries without loss (transport), the modulus r shrinks (decay), both at every step (gravity `docs/guid-v9/drafts/d6-claim09/ROTATION.md`).
2. **[S]** vII: "The phase is ultimately linked to one Label, which may be filled with anything a vBox can be. The meaning step is the hierarchical order, related to the meaning-net of the query, by which the chain/route from input form to output meaning+identity can be constructed." (limit `docs/vII-definition-v1.md`, line 17.)
3. **[S]** "What is transported by GRH is the dimensionless integer content. As in any DMP system, nothing about the content can be said other than it's Existence/Count. This is why the en/decode needs to have a base E0 meaning embedding to map to." (gravity `ROTATION.md`, line 46.)
4. **[S]** "Decay is equal to a step forward in causality, so the uncertainty of this moment decays into certainty and thus a tick happens." (same file, line 49). **[I]** Moin's reading, confirmed by Steven with "Sounds right": r stands in for the remaining uncertainty and each tick adds one to the count.
5. **[S]** "Yes! We try to map every meaning, not is an important part of that." (limit `docs/vII-definition-v1.md` section 8, P6.) **[I]** "not" is a direct link to the label it excludes.
6. **[S]** "Two parts should always be linked through a why, so the count has meaning so sky and blue through i.e. color" and "The phase should be yes/no to a relational why imo" (Steven, 2026-12-10, 16:04). **[S, confirmed 2026-12-10, relayed by Moin]** Steven confirmed the reading that each link is a triple (A, why, B) with phase 0 = yes and pi = no. **[I]** That "not" is a why-link answered no, and that the phase does not depend on the step type, remain Moin's reading.
7. **[S]** The weight (Steven, 2026-12-10, 16:32): "The assembly of the arms and the phase seems correct, but the kinks themselves also need a "weight" that can pull in surrounding meaning to shape an answer that is more then the sum of it's question parts." *Note: "kinks" is autocorrect for "links".*

8. **[S]** The sector map (Steven, 2026-12-10, 16:33): "Kinks as links is correct, but kinks actually does make some sense as well. The underlying 1D/2D construction would be a Truth/meaning sector map 🤔"
   Grounding in Steven's D6 sources (quoted, not extended): gravity `docs/paper/D6/CLAIMS.md` (checkout d0593d0), **R.11a** (kind: Lean): "the right angle r, multiplication by i on integer points (a right angle of the same length, twice the flip, four times nothing, commuting with scaling); ... the sector map ., r, ., ? with r stepping quadrant to quadrant and the corner of the path 1, 2, 3 a right angle at the r cell; a number equal to its square is 0 or 1, a projector answering 1 on its line and 0 across it; every question has an answer (`Classical.em`) ...". Lean, StevenHrovat/im `arsenal/core/ArsenalCore/Possibility.lean`: `r_r`, `r_four`, `dot_r`, `norm_r`, `r_smul`, `right_angle_exists`, `r_quadrants`, `q3_is_q1_flipped`, `corner_at_r`, `answers_of_idem`, `proj_answers`, `every_question_has_an_answer`, `assignment_does_not_decide`. The file's docstring: "The sector map (`center`, `sector`): the centres of the four quadrants of the square of width `+-`, read 1 to 4 as `.`, `r`, `.`, `?`. One `r` goes from quadrant 1 to quadrant 2, a second one to quadrant 3 (`r_quadrants`); the path from 1 through 2 to 3 has its one corner at quadrant 2, the `r` cell, and the corner is a right angle (`corner_at_r`); quadrant 3 is quadrant 1 flipped (`q3_is_q1_flipped`)." and "`?` is not `!`: every question has an answer, `+` or `-`, but this holds for a question whose answer is `-` as much as for one whose answer is `+`, so assigning `+` and `-` settles nothing."
   **R.11b** (the first author's reading plus classical parts): "a question is a point by its definiteness, its answer a line through it that gives it only +, never a vector; ... the sector map ., r, ., ? and "Is there a right angle?" as the universally answerable question ... Care: the question is the projector, its eigenvalues the answers; "only the + side carries meaning" is a reading (R.9a), since the answer-0 side holds states too; quadrant 3 is two r from quadrant 1, the right angle the corner at quadrant 2".
   **Nothing in these rows says "yes", "no", "link", "phase" or "retrieval".**
9. **[S]** (Steven, 2026-12-10, 16:39, replying to Moin's four-sector reading "the phase isn't just yes (0) or no (π)... any of the four sectors, yes and no opposite, the turn at r, and an open ?"): "Correct, it's often not 100% fully related like 1+1=2, more like "glass is +0.9 entangled with brittle", so how related two or more concepts are!"
10. **[S]** (Steven, 2026-12-10, 16:40, answering O15): "+0.9 is the yes state of the 0...1 relatedness superposition."
11. **[S]** (Steven, 2026-12-10, 16:41, answering O16): "As undecided, as well as a measure of how much something can relate. So 0.9 would mean that glass is very brittle, but there is still stuff that is more brittle, just not much."

## 3a. Design core of KBL
**[I]** (the group's reading of primitives 1, 6 and 7; **not yet confirmed by Steven**): every link is (A, why, B) and carries one complex factor r*e^{i*phi}.
* phi = the **answer to the relational why**: 0 = yes, pi = no.
* r = a **weight** with which the link pulls the surrounding meaning (neighbouring labels) into the answer, so that the answer can be **more than the sum of the query's own parts**. Until now (Adhara, run 11) r was only a per-hop decay constant fixed by link type, and the answer was assembled from the labels the query names. That is the gap this reading names.
* Transport and decay still hold together at every step: the phase is carried without loss, the modulus shrinks as the pull spreads.
**[S, CONFIRMED by Steven, 2026-12-10 16:39 ("Correct"): the four-sector phase.]** The sector-map reading (Moin's): a link is a kink, a quarter-turn r = i of the meaning path. The four sectors give the phase: quadrant 1 = yes (phase 0); quadrant 2 = the corner where the path turns (the r cell, phase pi/2); quadrant 3 = no (phase pi, quadrant 1 flipped, two r away); quadrant 4 = `?`, open/unknown (phase 3pi/2). A 1D chain of links would be the path, and the 2D construction the plane in which it turns at the kinks. Whether this beats the binary phase, and what Steven's graded value (+0.9) stands for (O15), are open steps O14/O15; the council's view is in DESIGN-v0.md.

Questions this opens (open steps O11 to O13): how r is set or learned; how the pull propagates and decays; how flooding is prevented; and a falsifiable first eval showing that the weighted pull adds something beyond the query labels, with controls (r flat, r shuffled, pull off). LIMIT run 11 is the baseline to keep in mind **[R]**: the why-route arm gained +0.068 R@1 over the core-hit arm N0 (95% [+0.050, +0.087]); the no-link as a sign +0.020; decay +0.031; ticks inert; the gain only where WordNet links the renaming, a tie where it does not.

## 4. What "vAPI" means in Steven's sources
Searched: StevenHrovat/dmp (discussion #26), StevenHrovat/gravity (D6 paper, CLAIMS.md, READINGS.md), the LIMIT work, adhara docs. The word **does not appear in adhara**. Where it appears:
* **[S]** gravity `docs/paper/D6/CLAIMS.md`, claim R.12p (Steven's reading of the symbol c): "the assertion of c read as vibe APIs (vAPIs), claiming that the closure of the circle is the next thing to happen, the refutation defined by its negative". Same file, care list in `READINGS.md`: "vAPI names a card; asserting closure is assuming it until a box checks it (R.12f)."
* **[S]** gravity D6 glossary (`docs/paper/D6/draft/01-part-I-dmp.md`, line 37): "vAPI: a vibe API: a card asserting its circle's closure as the next step"; "a card with one open slot, `R136a1`; refuted by one failing step". `READINGS.md`: "A card states one claim with one open slot (II.5), the slot a named hypothesis `R136a1`, never an axiom (II.6.2), and one failing step refutes a claim stated for every step."
* **[S]** StevenHrovat/dmp discussion #26, comment 49, 2026-11-28T14:39:54Z (UTC): "This Type native vAPI approach IS the BLANK Approach! It should also be the default assumption, where a box-like O1 is needed!"
* **[I]** In the earlier LIMIT vETM design (limit `docs/vETM-E0-CLM-design.md`) each spoke attaches to E0 "through a vII typed vAPI" with "narrow GG channel specs"; that wording comes from Steven's chat as relayed by Moin, and the concrete format is Moin's.

**What Steven has not said:** what "MCP/vAPI" means for a retrieval service. KBL's reading (open step O1): a KBL tool is an MCP tool; some of them may additionally be a vAPI card, meaning one claim with one named open slot, refutable by one failing step, never an axiom. **[I]** until Steven confirms.

## 5. What KBL takes over from Adhara, and what it changes
Takes over (kept because they were measured to work or are cheap and honest):
* the read-only stdio MCP server shape; BM25 `search` as the permanent control arm;
* the why-link probe: triples (label, why, label) with binary phase and per-hop modulus decay, score Re Z, "no" routes subtracting;
* "probe sees counts and ids only, `read` decodes one chunk" (existence/count first, content only on decode);
* the `explain` step ledger, so every score can be checked by hand;
* frozen-before-scoring evals with shuffled, phase-off and phase-scrambled controls.

Changes (each is a proposal until DESIGN-v0 is decided):
* **Where "no" comes from.** Adhara has none in the knowledge; KBL must say where explicit exclusions are stored or extracted (open step O4).
* **Body text.** The probe sees labels only; KBL must say how content, including negation inside content, reaches the walk (O5).
* **E0.** Replace E0 v0 (default registry) by a registry with a documented construction and a version/hash (O3).
* **Ticks.** Run 11 found commitment ticks did nothing; KBL must define what a tick is in retrieval, or drop it and say so (O6).
* **vAPI.** Decide whether, and which, KBL tools are vAPI cards (O1).
* **Scope.** Adhara is a store plus tools; KBL is the retrieval approach, usable over any shelf (O7).

## 6. Evaluation discipline
1. **Pre-register** data, arms, metric, tests and the result that would falsify the approach, in a commit that precedes any scoring. Amendments are new commits, also before scoring.
2. **Controls in every eval:** a plain baseline (BM25), labels shuffled, phase off (wiring check), phase scrambled, and any component ablated one at a time.
3. **Tune only on a separate tuning split;** freeze parameters in a commit before the evaluation split is read.
4. **Sanity bars first** (oracle, shuffle, reproduction of earlier numbers); if one fails, stop and report; nothing is scored.
5. **Report negatives and ties** with intervals (paired bootstrap), with the sample size stated next to every claim. n = 40 cannot show a difference; say so.
6. **Name the construction leak** of any benchmark (how the set was built) before reading any gain from it.
7. No result is a claim about DMP; it is a result about this implementation on this data.

## 7. Open steps (named)
* **O1** What "MCP/vAPI" means for KBL (Steven). Until then: MCP tools, some possibly vAPI cards. {Q-charter-001}
* **O2** Steven's confirmation of the rest of the why-link reading: "not" as a why-link answered no, and phase independent of step type. (Triple with phase 0 = yes, pi = no: confirmed, relayed by Moin.) {Q-charter-002}
* **O3** E0 design: how labels and aliases are built, versioned and pinned. {Q-charter-003}
* **O4** Source of explicit "no" relations in the knowledge (curation, extraction from text, ...). {Q-charter-004}
* **O5** Body-text negation: how content reaches the walk without breaking "count first, decode later". {Q-charter-005}
* **O6** The role of the tick (stopping rule, count) in retrieval; run 11 found no effect for commitment ticks. {Q-charter-006}
* **O7** Scope and boundary against Adhara (shared core or separate server; language: C# like Adhara, or other). {Q-charter-007}
* **O8** First eval: choose and pre-register (candidates are in DESIGN-v0.md). {Q-charter-008}
* **O9** Licence: closed 2026-12-10, Apache 2.0 (Steven: "As with everything I put out, it will be Apache 2.0 from the start and in perpetuity!"). Contribution rules still open. {Q-charter-009}
* **O11** How the link weight r is set or learned (curated, structural, from E0 decoding, from usage), kept separate from the phase. {Q-charter-010}
* **O12** How the pull propagates and decays over neighbouring labels, and how flooding is prevented (a rule, not a wish). {Q-charter-011}
* **O13** Steven's confirmation that r should be read as the pull weight (section 3a). {Q-charter-012}
* **O14** The four-sector phase is CONFIRMED (Steven 16:39). Still open: whether it beats binary 0/pi in retrieval, and how a 1D chain of links maps to the sector map. {Q-charter-013}
* **O15 (closed, answered by Steven 16:40, primitive 10).** **[I] Moin's reading, not Steven's words:** a link is a superposition on a 0..1 relatedness scale between not-related (0) and related (1); the graded value (+0.9) is its yes-state weight, closest to option (c), the yes-projection Re(r*e^{i*phi}). This connects to the confirmed tick reading (decay = uncertainty decaying into certainty, count +1) as the moment a check settles a link. {Q-charter-014}
* **O16 (closed, answered by Steven 16:41, primitive 11).** The remainder is **undecided** (not "no"), and also, in Moin's word **[I]**, **headroom**: "a measure of how much something can relate" [S]. **[I] Moin's reading, not Steven's words:** the yes-state value is relative to the strongest holder of that relation (glass 0.9 brittle because a few things are more brittle), so it is graded against the other holders of the same (why, B), which also orders them. {Q-charter-015}
* **O10** Whether Adhara's frozen 40-query set can be reused or only as a regression set (n = 40 is too small to decide anything). {Q-charter-016}

## 8. Process
The council (Moin, Claude Opus 5.5, Gemini 4 Neon) advises; Steven decides. Each design round starts from the council's lessons file (private repo). Decisions get an id and a dated entry in `docs/DECISIONS.md` (to be created with the first decision).
