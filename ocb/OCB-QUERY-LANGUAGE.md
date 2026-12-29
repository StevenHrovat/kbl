# OCB Query Language (OCB-QL): SQL over the bibliography

**Status: DRAFT revision 4, in the kbl repository (`ocb/`), 2026-12-29.** Revision 4 records the OCB intake graduated into kbl on Steven's word (t2697u [A]: "your recommendations are solid and can be commited :)") and applies his decisions of t2696u and t2697u, recorded in [D-014](../docs/DECISIONS.md): the strict gate `6*agree > 5*total`, the investigate tier scoped holistically by the in-house agents into new PIQs, the PIQ close rule, fresh readers, ranking by `current_agreement`, one final verdict per distinct reader, relation-word querying, the path rules, and the idempotent upsert. Revisions 1 to 3 were drafts outside this repository. Tags: **[A]** Steven's words; **[P]** checked against a file named here; **[R]** a reading or proposal; **[open]** left open.

Created with AI assistance.

---

## 0. Where OCB-QL sits

* **KBL** (Knowledge Beyond LIMIT): the umbrella. Steven, t2691u [A]: "OCB is the "knowing" layer and PDL the "asking/doing" layer, all organized under the KBL umbrella."
* **OCB** (Ordinality Corrected Bibliography): the knowing layer, the ordinality-ranked warehouse of what is known (Steven, t2503u, council STATE.md).
* **PDL** (Problem Definition Language): the asking/doing layer, with its six actions . , ; : ! ? and the CHECK mark ?: (six-action definitions in `pdl/DEFINITIONS.md`). For correlation queries, the agreed path rule is directional from the verb by default, with the symmetric reading as a view (t2696u, section 4).
* **IM / GG**: the inner truth ring, which stays inside the trusted system and may cite system elements directly, and the outer ring, which can leave it and must carry a self-contained proof (Steven, t2688u).
* **E0 / Ek / G0**: E0 is the pinned Open English WordNet 2025 (SHA-256 9ca6d1dcb75f822fdd66617f7d9da48142ace38dd544d6ad5e2feca1674ad3fe). Ek Hyper-Layers are optional domain vocabularies stacked on E0. G0 is the trust root. There is no Gk (Steven, t2692u).
* **LINK**: (A, verb, B) with a signed phase (+, −, ?) and a magnitude in [0, 1]. **PIQ**: an open question held at ?. **CHECK**: the quarter-turn, written ?:. **OCB-QL**: how the knowing layer is asked back; it searches the links OCB holds (Steven, t2692u).

**The design [A/R].** OCB-QL is SQL over an OCB table. Retrieval is `SELECT ... FROM ocb WHERE ...`; correlation is a `JOIN`, and a chain through a shared middle term is a self-JOIN. SQL is well established for both, so no new query syntax is introduced. The earlier PDL-style surface is dropped as the query syntax; PDL stays the asking/doing language whose results land in OCB.

Steven, t2692u [A]: "The defined ordinals for OCB will probably become apparent once we try to actually use the query language." Steven then proposed storing ordinals per Ek, so that ranking is refined along the way (t2694u). See section 6.

---

## 1. The OCB store

Module: `ocb/` in this repository. The saved dumps and the generated `ocb.db` stay outside the repository (the repository is public); see [README.md](README.md).

| File | What it is |
|---|---|
| `seed.py` | Seeds `ocb.db` from the saved dumps `rd-synthesis/work/live/passed-claims.json` (274 passed rd hand-ins), `live/mine-all.txt` (hub verdicts, hand-in ids) and the saved task timelines (reader counts), using `pdl.bridge`'s parsers and ask-label reader read-only. |
| `ocb.db` | SQLite store: table `ocb`, `ek_ordinals` (ranking ordinals per Ek), and `ocb_meta` (sources, derived-column note). |
| `queries.sql` | The example queries as SQL. |
| `run_queries.py` | Runs `queries.sql` read-only and prints every result. |
| `README.md` | How to run, schema, rules, counts. |

Run from the repository root: `python3 -m ocb seed && python3 -m ocb queries`. `seed` upserts; it does not rebuild the store.

**Seeded [P].** 274 hand-ins read, **274 rows** seeded, one per passed hand-in (claim 226, recheck 45, counter 2, paper 1). The whole-paper read contributes its single stated pair as its row. The 2 counter rows have no A or B. All 274 join to verdict passed.

### 1.1 Schema: table `ocb`

| Column | Source in the data | Notes |
|---|---|---|
| `id` | task id | `rd-<task>`; `rd-<task>-p1` for the paper pair |
| `a_id`, `b_id` | subject, object | ontology ids (HGNC, RXCUI, ORPHA, HP); NULL on the 2 counters |
| `a_label`, `b_label` | ask text, via the bridge | NULL on 3 rows whose ask has no "state that A ... B?" form |
| `relation` | answer.relation | raw relation word the paper states: associated_with 57, causes 15, inhibits 13, treats 12, modulates 8, binds 4, activates 3 (112 rows: the 111 stated rows plus the paper pair, whose relation is associated_with) |
| `ask_relation` | top-level relation | relation word of the ask: acts on 41, is linked to 6, causes 1 |
| `stated` | answer.stated | stated 111, not_stated 146, stated_differently 11, NULL 6 |
| `verdict` | mine-all | passed 274 |
| `paper_id` | ids[0] | NULL on 28 |
| `task_id`, `handin_id` | record, mine-all | IM references |
| `quote` | answer.spans | quotes joined by ` \| `; NULL if none |
| `kind` | record | claim, recheck, counter, paper |
| `organism`, `study`, `effect` | answer | context, when given |
| `sign` | **derived** | stated → `+`, not_stated → `−` (scoped to the paper), stated_differently → `?`; no stated value → `?` |
| `ek` | constant | Hyper-Layer: `rd` on all 274 |
| `magnitude` | **derived** | first-round RAW reader agreement, `readers_agree / readers_total`; kept as history after a reset; NULL on 271 rows without counts |
| `readers_agree`, `readers_total` | **derived** from saved task timelines | distinct readers whose final verdict is `passed`, and distinct readers with a final verdict; NULL without counts |
| `reader_unit`, `reader_flag` | **derived** | `distinct-reader`, or `unseparated` with the reason when readers cannot be separated |
| `no_stated_value` | **derived** | 1 when `stated` is NULL (6 rows): kept, counted in coverage, left out of sign math |
| `relation_class`, `ask_relation_class` | **derived** | `verb` for a paper relation word; `ask` for an ask word (its own class, not a verb) |
| `clears_barrier` | **derived** | 1 if `6*readers_agree > 5*readers_total`, 0 if not, NULL if unknown |
| `magnitude_source`, `magnitude_note` | **derived** | saved timeline and counting note, or why the magnitude is NULL |
| `status` | **derived** | two-tier gate: `settled`, `investigate`, or `unknown` (unknown — needs data); separate from the hub `verdict` |
| `current_agreement` | **derived** | agreement of the current round: the magnitude if settled; reset to NULL if investigate, for fresh readers to refill; NULL if unknown |
| `proof_type` | **derived** | `gg` if a quote is present, else `im-only` |
| `verb_synset` | none | NULL on all 274: the six first-pass verb senses are not signed off (open) |
| `derived_note` | constant | marks sign, magnitude and proof_type as derived from the adopted rules, not read from the dumps |

**Derived, not read [P].** The passed-claims dump carries no sign and no magnitude. The derived columns apply Steven's adopted rules (sign t2688u; magnitude as reader agreement t2694u; strict gate `6*agree > 5*total` t2697u (0.8334 display floor only); two-tier gate t2695u; provenance in both IM and GG t2688u, with IM-only signing allowed for simple extraction t2690u). Seed result: sign **+ 111, − 146, ? 17**; magnitude known on 3 rows, NULL on 271; status **settled 1, investigate 2, unknown 271**; proof_type gg 129, im-only 145.

### 1.2 Magnitude and the two-tier gate

**Magnitude [A].** magnitude = **RAW** reader agreement = agree / readers. Here agree is the number of distinct readers whose final verdict is `passed`, and readers is the number of distinct readers with a final verdict on the task [P] (see "Reader unit" below). Agreement is counted per task.

**Reader unit [A].** One final verdict per DISTINCT reader, not every verdict event; rows whose data cannot separate readers are flagged (Steven agreed, t2696u/t2697u). A verdict event is written by the hub judge; it is matched to the submission it judges by the shared timestamp `at`, whose author account names the reader. In the three saved timelines every verdict matches exactly one submission and all readers are distinct, so the counts stay 4/4, 9/11 and 4/6 [P].

**First hurdle [A].** Strictly above 5/6, tested as the integers `6*agree > 5*total`. Steven, t2697u [A]: "My intent was >5/6 to pass, since otherwise -1/3 as error can land exactly on 0.5". At exactly 5/6 a maximal reader error of −1/3 lands exactly on the 0.5 axis (5/6 − 2/6 = 1/2), which is ambiguous; strict > 5/6 keeps that worst case above the axis. 0.8334, the earlier decimal for "at least 5/6" (t2690u, t2694u), is kept only as a human-readable display floor, never as the gate.

Steven, t2695u [A]: "I feel like we should have a two tier system for that. As the first hurdle raw reader agreement percentage, if that hurdle isn't passed, the paper most likely is more involved then a simple statement of facts. That paper would, imo, then better fit into an "investigate" phase, where the agreement is reset and new readers try to get to the bottom of the unclear agreement, potentially finding new links, or maybe an incomplete chain in the paper, that was the cause for the disagreement."

| First-round raw agreement | status | What happens |
|---|---|---|
| `6*agree > 5*total` | `settled` | A settled simple statement of facts. `current_agreement` = that agreement. |
| counts known, not strictly above 5/6 | `investigate` | **Second tier.** The paper is likely more involved than a plain statement of facts. Agreement is reset, and the item is flagged for investigation. |
| NULL (no counts) | `unknown` | Unknown — needs data. The item cannot be gated until counts exist; it is not investigate. |

In the store, the first round stays in `magnitude`, `readers_agree` and `readers_total` as history. For an investigate item, `current_agreement` is reset to NULL. NULL means no current agreement; it is not a value of 0.

**Result [P]: settled 1, investigate 2, unknown 271** (query Q5c).

| Task | Link | First-round raw agreement | status | current_agreement |
|---|---|---|---|---|
| c72600884d2f | MLH1, CHEK2 (not_stated, −) | 4/4 = 1.0 | `settled` | 1.0 |
| b02a0bd764f6 | ribociclib --inhibits--> CDK6 | 9/11 ≈ 0.8182 | `investigate` | NULL (reset) |
| c0d060561377 | MCM9 --binds--> MSH2 | 4/6 ≈ 0.6667 | `investigate` | NULL (reset) |

The agreement leaves the row's sign unchanged. The one settled item, c72600884d2f, is not_stated (−): the readers agree with that reading of the paper, scoped to the paper as before.

**Investigate scoping [A].** Steven, t2696u: the question "What should the investigation target?" is for the in-house agents to decide; they then post a new investigation task for that paper or claim. Papers often contain more than one claim, so a holistic view is more native to finding out what should be investigated. Once scoping is done, new PIQ(s) are generated and handed out as new tasks. So the gate only flags; an investigate item's resolution is new PIQ task(s), not an automatic re-vote. The tables `investigations` and `investigation_piqs` record this boundary and do not prescribe the agents' method.

**Fresh readers [A].** A fresh reader is any reader not in the original round; the reset round assigns new readers, and the original round is kept as history and does not vote again (t2696u).

**PIQ close rule [A].** A new PIQ runs as a normal task through the same gate. If it resolves by finding a NEW link or fixing a broken chain, it closes with `!` (the new-PIQ-resolving connection) carrying a GG self-contained proof. If fresh readers simply converge and it clears, it closes as a settled `.`. `!` + GG is required only when a new connection is introduced, not for every resolution (t2696u).

**Tie to synthesis [R].** The correlation self-JOIN (section 4) finds two-hop chains A → B → C; fresh readers may use such candidates as starting points. c0d060561377 is the first hop of three stated chains, all MCM9 → MSH2 → Lynch syndrome; these are provisional because that link is under investigate (Q6f).

**Data availability [P].** Only **3 of 274** items have reader counts available locally. Of the other 271, 270 have no saved timeline; one (8c019f550afe) has a saved timeline with 10 submissions but no verdict events. The counts are snapshots of those saved timelines (2026-12-27 to 2026-12-28 CET) and may have changed on the hub since.

**Hub verdict vs OCB gate [P/R].** The hub marks all 274 items `passed`, yet two of the three items with local counts are not strictly above raw 5/6. The saved task settings (`task.accept.params`) carry a prior of a = 8, b = 2 and a floor of 8000 bp (0.80), which points to the hub using a weighted, Beta-prior agreement score rather than the raw share. The saved files do not record the hub's computed score itself, so its exact calculation was not verified. OCB deliberately uses **raw** agreement as its first hurdle; the hub's weighted score stays the hub's own business, and the hub `verdict` column is kept unchanged. In the two investigate items, the non-agreeing reader verdicts (2 each) are recorded by the hub with reason `outlier`; the raw count still includes them in the total.

---

## 2. OCB-QL is SQL

A query is a SQL statement over `ocb` [R]:

    SELECT <what to show> FROM ocb WHERE <filters> ORDER BY <ordinal> LIMIT <n>;

* Retrieval: `WHERE` on any column (`relation`, `b_id`, `stated`, `sign`, `magnitude`, `current_agreement`, `status`, `ek`, `proof_type`, `paper_id`, ...).
* Ranking: `ORDER BY current_agreement DESC`, or by the ordinals that the Ek declares in `ek_ordinals`. Rows with NULL `current_agreement` and status `investigate` form a pending re-read band.
* Correlation: `JOIN`, in particular the self-JOIN `h1.b_id = h2.a_id` for two-hop chains.

Nothing more is prescribed. A thin convenience wrapper is optional and not built.

---

## 3. Example queries, with verified counts

All counts below are from `python3 -m ocb queries` on the local store seeded from the saved dumps, 2026-12-29 [P].

**1. Retrieval: passed links with relation 'treats'.**

    SELECT COUNT(*) FROM ocb WHERE verdict = 'passed' AND relation = 'treats';

→ **12**. Same as the earlier prototype.

**2. Retrieval: links ending at ORPHA:399 (Huntington's disease).**

    SELECT COUNT(*) FROM ocb WHERE b_id = 'ORPHA:399';

→ **57** (stated 38, not_stated 18, stated_differently 1). Same as the prototype.

**3. Retrieval: links touching TSC2 (HGNC:12363) at either end.**

    SELECT * FROM ocb WHERE a_id = 'HGNC:12363' OR b_id = 'HGNC:12363';

→ **3**: two stated "causes" links TSC2 → tuberous sclerosis (tasks 06d75b41e158, 84720b4ff816) and one not_stated link potassium → TSC2 (task b0b96623acb5). Same as the prototype.

**4. Retrieval: not_stated links with no quote (IM-only candidates).**

    SELECT COUNT(*) FROM ocb WHERE stated = 'not_stated' AND quote IS NULL;

→ **140** (and 6 not_stated with a quote, proof_type gg). Same as the prototype.

**Signs (derived):** `SELECT sign, COUNT(*) FROM ocb GROUP BY sign;` → **+ 111, − 146, ? 17**. Same as the prototype.

**5. First-round agreement (history).**

    SELECT id, task_id, a_label, relation, b_label, sign, readers_agree, readers_total, magnitude, clears_barrier, status, current_agreement
      FROM ocb WHERE magnitude IS NOT NULL ORDER BY magnitude DESC, id;

→ **3** rows with three distinct first-round values: 1.0, ≈ 0.8182 and ≈ 0.6667. The other **271** rows are NULL [P]. Only c72600884d2f has a non-NULL current agreement (1.0).

**Earlier revision [P].** When every passed row was stored at a flat 0.8334, magnitude could not rank within "passed". With magnitude derived from reader agreement, the three known rows differ. Too few counts are available to see how far the values spread over the whole set.

**Status breakdown (Q5c, Q8).**

    SELECT status, COUNT(*) FROM ocb GROUP BY status;
    SELECT id, task_id, paper_id, a_label, relation, b_label, magnitude, current_agreement
      FROM ocb WHERE status = 'investigate' ORDER BY magnitude DESC, id;

→ **settled 1, investigate 2, unknown 271**. The two investigate rows are b02a0bd764f6 and c0d060561377; both have `current_agreement` NULL (section 1.2). Q5c in `queries.sql` lists all three statuses, including any with zero rows.

---

## 4. Correlation: the self-JOIN and the synthesis (!) candidates

A two-hop chain A → B → C is two stored links whose middle ends meet: the object of the first is the subject of the second. In SQL that is a self-JOIN.

**Whole view, both hops stated:**

    SELECT COUNT(*)
      FROM ocb AS h1 JOIN ocb AS h2 ON h1.b_id = h2.a_id
     WHERE h1.stated = 'stated' AND h2.stated = 'stated'
       AND h2.b_id <> h1.a_id AND h1.b_id <> h1.a_id AND h2.b_id <> h2.a_id;

→ **105**. Same as the prototype. (The three `<>` conditions drop chains that revisit a node, the rule the prototype used; here they remove none.)

**From MCM9 (HGNC:21484):** the same query with `AND h1.a_id = 'HGNC:21484'` → **7**. Same as the prototype. Examples: MCM9 --binds--> MSH2 --associated_with--> Lynch syndrome; MCM9 --binds--> MLH1 --causes--> Lynch syndrome.

**Synthesis candidates, narrowed [P/R].** "Implied but not stated" can exclude chains whose ends A and C are already joined by a stored stated link:

    ... AND NOT EXISTS (SELECT 1 FROM ocb AS d WHERE d.stated = 'stated'
          AND ((d.a_id = h1.a_id AND d.b_id = h2.b_id) OR (d.a_id = h2.b_id AND d.b_id = h1.a_id)));

→ **104**. The one chain removed is MSH3 --inhibits--> FAN1 --associated_with--> Huntington's disease (ORPHA:399), whose ends already have a stored stated link.

**Duplicates [P].** Repeated hand-ins on the same pair multiply chains: the 105 chains are **58** distinct endpoint triples (A, B, C) and **57** distinct end pairs (A, C). Of the **104** chains with no stored stated link between their ends, there are **57** distinct triples and **56** distinct end pairs (Q6f). Agreed (t2696u): deduplicate by triple.

**Stored order vs symmetric : [R].** The self-JOIN follows the stored subject → object order of each LINK. That order comes from the ask ("state that A ... B"), and a LINK's own verb may be directional (causes, treats). It is not a direction imposed by `:`, which is symmetric since t2693u. For comparison, counting unordered pairs of stated links that share any middle term, whichever stored end it sits at, gives **455**. Agreed (t2696u): directional from the verb by default; the symmetric reading is a view.

**Path rules agreed (t2696u) [A].** Default 2 hops; follow stated links only; build synthesis candidates from SETTLED links only (investigate links are provisional); directional from the verb by default, with the symmetric reading as a view; deduplicate by triple. On the saved dumps the stated two-hop view has 105 chains and 58 distinct triples [P]. Synthesis candidates from settled links only: **0**, because the one settled row is not_stated [P]. The 57 distinct triples above are the comparison over all stated links regardless of status.

**Verbs agreed (t2696u) [A].** Query by relation WORD now (ground truth). `verb_synset` becomes an optional index only once the verb senses are signed off (open, Q-decisions-043). Ask words (`ask_relation`: acts on, is linked to) are their own relation class, not verbs.

**Rows without a stated value agreed (t2696u) [A].** The 6 rows with no stated value are kept and flagged `no_stated_value`; they count in coverage and are left out of sign math (coverage ? 17; sign math ? 11).

OCB-QL only *finds* candidates; it does not sign them. Any ! built from a chain needs a GG self-contained proof (t2690u).

---

## 5. Provenance in queries

`;` splits a sentence into its IM part and its GG part (Steven, t2692u). In the table, the IM side is `task_id`, `handin_id`, `verdict`; the GG side is `paper_id` and `quote`. `proof_type` (derived) says which side a row can lean on: `gg` 129, `im-only` 145. Under t2690u, IM-only signing fits simple extraction; creative work such as the hunt needs GG.

---

## 6. Ordinals per Ek

Steven, t2694u [A]: "Could the ordinals be stored per Ek, so that the ranking is just another piece to be refined along the way?" Each Ek Hyper-Layer stores its own ranking ordinals and refines them over time; no single ranking scheme has to fit every embedding.

The table `ek_ordinals` holds one row per (Ek, ordinal), so adding an ordinal means inserting a row. The rd layer declares reader-agreement magnitude as its first ordinal. Difficulty (solve rate), cost and reuse (across subtasks) are recorded as future candidates only, with no values [P]:

| Ek | ordinal | column | direction | state |
|---|---|---|---|---|
| rd | magnitude (reader agreement) | `magnitude` | descending | declared, first |
| rd | difficulty | none | ascending | candidate |
| rd | cost | none | ascending | candidate |
| rd | reuse | none | descending | candidate |

The saved dumps carry no difficulty, cost or reuse fields for these rows, so none is invented here. Agreed (t2696u): rd keeps reader-agreement magnitude as its only ordinal for now; candidates are added lazily when a real use-case asks.

Ranking uses `current_agreement` (t2696u). Reset investigate rows sit in a pending re-read band; first-round `magnitude` is history only. rd declares reader-agreement magnitude as its only ordinal for now; difficulty, cost and reuse stay candidates, added lazily per real use-case.

---

## 7. Open items (named, not assumed)

1. **Missing reader data**: pulling the other 271 reader timelines needs live `og show`, which is blocked by the OpenGoat pause and pending Steven's go. Until then those 271 stay `unknown`. Q-decisions-042
2. **Verb senses**: verb-sense sign-off is needed before `verb_synset` becomes an optional index. Q-decisions-043
3. **Refinements once running**: Steven, t2697u [A]: "I expect we'll have to invest more time into it once it's actually running something." Q-decisions-044

The earlier open lists of revisions 1 to 3 (investigate exit, scope, fresh readers, ranking after reset, exact 5/6, reader unit, verbs, intake, path rules, rows without a stated value) were decided by Steven on t2696u and t2697u and are recorded in D-014.

**Limits.** Saved dumps only; no live og call, no mint. The gate checks form and bytes, not meaning. The store holds fleet data only locally; nothing of it is committed.
