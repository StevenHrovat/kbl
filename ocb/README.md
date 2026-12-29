# OCB intake (`ocb/`): the Ordinality Corrected Bibliography

**What it is.** The intake and query store of **OCB**, the "knowing" layer under the KBL umbrella; PDL is the "asking/doing" layer (Steven, t2691u [A]: "OCB is the "knowing" layer and PDL the "asking/doing" layer, all organized under the KBL umbrella."). It was graduated from a drafts proof of concept into this repository on Steven's word of 2026-12-29 (t2697u [A]: "your recommendations are solid and can be commited :)"), with the decisions recorded in [D-014](../docs/DECISIONS.md). Python 3, standard library only (sqlite3). Draft; nothing here is scored. Created with AI assistance.

The query language, **OCB-QL**, is plain SQL over the table `ocb`: see [OCB-QUERY-LANGUAGE.md](OCB-QUERY-LANGUAGE.md).

## Data stays outside this repository

This repository is public. The seeder reads **saved** rd dumps from an external folder (default `/workspace/og-fleet-share/drafts/rd-synthesis/work/`, the same saved dumps the [OpenGoat bridge](../pdl/README.md) reads) and writes a local SQLite file `ocb/ocb.db`, which is gitignored. No dump, and no populated `ocb.db`, is committed. The tests use tiny synthetic records only. No live `og` call is made (OpenGoat is paused).

## Run

From the repository root:

```
python3 -m ocb seed [--dumps DIR] [--db PATH] [--timelines PATH] [--layer rd]
python3 -m ocb queries [--db PATH]
python3 -m unittest ocb.tests.test_ocb
```

* `seed` is an **idempotent upsert**: tables are created if missing, rows are inserted or updated by id, and the database is never rebuilt. Investigation state survives a reseed: `status`, `current_agreement` of a row that is (or was) under investigation are kept, and the tables `investigations`, `investigation_piqs` and `reader_rounds` are never cleared by the seeder. Declared `ek_ordinals` rows are inserted only if missing, so a layer's later refinements are not overwritten.
* `--timelines` (repeatable) names a folder or file of saved task timelines (`og show` dumps). Default: the dumps folder and `/workspace/rd-hurdle/`, if present.
* `queries` runs every statement in `queries.sql` read-only and prints the results.

## Files

| File | What it is |
|---|---|
| `seed.py` | the idempotent-upsert seeder; CLI flags above |
| `queries.sql` | the OCB-QL examples as plain SQL |
| `run_queries.py` | runs `queries.sql` read-only |
| `OCB-QUERY-LANGUAGE.md` | the OCB-QL draft, updated to the decisions in D-014 |
| `tests/test_ocb.py` | unit tests on synthetic records |

## Schema

Table `ocb`, one row per passed rd hand-in:

| Column | Meaning |
|---|---|
| `id` | `rd-<task>`; a whole-paper pair is `rd-<task>-p<n>` |
| `ek` | Hyper-Layer of the row (`rd`) |
| `a_id`, `a_label`, `b_id`, `b_label` | link endpoints and labels from the ask |
| `relation`, `relation_class` | relation WORD the paper states; class `verb`. Queries use the relation word |
| `ask_relation`, `ask_relation_class` | relation word of the ask; class `ask`: ask words are their own relation class, not verbs |
| `stated` | stated, not_stated, stated_differently, or NULL |
| `no_stated_value` | 1 when `stated` is NULL: kept, counted in coverage, left out of sign math |
| `verdict` | hub verdict, kept unchanged |
| `paper_id`, `task_id`, `handin_id`, `quote` | provenance (IM references and GG quote) |
| `kind`, `organism`, `study`, `effect` | record kind and context |
| `sign` | derived: stated `+`, not_stated `−` (scoped to the paper), stated_differently `?`, no stated value `?` |
| `magnitude` | derived: FIRST-round raw reader agreement, kept as history |
| `readers_agree`, `readers_total` | distinct readers whose final verdict is `passed`, and distinct readers with a final verdict |
| `reader_unit`, `reader_flag` | `distinct-reader`, or `unseparated` with the reason when the timeline cannot separate readers |
| `clears_barrier` | 1 if `6*readers_agree > 5*readers_total`, 0 if not, NULL if unknown |
| `magnitude_source`, `magnitude_note` | saved timeline and counting note, or why magnitude is NULL |
| `status` | `settled`, `investigate`, `unknown` |
| `current_agreement` | agreement of the current round; the ranking value |
| `proof_type` | `gg` if a quote is present, else `im-only` |
| `verb_synset` | NULL: verb senses not signed off (open) |

Other tables: `ek_ordinals` (ranking ordinals per Ek), `investigations` and `investigation_piqs` (the investigate tier, see below), `reader_rounds` (round 1 reader history in the local db only), `ocb_meta`.

## Magnitude and the two-tier gate

**magnitude = RAW reader agreement = agree / readers**, with **one final verdict per distinct reader** (Steven, t2696u). A verdict event is written by the hub judge and carries no reader; it is matched to the submission it judges by the shared timestamp `at`, and the submission's account names the reader. If a reader has more than one verdict, only the last counts. If a verdict cannot be matched to exactly one submission with an account, the row is flagged `unseparated` and verdict events are counted instead. In the three saved timelines available for passed rd tasks, every verdict matches exactly one submission and every reader is distinct, so the counts are unchanged: 4/4, 9/11, 4/6.

**First hurdle: strict `6*agree > 5*total`** (Steven, t2697u [A]: "My intent was >5/6 to pass, since otherwise -1/3 as error can land exactly on 0.5"). At exactly 5/6, a maximal reader error of −1/3 lands exactly on the 0.5 axis (5/6 − 2/6 = 1/2), which is ambiguous; strictly above 5/6 keeps that worst case above the axis. The integer test needs no fractions. **0.8334 is kept only as a human-readable display floor, never as the gate.**

| First-round raw agreement | status | current_agreement |
|---|---|---|
| strictly above 5/6 | `settled` | the first-round agreement |
| counts known, not strictly above 5/6 | `investigate` | NULL (reset) |
| no counts | `unknown` (needs data) | NULL |

Below the hurdle does not mean worse: the paper is likely more involved than a simple statement of facts (Steven, t2695u).

## The investigate tier (kept light)

* The gate only flags. **Scoping** is done by the in-house agents, who take a **holistic view of the whole paper** (papers often hold more than one claim), post a new investigation task for that paper, and generate one or more new **PIQs** handed out as new tasks (Steven, t2696u). An investigate item's resolution is therefore new PIQ task(s), not an automatic re-vote of the row. The table `investigations` records the paper, the flagged rows and the posted investigation task; how the agents scope is left to them.
* **Fresh reader**: any reader not in the original round. The reset round assigns new readers; the original round is kept as history (`reader_rounds`, round 1) and does not vote again.
* **PIQ close rule**: a new PIQ runs as a normal task through the same gate. If it resolves by finding a NEW link or fixing a broken chain, it closes with `!` (the new-PIQ-resolving connection) carrying a GG self-contained proof. If fresh readers simply converge and it clears, it closes as a settled `.`. `!` + GG is required only when a new connection is introduced. `investigation_piqs` enforces that a `!` close names a GG proof.

## Ranking and ordinals per Ek

The OCB is ranked by `current_agreement`. Rows whose current agreement was reset (NULL, status `investigate`) sit in a **pending re-read** band; rows with no counts are `unknown - needs data`. First-round `magnitude` is shown as history only, not as rank.

Each Ek declares its own ordinals in `ek_ordinals`. rd declares reader-agreement magnitude as its only ordinal for now (ranked by `current_agreement`). Difficulty, cost and reuse stay listed as candidates and are added lazily when a real use-case asks.

## Correlation rules

Default 2 hops; follow stated links only; directional from the verb (stored subject → object order) by default, with the symmetric reading as a view; deduplicate by triple (A, B, C). Synthesis (`!`) candidates are built from **settled** links only, because investigate links are provisional and unknown links are not gated yet.

## Checked on the saved rd dumps (2026-12-29, local only)

274 hand-ins read, 274 rows. Status: **settled 1** (`c72600884d2f`, 4/4), **investigate 2** (`b02a0bd764f6`, 9/11; `c0d060561377`, 4/6), **unknown 271**. Reader unit: distinct-reader on 3 rows, none flagged unseparated. No stated value: 6 rows. Sign over all rows: + 111, − 146, ? 17; sign math without the 6 no-stated-value rows: + 111, − 146, ? 11. Stated two-hop chains: 105, 58 distinct triples. Synthesis candidates from settled links only: **0**, because the one settled row (`c72600884d2f`) is not_stated; over all stated links regardless of status the earlier PoC view gives 57 distinct triples. These counts describe the local store; the data is not in this repository.

## Open items (named, not assumed)

1. Pull the other 271 reader timelines with live `og show`: blocked by the OpenGoat pause and pending Steven's go. Until then those rows stay `unknown`. Q-decisions-042
2. Verb-sense sign-off before `verb_synset` becomes an optional index; until then queries use the relation word. Q-decisions-043
3. Refinements expected once the intake is actually running something (Steven, t2697u). Q-decisions-044
