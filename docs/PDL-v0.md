# PDL v0.1: Problem Definition Language, the backbone of KBL (DRAFT)

**Status: v0.1 design draft, 2026-12-11. A proposal by Moin, not a decision. Nothing here is built, parsed or scored.** Every design choice below is **[I]** (the group's reading) unless it carries a source. Steven decides; section 7 lists what he needs to decide.

Tags as in the repo README: **[S]** Steven's own words, verbatim, with source; **[I]** an interpretation by the group, marked until Steven confirms it; **[R]** a measured result, with commit and file. (CHARTER also uses **[T]**, the task as given. The rd layer uses **[S]** for a paper quote; see section 3.)

Read with: `README.md`, `docs/CHARTER.md`, `docs/DESIGN-v0.md`, `layers/rd/README.md`, `layers/rd/links.jsonl`, `layers/rd/hunt-hd-aspirin-chlorate.md`, `layers/fusion/O1-TEST.md`, `harness/GOVERNANCE.md`. Repo state read: commit `bac7e45`.

---

## 1. Why PDL, and the DDL analogy

**[S]** (Steven, 2026-12-11, in chat, about 05:30 CET): "Let's develop PDL as the backbone of KBL, then it's right where it belongs! That means the base E0 and everything up from that will be constructed in a similar way, giving massive compatibility advantages!"
**[S]** (Steven, same morning, in chat): "That also brings it under control and continued maintenance of the council, so take good care of it, please 😊"

What set this off: Steven shared a Google Cloud post on BigQuery's **DDL** (Data Definition Language). DDL statements (`CREATE`, `ALTER`, `DROP`) declare the structure of data and resources in a language the system parses, so tools act on that structure directly and no human has to wire each step. (The post was read in chat and is not in this repo. Only the general idea of DDL is used here.)

**The analogy [I]:**

| | DDL | PDL (proposed) |
|---|---|---|
| Declares | the structure of **data** (tables, columns, types, constraints) | the structure of a **problem**: entities, claimed relations, the evidence each claim is bound to, and the assumptions still open |
| Unit | a table or column definition | a **sentence**: one (A, why, B) link with its phase, weight, context, witnesses and echo check |
| Base | the catalog / schema registry | **E0**, the label registry (proposed in section 5, open) |
| Tools act on it | yes, the engine reads the schema | yes, retrieval, checking and council tooling read the sentences |
| Unknowns | `NULL`: a missing value | **open assumption**: a proposition whose truth value is fixed today but unknown (section 4). DDL has nothing like it. |

**PDL invents no new grammar [I].** It writes down the grammar KBL already uses by hand. The rd layer records every link as "**(A, why, B)** with phase and graded yes-state r (DESIGN-v0). Each link has a witness" (`layers/rd/README.md`, item 1). The hunt file writes the same thing as prose headings and bullets (`### L41. (A, why, B) — phase yes, r = 0.5 — context`, then `[S]` quote and `[I]` reading lines). `links.jsonl` writes it as JSON. PDL gives both forms one written grammar, so a hand-written link, a JSON record and (later) an OpenGoat row or a GUID claim become the same kind of declared object.

**Grounding of each part in the repo:**
* The triple and its phase: **[S, confirmed 2026-12-10, relayed by Moin]** "each link is a triple (A, why, B) with phase 0 = yes and pi = no" (CHARTER section 3, primitive 6).
* Four sectors for the phase: **[S, confirmed 16:39]** (CHARTER 3a): yes 0, turn pi/2, no pi, `?` open 3pi/2.
* The weight: **[S]** "+0.9 is the yes state of the 0...1 relatedness superposition." and the remainder is "undecided, as well as a measure of how much something can relate" (CHARTER primitives 10 and 11).
* The "not": **[S]** "We try to map every meaning, not is an important part of that." (CHARTER primitive 5)
* The card with one open slot: **[S]** "a card with one open slot, `R136a1`; refuted by one failing step" (D6 glossary, quoted in CHARTER section 4).

---

## 2. The PDL sentence: field spec and grammar

### 2.1 Fields of one sentence (`LINK`)

| Field | Required | Meaning | Today in `links.jsonl` | Today in hunt prose |
|---|---|---|---|---|
| `id` | yes | stable id, layer-prefixed (`rd:L41`) | `id` | `### L41.` |
| `A`, `B` | yes | entity refs: E0 ids, or a quoted label if not yet in E0 | `A`, `B` (`label`, `id`) | first and third slot of the heading |
| `why` | yes | the relation, a free word for now (closed vocabulary = open step) | `why` | middle slot |
| `PHASE` | yes | `yes` (0) / `no` (pi) / `open` (3pi/2, `?`); `turn` (pi/2) reserved | `phase` (`yes`/`no`/`undecided`) | "phase **yes**" |
| `R` | yes | yes-state weight in [0, 1] (CHARTER primitive 10); its formula is open (O11, O13, O16) | `r` | "r = 0.5" |
| `UNDECIDED` | no | remainder: undecided and headroom, never counted as no (CHARTER primitive 11); default `1 - R` **[I]** | `undecided` | not written |
| `CONTEXT` | no* | species, system, study type, disease model | `species`, `study` | "Species: … Study: …" bullet |
| `SCOPE` | no | what the link claims to be (for example "reading: what paper X states, not a claim that the biology is true") | `scope` | status tags such as "**mouse only**" |
| `WITNESS` | yes, at least 1 | tag + kind + source + optional span + text | `witnesses[]` (`tag`, `kind`, `paper`, `start`, `end`, `quote`, `note`) | `[S]` / `[I]` / `[R]` bullets |
| `ECHO` | no* | independence check: `independent_of …`, `reflection_of … EXTRA_R 0`, or `unchecked` | `echo` (1 of 81 records) | "Echo check" bullets |
| `GIVEN` | no | open assumptions this sentence depends on (section 4) | none | none |
| `BEARS_ON` | no | readings, lenses or chain hops this sentence informs, not proves | partly in `scope` | chain table "Hop 5" |
| `SESSION` | no | provenance: council session id | `session` | "NEW session …" |

\* Required for the rd layer by its own habit: every hunt link carries species/study. Echo is required in practice but often missing (see 2.4).

**[R]** Field use in the current rd layer (`layers/rd/links.jsonl` at `bac7e45`, 81 records, counted with a one-line Python key count): `id, A, why, B, scope, phase, r, undecided, witnesses` in 81 of 81; `session` 74; `answer, task, map_step` 41 (OpenGoat desk hand-ins); `species, study` 40; `hunt` 14; `note` 9; `echo` 1. Phases: yes 55, no 21, undecided 5. Witness (tag, kind): (S, source_quote) 93, (R, og_check) 41, (R, hub_verdict) 41, (I, interpretation) 21, (S, source_span_of_ask) 19, (I, review) 8, (R, check) 2. So the PDL fields above already cover every key in use. `answer / task / map_step` are desk-task fields, which PDL keeps as an `ANSWER { … }` block (left loose in v0.1).

### 2.2 Other statements

PDL v0.1 has six statement kinds. Each exists today as a habit in a repo file:

| Statement | Declares | Grounded in |
|---|---|---|
| `ENTITY` | a label in E0 (label, aliases, external id) | `links.jsonl` `A/B.label`, `A/B.id` (HGNC, ORPHA ids); CHARTER O3 (E0 registry) |
| `LINK` | one sentence (2.1) | rd README item 1 |
| `READING` | a reading by Steven or the group that is **not** a link | rd README: "Steven's uncited readings stay tagged as readings, never as links"; chain table: "Steven's COX-2 lens [S] 22:30 (lens, not a link)" |
| `SEARCHED` | a scoped absence: a pair looked for and not found, with query and count | rd README: "absent pairs are logged with query counts"; "'searched, not found' (scoped), not 'witnessed absent'" |
| `ASSUME` | an open assumption (section 4) | O1-TEST.md section 1 reason 1; vAPI card (CHARTER section 4) |
| `LAYER` | a named, pinned set of statements over E0 (section 5) | `layers/rd`, `layers/fusion` |

### 2.3 Grammar (EBNF, v0.1)

```ebnf
document   = { statement } ;
statement  = ( entity | link | reading | searched | assume | layer ) ";" ;

entity     = "ENTITY" eid "=" string [ "ALIAS" string { "," string } ] [ "XID" xid ] ;
link       = "LINK" id ":" "(" term "," why "," term ")"
             "PHASE" phase
             "R" weight [ "UNDECIDED" weight ]
             [ "CONTEXT" "{" kv { "," kv } "}" ]
             [ "SCOPE" string ]
             witness { witness }
             [ echo ]
             [ "GIVEN" aid { "," aid } ]
             [ "BEARS_ON" ref { "," ref } ]
             [ "SESSION" token ]
             [ "ANSWER" "{" kv { "," kv } "}" ] ;
reading    = "READING" id "BY" tag who [ "AT" token ] ( string | "TEXT_NOT_IN_REPO" ) ;
searched   = "SEARCHED" "(" term "," why "," term ")" "IN" token "QUERY" string "HITS" int
             [ "SCREENED" int ] [ "SESSION" token ] ;
assume     = "ASSUME" aid ":" string
             "FIXED" fixed_why
             "STATUS" ( "unknown" | "true" | "false" )
             [ "REFUTED_BY" string ]
             [ "SOURCE" source ] [ "RESOLVED_BY" source ] ;
layer      = "LAYER" lname "OVER" "E0" [ "@" hash ] [ "USES" lname { "," lname } ] ;

term       = eid | string ;                        (* string = label not yet in E0 *)
why        = token | string ;
phase      = "yes" | "no" | "open" | "turn" ;     (* 0, pi, 3pi/2, pi/2; "turn" reserved *)
weight     = number ;                              (* 0 <= w <= 1 *)
witness    = "WITNESS" "[" tag "]" kind [ source [ span ] ] string ;
tag        = "S" | "I" | "R" ;
kind       = "source_quote" | "steven_words" | "interpretation" | "review"
           | "og_check" | "hub_verdict" | "check" | "source_span_of_ask" | token ;
source     = ( "PMID" int ) | ( "PMC" int ) | ( "COMMIT" hex [ path ] ) | ( "HAND_IN" hex ) | string ;
span       = "@" int ".." int ;                    (* byte offsets, as links.jsonl start/end *)
echo       = "ECHO" ( "independent_of" ref { "," ref }
                    | "reflection_of" ref "EXTRA_R" number
                    | "unchecked" ) [ string ] ;
fixed_why  = string ;                              (* why the truth value is fixed today *)
id         = lname ":" token ;   eid = "e0:" token ;   aid = "A:" token ;   ref = id | aid ;
kv         = token ":" ( token | string | number ) ;
```

Write rules **[I]**: one statement per block, keywords in capitals, `--` starts a comment, quotes are byte-exact (as in `links.jsonl`, `offsets_rechecked`). A PDL file and `links.jsonl` should convert into each other with no loss. That round trip is the first test to write; nothing is built yet.

### 2.4 Checks a tool can run on a sentence (no meaning judged) [I]
1. Every `[S] source_quote` has a `source`. With a `span`, the bytes match the fetched text. (`og_check` does this today: "PASS (answer format and quote bytes; not meaning)", `links.jsonl`.)
2. `R + UNDECIDED <= 1`, and a `no` never comes from the remainder (CHARTER primitive 11).
3. A `READING` is never the target of a `WITNESS` and never counted as a link (rd README).
4. `ECHO reflection_of` forces `EXTRA_R 0` (as L50: `{"reflection_of": "PMID 42409247 (L33) …", "extra_r": 0}`).
5. A `LINK` with `GIVEN` on an assumption whose status is `unknown` is held open (section 4.3).
6. Echo coverage is low (1 of 81 JSON records carry `echo`; the hunt prose has more echo checks than the JSON). This is a gap, and PDL makes it countable.

---

## 3. Evidence and claim sources

PDL reuses the three repo tags with their README meaning, unchanged:
* **[S]** Steven's own words, quoted verbatim with source.
* **[I]** an interpretation by the group, marked until Steven confirms it.
* **[R]** a measured result, with commit and file.

**A clash already in the repo, kept visible and not resolved here.** The rd layer uses **[S]** for a *paper quote* (`kind: source_quote`), "Repo-wide README [S] = Steven's words — kept apart by `kind`" (`layers/rd/README.md`, Tags). Its Open item 3 reads: "Leave the open repo-wide **[S]** clash naming for Steven."
PDL v0.1 therefore makes `kind` **mandatory** on every witness, so `[S] steven_words` and `[S] source_quote` cannot be confused by a tool. **[I]** Choosing a new letter, or keeping S + kind, is Steven's call (section 7, question vi).

Other rules carried over from the repo:
* An **[I]** never raises R by itself. R comes from witnesses (DESIGN-v0 section 1, item 2: "r is derived from counts and graph shape").
* **[R]** witnesses are format/verdict checks (`og_check`, `hub_verdict`) or analyses with commit and file (for example the GSE3790 CDKN1A check in the hunt file). They say nothing about meaning unless the result says so.
* Model output (the AlphaFold entry in the hunt file is tagged **[M, model-only — not a source link]**) is not one of the three tags. **[I]** PDL v0.1 records it as `WITNESS [I] model …` and never as a link witness. Whether `[M]` becomes a fourth tag is open.

---

## 4. The open-assumption primitive

This is the part PDL adds beyond DDL. A database `NULL` says "no value stored". An open assumption says "the value exists and is fixed today, but we do not know it, and we have named what would settle it."

### 4.1 Grounding (what the repo says, and only that)
* **O1 criterion.** `layers/fusion/O1-TEST.md`, section 1, reason 1: "A D5 O1 has a truth value that is fixed today and only unknown." It contrasts "statements about a mathematically defined object" (D5 II.2.6, III.5.6) with statements that "quantif[y] over machines or plants that do not exist yet", which have "no truth value until something is built". The same file says this criterion "is Opus's reading and Moin's agreement, not a D5 row". So it is **[I]** here too.
* **The card.** **[S]** D6 glossary: "a card with one open slot, `R136a1`; refuted by one failing step". `READINGS.md`: "the slot a named hypothesis `R136a1`, never an axiom" (both quoted in CHARTER section 4).
* **Box-like O1.** **[S]** dmp discussion #26, comment 49 (2026-11-28 15:39 CET): "This Type native vAPI approach IS the BLANK Approach! It should also be the default assumption, where a box-like O1 is needed!" (CHARTER section 4).
* **`?` must not compose.** DESIGN-v0 section 1, item 11 (both council members): "`?` must not compose (a multiplicative `?` would turn two unknowns into a no, since (+-i)^2 = -1)". P4: a held link "is reached and named in the card, but does not vote and does not compose".
* **Tick.** CHARTER primitive 4: **[S]** "Decay is equal to a step forward in causality, so the uncertainty of this moment decays into certainty and thus a tick happens."

### 4.2 Declaring an assumption [I]
```
ASSUME A:<name> : "<one proposition>"
  FIXED "<why its truth value is fixed today>"
  STATUS unknown
  REFUTED_BY "<the one failing step that would settle it false>"
  SOURCE <where the proposition is stated> ;
```
Admission rule **[I]** (from the O1-TEST criterion): `FIXED` must name an object that exists today, such as a mathematical definition, a recorded dataset or a published text. A statement over things not yet built is rejected as an assumption and recorded as a milestone `READING`. One assumption has **one** proposition and **one** `REFUTED_BY` step (the card shape). If it needs several open steps, it is several assumptions (O1-TEST reason 2: "Each card has several open steps, not one").

Example, admitted (text quoted in O1-TEST.md, D5 II.2.6):
```
ASSUME A:d5-II.2.6 : "O1 is c above (mu-1)/(mu+1) for every outside"
  FIXED "statement about a mathematically defined object (O1-TEST.md reason 1)"
  STATUS unknown
  SOURCE "D5 II.2.6, as quoted in layers/fusion/O1-TEST.md" ;
-- REFUTED_BY: not written; the D5 text is not in this repo (open step)
```
Example, rejected at declaration (O1-TEST.md reason 1):
```
-- REJECTED as ASSUME: "every shot of a sustained 10 Hz run" quantifies over a machine that does not exist yet
READING fusion:nif-milestone BY [I] group AT "2026-12-10" "engineering milestone, not an O1 (O1-TEST.md)" ;
```

### 4.3 How a sentence depends on it, and how it resolves [I]
* A `LINK … GIVEN A:x` is **conditional**. While `A:x` is `unknown`, the link is held in the open sector: it is reached and named, it does **not** vote in Re Z, and it does **not** compose with other open links (DESIGN-v0 item 11 and P4). Its own `PHASE` and `R` are kept as written, so nothing is lost.
* **Resolves true** (a `RESOLVED_BY` source with an [R] or [S] witness): the link takes its declared phase and weight. **[I]** This is a tick in the sense of CHARTER primitive 4, uncertainty decaying into certainty, count +1.
* **Resolves false**: the link is **withdrawn to `open`, not flipped to `no`**. A false premise removes the support for a conclusion. It does not prove the opposite. A `no` needs its own witness (DESIGN-v0 item 1: a yes and a no "stay two links … never averaged").
* An assumption never resolves by an [I] alone, and never by a vote among readers.
* Each resolution is a statement change, so it shows in git history. **[I]** That history is the step ledger (`explain`, CHARTER section 5).

What 4.3 does **not** settle: whether "held open" uses Opus's `?` in Im Z or Neon's defer-to-v1 (DESIGN-v0 section 2, "Sector map: adopt?"), and how an rd open step such as an unwitnessed chain hop (empirical, not mathematical) relates to an O1-type assumption. Both are in section 7.

---

## 5. E0 and the layers in one grammar

**Not settled. E0 has no formal definition in this repo.** What the repo says:
* **[S]** "…the en/decode needs to have a base E0 meaning embedding to map to." (gravity `ROTATION.md` line 46, CHARTER primitive 3)
* CHARTER section 2: "E0 v0 is a default registry, untuned and not Steven's design."
* CHARTER section 5: replace E0 v0 by "a registry with a documented construction and a version/hash (O3)". O3: "how labels and aliases are built, versioned and pinned."
* LIMIT run 9 used "E0 + resolver" (CHARTER lineage table). The vETM design attaches spokes to E0 "through a vII typed vAPI" (limit `docs/vETM-E0-CLM-design.md`, CHARTER section 4; there marked [I], format Moin's).

**Proposal [I], for Steven to accept, change or reject:**
1. **E0 is the layer of `ENTITY` statements**: one per label, with aliases and an external id (HGNC, ORPHA, … as `links.jsonl` already uses), pinned by a content hash. E0 holds labels only and makes no claims, which matches "nothing about the content can be said other than it's Existence/Count" (CHARTER primitive 3).
2. **Every higher layer is a `LAYER … OVER E0 @hash`**: a set of `LINK / READING / SEARCHED / ASSUME` statements whose terms resolve to E0 ids. `rd` and `fusion` are layers today. A layer may `USE` another layer's ids, so a fusion `ASSUME` and an rd `LINK` can sit in one walk.
3. **Compatibility** (Steven: "massive compatibility advantages") comes from one rule: two layers compose when their terms resolve in the same pinned E0. Links never copy labels across. A term still written as a quoted label is a named open step ("not yet in E0"). Example: L41's A and B have `"id": null` in `links.jsonl`.
4. **Council layer** (from Steven's "brings it under control and continued maintenance of the council"): the council's own open steps (CHARTER O1–O16), hops and lessons could be `ASSUME / READING / LINK` statements in a `council` layer. Then "what is open" becomes a query and stops being a hand count. Changes would follow `harness/GOVERNANCE.md`: a test in `dryrun.sh`, a changelog line, and no rule changes without Moin and Steven. **[I]**, nothing built.

Open inside this proposal: whether E0 is "a meaning embedding" (Steven's word) or a registry (the repo's v0), or a registry that an embedding decodes against. **That is exactly what Steven must say** (section 7, question iv).

---

## 6. Worked example: L41, prose and PDL side by side

**Current prose** (`layers/rd/hunt-hd-aspirin-chlorate.md`, lines 524 to 528, verbatim):

> ### L41. (prostaglandin J2, impairs, 26S proteasome assembly and activity) — phase **yes**, r = 0.5 — **human neuroblastoma cells** — NEW session 2026-12-10-2300 (hop 5, Steven's COX-2 lens)
>
> - Species: human (SK-N-SH). Study: in_vitro.
> - **[S]** PMID 16737963 (2006) J Biol Chem: "We demonstrate that PGJ2 impairs 26 S proteasome assembly, which is an ATP-dependent process." / "This increase failed to overcome PGJ2 inhibition of 26 S proteasome activity." / "PGJ2 triggered a "repair" response including increased expression of heat shock, protein folding, stress response, detoxification and cysteine metabolism genes."
> - **[I]** A COX-pathway product (PGJ2, a PGD2 metabolite) acts on an assembly step of the protein-quality machinery. This is a source for the general shape of Steven's 22:30 reading, not for HD: no HTT or polyQ in the paper's abstract. Opus review: the abstract's ubiquitin-aggregation sentence is the lab's own earlier result (self-citation), so it is left out of B; that PGJ2 is a COX-pathway product is not stated in this abstract (L42 supplies the COX sensitivity). Direction matters: L41/L42 show COX products **disrupting** assembly, not COX-2 **verifying** it, so they bear on a different claim than the lens as Steven phrased it.

(The JSON form is `layers/rd/links.jsonl` line 61, id `rd-hunt-L41-PGJ2-impairs-26S-proteasome-assembly`: `r 0.5`, `undecided 0.5`, `scope "hunt: L33 hop 5 COX-2 lens (Steven 22:30 [S])"`, A/B `id: null`.)

**PDL v0.1:**
```
ENTITY e0:pgj2      = "prostaglandin J2 (PGJ2)" ;                 -- XID: none yet (links.jsonl id null)
ENTITY e0:p26s-asm  = "26S proteasome assembly and activity" ;   -- XID: none yet

READING rd:hop5-lens BY [S] steven AT "2026-12-10 22:30" TEXT_NOT_IN_REPO ;
  -- "Steven's COX-2 lens [S] 22:30 (lens, not a link)", chain table; verbatim words not in this file: open step

LINK rd:L41 : (e0:pgj2, impairs, e0:p26s-asm)
  PHASE yes
  R 0.5 UNDECIDED 0.5
  CONTEXT { species: human, system: "SK-N-SH neuroblastoma", study: in_vitro,
            disease: "none named (no HTT or polyQ in abstract)" }
  SCOPE "hunt: L33 hop 5 COX-2 lens"
  WITNESS [S] source_quote PMID 16737963
    "We demonstrate that PGJ2 impairs 26 S proteasome assembly, which is an ATP-dependent process."
  WITNESS [S] source_quote PMID 16737963
    "This increase failed to overcome PGJ2 inhibition of 26 S proteasome activity."
  WITNESS [S] source_quote PMID 16737963
    "PGJ2 triggered a \"repair\" response including increased expression of heat shock, protein folding, stress response, detoxification and cysteine metabolism genes."
  WITNESS [I] interpretation
    "A COX-pathway product touches an assembly check (26S proteasome assembly). Not HD, not HTT; PubMed PGJ2/15d-PGJ2/cyclopentenone PG AND (huntingtin OR polyglutamine OR huntington) = 0 this session."
  WITNESS [I] review
    "Opus review: ubiquitin aggregation in this abstract is the lab's own earlier result (self-citation), so it is not in B. That PGJ2 is a COX-pathway product is not stated in this abstract (L42's abstract calls the J2 series PGD2 metabolites and shows COX-inhibitor sensitivity). L41/L42 show COX products disrupting assembly, not COX-2 verifying it."
  ECHO independent_of rd:L42, rd:L49
    "L42 entry: 'Independent lab from L41.'; session 2026-12-11-0001 echo check: L49 'not a reflection of L41/L42'. The L41 entry itself has no echo line."
  BEARS_ON rd:hop5-lens
  SESSION 2026-12-10-2300 ;
```
(The two `[I]` witnesses are the `links.jsonl` notes, byte-exact; the three `[S]` quotes match both the hunt file and `links.jsonl`.)

What the encoding makes visible that the prose hides **[I]**:
* A and B have no E0 id. In PDL that shows as an unresolved term, a countable open step.
* The quotes have no byte span (`links.jsonl` has no `start/end` for L41, unlike the RUNX1 record). So check 2.4.1 can match text but not offsets.
* `R 0.5` has no derivation in either form (DESIGN-v0 O13/O16 open).
* Echo is recorded on L42 and L49, not on L41. PDL puts it on L41, where a tool looks.
* `BEARS_ON`, not `GIVEN`: the lens is a reading, not an assumption, and L41 informs it without proving it ("disrupting, not verifying").

---

## 7. Open questions for Steven

1. **Scope.** Confirm: PDL designed domain-neutral, proved out first on the rd links (81 JSON records; hunt links L1–L63).
2. **Declarative only, or a verb layer?** Keep PDL purely declarative like DDL (statements only; tools act on them), or add verbs that match the link workflow: `ASSERT` (add a sentence), `BIND` (attach a witness), `OPEN` (declare an assumption or open step), `CLOSE` (resolve one, a tick)? Moin's lean **[I]**: declarative v0.1, with verbs only as the names of git-visible statement changes, so history stays the ledger.
3. **The open-assumption design (section 4).** (a) Is "truth value fixed today, only unknown" (an Opus/Moin reading in O1-TEST, not a D5 row) the right admission test? (b) Should a false premise withdraw dependent links to `open` rather than flip them to `no`? (c) Is a held link `?` in Im Z (Opus) or deferred (Neon)? (d) Are empirical open steps (an unwitnessed rd chain hop) assumptions, or a separate kind?
4. **E0.** Is E0 the `ENTITY` registry pinned by hash (proposal in section 5), a meaning embedding (your word in `ROTATION.md` line 46), or a registry that an embedding decodes against? How are aliases built and versioned (CHARTER O3)?
5. **Relation vocabulary.** Should `why` stay free text (as today: "impairs", "associated_with", "any stated link") or become a closed, versioned list in E0?
6. **The [S] clash** (`layers/rd/README.md` Open item 3): keep `[S]` + mandatory `kind` (this draft), or give paper quotes their own letter? Also: does model output (`[M]`, AlphaFold entry) become a tag?
7. **The council layer.** Should the council's open steps, hops and lessons become PDL statements in a `council` layer under `harness/GOVERNANCE.md`?
8. **Phase `turn` and the `undecided` value.** `links.jsonl` writes `phase: "undecided"` (5 records). This draft maps it to `open` (the `?` sector). Is that the same thing? `turn` (pi/2) stays reserved until the sector question in DESIGN-v0 is decided (O14).

## Open steps (not decisions, named so they are not assumed)
* No parser, converter or round-trip test exists. First step after Steven's answers: `links.jsonl ⇄ PDL` round trip on all 81 records, with a pre-registered pass rule (every key preserved, quote bytes equal).
* Steven's 22:30 COX-2 lens text is not in this repo file. D5 II.2.6's refuting step is not in this repo.
* r formula (CHARTER O11, O13, O16), E0 construction (O3), MCP/vAPI meaning (O1) all stay open, and PDL does not decide them.
