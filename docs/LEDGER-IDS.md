# Stable ids for ledger items (D-008)

Status: **recorded 2026-12-12 on Steven's word** (card answer t1671s5621, 2026-12-12 02:34 CET: "Yes, give them stable ids"). Created with AI assistance. Public file; no private details.

## Why

The mint manifest (see `harness/odp`, D-005) keeps an open-question / contradiction **ledger**. Until D-008 an item in it was identified by its text, so rewording an open item read as one item closed (RESOLVE) and one opened (WITNESS), and a real close could hide behind a reword. With a stable id the item is the same item however it is worded, and RESOLVE means exactly one thing: the id left the ledger.

## The scheme

* **Token:** `{Q-<scope>-<nnn>}`, written at the **end of the item**: a bullet or numbered entry, or one `;`-separated item of a desk state-block line ("Open threads", "Open steps named"), placed just before the `;` or at the end of the line. `scope` is lower-case letters and digits (the file or desk the item lives in); `nnn` is a zero-padded counter per scope, in order of first assignment. Example: `Q-deskrd-003`. The `Q` is for question/open step; the L-ids (L33, L118, ...) stay what they were, ids of links in the hunt file.
* **Items:** the entries of the real open-question lists (the sections listed below) and the items of the three desk state blocks. Text of every item was left exactly as it was; only the token was added (checked: removing all tokens gives back the previous file byte for byte).
* **Never reused.** A closed item's id is retired (listed under "Retired ids" below), not given to a new item. A new item takes the next free number (`harness/ledger-ids next <scope>`).
* **Rewording keeps the token.** Splitting an item: the old id stays with the part that continues the question, the other part gets a new id. Merging: keep one id, retire the other.
* **How odp reads it** (manifest format 2): an item carrying a token is ONE ledger atom keyed `L:Q-<scope>-<nnn>` (not by a hash of its text). New id = WITNESS; id gone from the ledger = RESOLVE; reworded = no step. An item without a token keeps the format-1 reading (its sentences, keyed by text hash), so nothing breaks; a reword of such an item still reads as RESOLVE + WITNESS. A token on a line that also carries a PMID/DOI/PMC/arXiv/GSE id still yields the G atom.
* **Tool:** `harness/ledger-ids list | lint | next <scope>` (read-only). `lint` exits 1 on a duplicate or malformed token.

## Assigned on 2026-12-12 (162 items)

| scope | where | items |
|---|---|---|
| charter | docs/CHARTER.md, 7. Open steps (named) | 16 |
| decisions | docs/DECISIONS.md, the three "Open steps" lists (D-002, D-005, D-006) | 14 |
| design0 | docs/DESIGN-v0.md, 5. Open questions for Steven | 3 |
| endecodedb | docs/HOWTO-ENDECODE-DB.md, 6. Open / not yet grounded | 7 |
| rootchain | docs/HOWTO-ROOT-CHAIN.md, 5. Open / not yet grounded | 7 |
| vapi | docs/HOWTO-VAPI.md, 6. Open / not yet grounded | 8 |
| vetm | docs/HOWTO-VETM.md, 5. Open / not yet grounded | 8 |
| vii | docs/HOWTO-VII.md, 5. Open / not yet grounded | 8 |
| pdl | docs/PDL-v0.md, 9. Open questions | 16 |
| hdesign | harness/DESIGN.md, Open steps | 5 |
| efflux | layers/rd/hd-efflux-paths-fleet-draft.md, 8. Grounding gaps and open questions | 9 |
| rdhunt | layers/rd/hunt-hd-aspirin-chlorate.md, Open steps | 28 |
| cdkn1a | layers/rd/papers/HD-CDKN1A-APPROACH.md, 5. Open steps ledger (5.1 to 5.6) | 6 |
| deskrd | layers/rd/DESK.md, state block (Open threads, Open steps named) | 6 |
| deskhunt | layers/hunt/DESK.md, state block | 11 |
| deskpnp | layers/pnp/DESK.md, state block | 11 |

Not given ids on purpose: headings that only contain the word "open" but are not question lists (for example the hunt file's per-link entries, "BLANK open probe", the PIQ section of HD-CDKN1A-APPROACH, the "does NOT do [open]" list of READING-MINT1-NAKED-DUALITY), the desk template's placeholders, council-side files (LESSONS, toolkit READMEs, ROUTINE: council's files, not touched here), and lines that merely mention a contradiction or a closed step. Those stay in the manifest as text-keyed ledger atoms exactly as before.

## Known fragility (named, not hidden)

* **The desk state blocks are rewritten by the desks' own sessions** (every tidy). A session that rewrites an "Open threads" line and drops the tokens turns those items back into text-keyed atoms, and the next mint then reads one RESOLVE + WITNESS for them. A desk session should carry the tokens over and give a new item the next id. DESK-TEMPLATE section 6 says so. Council's routine text (ROUTINE.md) is not changed by this decision; adding the same sentence there is a routine change for Steven or Entropy to make (DESK-TEMPLATE section 7).
* An item given an id later (a token added to an existing text-keyed item) reads once as RESOLVE + WITNESS. Give ids when an item is created.
* Ids identify items, not their truth: a token never says whether the question is still really open.

## Retired ids

Closed by D-008 on 2026-12-12 (the three D-005 open steps D-008 decides; removed from the D-005 list, their wording is quoted in D-008): Q-decisions-004, Q-decisions-005, Q-decisions-006.
Closed by D-011 on 2026-12-12 (Steven, t1686u: the "v" in vETM means that it is virtualized; removed from the HOWTO-VETM open list, its wording quoted in D-011): Q-vetm-001.
Closed by D-011 on 2026-12-12 (Steven, t1687u: "dualistic" defined, and "The License" is Apache 2.0; removed from the D-010 open steps list, their wording quoted in D-010 and D-011): Q-decisions-023, Q-decisions-024.
Closed by D-012 on 2026-12-12 (Steven, t1689u: RSA defined, and a white hole key holder is "every part present at the start"; removed from the D-011 open steps list, their wording quoted in D-011 and D-012): Q-decisions-025, Q-decisions-026.
Closed by verification on 2026-12-12, council session run-0637 (the three D-002 open steps were done by D-003, the desk tidies and mint-1; sources quoted where each item lived in D-002): Q-decisions-001, Q-decisions-002, Q-decisions-003.
Closed by verification on 2026-12-12, council session run-0655 (hunt/2026-12-12-0700) (D-009 open step 2: mint-8-59bd9f6f1486, kbl e2701b5, is the first mint carrying root G0-b992de3723fa and records the kind ROOT; `odp root --trace` quoted in D-009): Q-decisions-020.
Closed by verification on 2026-12-12, council session run-0715 (pnp/2026-12-12-0716) (D-008 open step 4: O1LClb036.lean.check rewritten first-hand via check-o1-lclb036.sh on judge image 0a9d9a8ac3f6; 7/7 toolkit PASS logs now first-hand): Q-decisions-018.
Closed by verification on 2026-12-12, council session run-0755 (pnp/2026-12-12-0757) (pnp DESK open thread "pnp take path ... stays open until a hand-in under 2.3.26 gets a verdict": f0d8d2188a22, handed in 06:42 CET under og 2.3.26, judged proved, og mine 034953431c0a; counted og output in council session pnp/2026-12-12-0757): Q-deskpnp-011.
Closed by a sourced chain on 2026-12-13, council session run-0233 (pnp/2026-12-13-0233) (D-012 desk attempt; docs/HOWTO-ROOT-CHAIN.md item 8: diamond versions are allowed under the root-chain rule as written and enforced; [A] the owner 2026-10-26 in dmp 00, [P] dmp 00, cm vendor/README.md, cm DMP-022, cm PRs #7/#10/#11): Q-rootchain-008.
Closed by verification on 2026-12-13, council session run-0312 (hunt/2026-12-13-0313) (hunt DESK open step "harness/rules/hunt.md still quotes the older vAPI text": the rule file now quotes Steven t1688u and t1686u byte for byte from docs/DECISIONS.md D-011, the 2026-12-11 note kept as history marked superseded in part; harness/dryrun.sh section 1e checks the quotes, PASS): Q-deskhunt-005.

Closed by verification on 2026-12-13, council session run-2320 (hunt/2026-12-13-2323) (hunt DESK open step "cut-piece statements not printed by `og show` for some depth-1 pieces", DATAFLOW snag 5: og 2.3.23 printed the formal statement frame for 8 of 8 cut pieces shown 23:24-23:27 CET, 3 of them depth 1: 52eca25ef6a9, 3889814e2bfb, fec684b17297; [P] counted og show output, raw sha256 in council opengoat/sessions/hunt/2026-12-13-2323/RAW-SHA256.txt; the 2026-12-11 rows are no longer on the board and were not re-shown): Q-deskhunt-010.
Closed by a sourced chain on 2026-12-13, council session run-0414 (pnp/2026-12-13-0415) (D-012 desk attempt; docs/HOWTO-ENDECODE-DB.md item 7: the relation to the ENCODER.md boundary encoder is stated; [S] the owner, gravity PREP.md lines 2909-2910, inside the range ENCODER.md lines 5-7 answers; [P] ENCODER.md lines 16-19, 35, 207; [A] D-011 t1686u, D-012 t1689u; the open rest stays Q-decisions-028): Q-endecodedb-007.
Closed by verification with counted data on 2026-12-13, council session run-0437 (hunt/2026-12-13-0438) (D-008 open step 2, "desk sessions must carry the ledger tokens when they rewrite state blocks": the council routine text says so (ROUTINE.md "State blocks"), and 109 consecutive DESK.md commits d13c7c2..fb9e553 lint at 0 problems with 0 tokens lost unaccounted, 55 of them rewriting a token-bearing line; counted by council opengoat/sessions/hunt/2026-12-13-0438/token-survival.py): Q-decisions-016.
Closed by a sourced chain on 2026-12-13, council session run-0451 (pnp/2026-12-13-0452) (docs/HOWTO-VAPI.md item 5: GG channel fields at the envelope level; [S] t1200u limit vETM-E0-CLM-design.md line 46, [A] the owner gravity PREP.md 1178 and 3369-3371, existence.tex 610-612, [P] dmp 04-im.md 4400cce lines 42-43, 56, 155-164, 171-189; the per-kind payload fields split off as Q-vapi-009): Q-vapi-005.
Closed by verification on 2026-12-13, council session run-0725 (pnp/2026-12-13-0725) (pnp DESK open step "no NP-side brick (blocks 53ae0764e66f, e12332eb3592)": `lean/toolkit/vETM/FstPair.lean` [Lean]+PASS sidecar 07:30 CET, 35 decls, standard axioms, is an NP-side brick (`computableInPolyTime_fst`: `ComputableInPolyTime encodePair (fun x => x) Prod.fst`; `P_subset_NP_of_comp`: P ⊆ NP over the hub definitions); and both named rows read "prove accepted" in og show 07:26 and 07:30 CET (53ae0764e66f, P = NP → PH = P; e12332eb3592, NP ⊆ SigmaLevel 2), settled on other accounts, so they no longer block): Q-deskpnp-006.
Closed by verification on 2026-12-13, council session run-1106 (pnp/2026-12-13-1106) (pnp DESK open step "E0 strip cost when the leading 1 sits at the BOTTOM of the stack ... no machine and no step bound yet": `lean/toolkit/vETM/StripLast.lean` [Lean]+PASS sidecar 11:11 CET, 47 decls, standard axioms, gives one machine `slTM` and the exact count `2 * |x| + 2` steps over the hub's `ComputableWithin` (`computableWithin_stripLast`) and `ComputableInPolyTime`; the remaining lower bound and the hub's pair-code case split off as Q-deskpnp-015): Q-deskpnp-014.
Closed by verification on 2026-12-13, council session run-1703 (pnp/2026-12-13-1703) (pnp DESK open step "a LOWER bound for stripping a bottom 1 (no theorem says a TM2 machine cannot do it faster than linear ...)": `lean/toolkit/vETM/StripLower.lean` [Lean]+PASS sidecar 17:11 CET, 36 decls, standard axioms, proves `outputs_locality` (in `T` steps a `FinTM2` changes each stack only in its top `T * popBound tm` symbols) and, over the hub's `ComputableWithin`, `stripLast_time_lower` (`∃ K, ∀ n, n ≤ K * T (0^n 1)`) and `stripLast_not_constTime`; the pair-code half was answered by StripPair, pnp/2026-12-13-1619, README 2bb): Q-deskpnp-015.
Closed by a sourced table reading on 2026-12-13, council session run-1731 (rd/2026-12-13-1733) (hunt file L33 chain table, hop 1: "whether Cdkn1a is among RBM5's bound or differentially bound transcripts is open": L214's Supplementary Data 3 lists Cdkn1a among RBM5 targets in WT and R6/2 brain and in neither differential list; L217, sha256 d190d57c…; the continuing question takes Q-rdhunt-036): Q-rdhunt-035.
Closed by a sourced data reading on 2026-12-14, council session run-1435-1214 (rd/2026-12-14-1436) (hunt file L33 chain table, hop 1: "open step ZMAT3 vs CDKN1A in human HD SPN metacells": run as written on the open NeMO SPN donor-metacells of PMID 39824182, L254: ZMAT3 flat in HD, MW p 0.96, and no ZMAT3-CDKN1A co-variation in either genotype beyond depth-matched random genes; hop 1 stays open): Q-rdhunt-041.
Closed by verification on 2026-12-14, council session run-1323-1214 (hunt/2026-12-14-1325) (hunt DESK open step "AG25 symmetry ... still open: that the 1000 full 6 by 9 rectangles form one orbit is a script fact [P], not Lean, so the WLOG `u = A` for f2a8e60e1c10 is script plus 2bo transport": `lean/toolkit/AG25Orbit.lean` [Lean]+PASS sidecar (148 decls, standard axioms; built by the cut-off session hunt/2026-12-14-1148, run-1146-1214, landed unchanged), `one_orbit`; with 2ce's `card_symm` and `frameOf_bijective` no open step is left in the item; README 2ci): Q-deskhunt-012.
Closed by fix on 2026-12-16, council session pnp/2026-12-16-0059 (council opengoat/ROUTINE.md Lock bullet and session step 2 now write `og --hub <front> status`, matching og 2.3.30, which refuses a bare status with two hubs attached; the item lived in layers/pnp/DESK.md state block): Q-deskpnp-024.
Closed on 2026-12-16, council session rd/2026-12-16-0105 (the DESK section 4 vs ROUTINE.md Front B papercut disagreement settled by the council under the routine prompt rule, recorded in council opengoat/ROUTINE.md Front B; the Lesson 51 papercut day cap expired 2026-12-12 18:43 CET; both items lived in layers/rd/DESK.md state block): Q-deskrd-005, Q-deskrd-006.
Closed by verification on 2026-12-16, council session pnp/2026-12-16-0538 (desk tidy; pnp DESK open thread "queued hand-in f645f49860f3 ... kept open until og answers the papercut or a verdict line shows": `og --hub pnp mine --task f645f49860f3` reads "VERDICT your own on f645f49860f3: accepted; points pending" at 00:24 CET (tidy pnp/2026-12-16-0024) and again 05:39 CET 2026-12-16 [P], raw output council opengoat/sessions/pnp/2026-12-16-0538/mine-f645.txt; the item lived in layers/pnp/DESK.md state block): Q-deskpnp-002.
