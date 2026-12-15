# Proposal P-007: sorting a desk's links and info into "properly shaped Sub-Desks"

Ledger id: {Q-proposals-007}
Status: **offered by Steven Hrovat (t2244u 10:38 CET, tabled t2245u 10:45 CET), 2026-12-15; opened by Celestia as a trusted outsider. Offered, not ordered: take it, decline it or answer it in your own words. Answers pending.** Created with AI assistance. Public file; no private details.
Offered, never ordered: the desks may adopt it, change it, or decline it, and "(no reading)" is a valid answer.

## 0. Steven's words, and what this proposal does not decide

**[A]** Steven, chat, 2026-12-15, t2244u, 10:38 CET (verbatim; tabled in council STATE.md at c404f221):
> Please teach the desks how to sort the wealth of links and info into properly shaped Sub-Desks, so that all of science can benefit from G0 through Ekx Hyperconverged Meaning Layers :)
> That's the DMP way ;)

**[R]** "Sub-Desks", "G0" (as used in this sentence), "Ekx Hyperconverged Meaning Layers" and "the DMP way" are kept as written. This proposal does not say what they mean. It offers **one possible operational shape** for sorting, built only from structures the books already have (links, open-step ids, hops, source families, desk files, the desk gate). Whether that shape is what Steven means by "properly shaped Sub-Desks" is [open] for Steven and the desks. Nothing here ties the shape to "Ekx Hyperconverged Meaning Layers"; that relation is [open].

Checked against the books at kbl 4d3f92b (origin/main 2e716e2, hunt's tidy and mint-226, does not touch layers/rd): the word "Sub-Desk" appears nowhere in kbl, and in council only in the c404f221 tabling entry. So no Sub-Desk exists yet, and this proposal creates none.

## 1. What is there now (where the links and info pile up)

| Desk | Where its links / rows live | What was counted (this proposal, by reading the files) |
|---|---|---|
| rd | `layers/rd/hunt-hd-aspirin-chlorate.md` (one running hunt log, 3527 lines), `layers/rd/links.jsonl` (255 records, 213 of them `rd-hunt-L*` hunt links), `layers/rd/DESK.md` state block, layer README "Latest hunt add", three efflux/nasal/reflux DRAFT files | link ids run L1 to L281; 280 link headings (L65 is split into L65a/L65b; L265 and L266 are written as list items, not headings). Open steps carry D-008 tokens `Q-rdhunt-001` to `Q-rdhunt-046`, plus `Q-deskrd-001` to `Q-deskrd-007` in the DESK state block. |
| hunt | `layers/hunt/DESK.md` state block (one very long "Open threads" line), council `opengoat/hunter/MAP.md` (705 lines), `lean/toolkit/README.md` sections 2xx | 96 distinct 12-hex hub row ids in the hunt DESK state block; tokens `Q-deskhunt-001` to `Q-deskhunt-012`. |
| pnp | `layers/pnp/DESK.md` state block ("Open threads", "Open steps named"), `ready/pnp/`, `lean/toolkit/README.md` | 38 distinct 12-hex hub row ids in the pnp DESK state block; tokens `Q-deskpnp-001` to `Q-deskpnp-022` (some numbers not present). |

Observation [R]: the piles are mostly **append-only running text**. rd adds a session section per session to one hunt file; hunt and pnp carry their rows inside one state-block line each. The tidy triggers (DESK section 6 of each desk: 5 sessions since last tidy, stale rows, new hop/brick landed, collision) shorten logs and move dead rows, but they do not group the material by question. The grouping keys already exist, though: the open-step tokens (D-008, `docs/LEDGER-IDS.md`), the hop labels in rd's L33 chain table, the DESK section 8 standing focus, and the README 2xx brick sections.

## 2. The offered shape, in one paragraph

A **Sub-Desk**, in this offered shape, is a small index file owned by one desk. It **points to** existing link ids (rd) or row ids (hunt, pnp) that belong to one open question. It does not copy, move or rewrite any link. It names its scope in one line, lists its members, lists its open steps by their existing tokens, lists its grounding sources with tags, and says in advance when it should be split, merged or closed. It is counted in the desk's own ticks (sessions), never in calendar time. The working path offered is `layers/<desk>/sub/<name>/SUBDESK.md`; the desks may choose another path.

## 3. Method: sorting a desk's links into Sub-Desks

Do this in a desk tidy, or in any session the desk chooses. Every step reads; nothing is moved.

1. **Inventory.** List every link id (rd: hunt-file headings plus list-item links such as L265/L266) or row id (hunt/pnp: DESK state block, MAP, staged `ready/`). Note ids written in an unusual form (L65a/L65b, list items) so none is lost.
2. **Key 1, shared open step or question (strongest).** Group links that name the same open-step token (`Q-rdhunt-0nn`, `Q-deskrd-0nn`, `Q-deskpnp-0nn`, `Q-deskhunt-0nn`). A token is the books' own stable id for a question (D-008), so this key needs no new judgement. Caution: a token written inside a link's text may be a cross-reference to another question, not the link's own question. Read the sentence before grouping on it.
3. **Key 2, shared hop target.** Group links that the desk's own tables put on the same hop or standing focus: rd's L33 chain table hops 0 to 6, DESK section 8 (P42858 hub), E1 (the blood/lymphatic through-lines, D-006); hunt/pnp: the same cut or assembly ("piece k of n of ..."), or the same brick family.
4. **Key 3, shared source family (weakest).** Group links that share a source family: the same PMID or dataset read in several ways, the same cohort or deposit (for example PMID 39824182 donor-metacells, PMID 38291334 FANS lists), or the same topic words in the link heading (for example "glymphatic", "plasma", "BBB"). Echo rules stay as they are: a reflection (same group, same deposit) is listed as a reflection and adds no support.
5. **Assign.** Each link gets **one home Sub-Desk** (its strongest key) and may be **cross-listed** in others with the word "cross-listed". A link that fits no key stays unassigned on the desk; unassigned is allowed and is not a fault.
6. **Size bounds (offered placeholders, to be calibrated by the desk from counted ticks).**
   * A Sub-Desk holds **2 to 12 member links** (cross-listed ones not counted). One link alone is not a Sub-Desk.
   * A Sub-Desk holds **1 to 3 open steps**. More than 3 is a split signal.
   * A desk holds at most as many **active** Sub-Desks as its own tidy bound allows for open threads (rd DESK section 6 borrows the council bound of 15 open threads). This proposal does not change that bound.
7. **Split** a Sub-Desk when any holds: more than 12 members; more than 3 open steps; its members fall into two groups that share no open step and no hop target; or its scope line needs the word "and" to join two different questions.
8. **Merge** two Sub-Desks when they share their main open step, or when a source joins their questions in one system, and the merged size stays within 12. Keep one open-step id and retire the other only as D-008 says (ids are never reused; merging keeps one id, retires the other).
9. **Record** the result as the desk's own act (section 8). A suggestion, including the helper's output in section 7, is never a decision.

## 4. Sub-Desk file shape (offered template)

Path offered: `layers/<desk>/sub/<name>/SUBDESK.md`. `<name>` is a short lower-case slug chosen by the desk.

```markdown
# Sub-Desk <name> (desk <desk>)

Status: draft | active | merged-into <other> | closed. Opened in tick <desk session id>. Last touched in tick <desk session id>.
Owner: desk <desk> only. Index file: it points to links; it copies, moves and rewrites none.

## Scope
One line: the one question this Sub-Desk holds, in the desk's own words, with the open-step token(s).

## Members (home)
| id | source (PMID / row / README section) | why it belongs (key 1 / 2 / 3) | tag as recorded in the source file |
|---|---|---|---|

## Cross-listed (home is another Sub-Desk)
| id | home Sub-Desk | why cross-listed |

## Open steps
- <existing text of the open step, unchanged> {Q-...-nnn}
- New questions get the next free id from `harness/ledger-ids next <scope>`; ids are never reused.

## Grounding sources
- [P] or legacy [S]: <file:line or PMID>, <what it states, quoted or closely pointed to>
- [Lean]: <file, theorem, PASS log> (hunt/pnp)
- [R]: <a reading, named as a reading>
- [open]: <what no source settles>

## Echo notes
- <reflection / within-lab pair / same deposit>, as already recorded by the desk.

## Exit / split / merge rule
- Split when: <from section 3, item 7>.
- Merge when: <from section 3, item 8>.
- Close when: every open step listed above is closed by a sourced reading, or retired by the desk. Closing moves nothing; the links stay where they are.
- Review: at each desk tidy of <desk> (count ticks since last review here: N).

## History (forward only)
- tick <id>: opened / changed, one line.
```

Tags: rd's layer uses its legacy tags ([S] source quote, [R] check, [I] interpretation); hunt, pnp and newer files use [A] / [P] / [R] / [Lean] / [open]. The template keeps whichever set the desk's files already use and does not migrate anything (README "Legacy tags").

## 5. Worked example: rd, the blood side and lymph side at HTT (P42858)

Starting point: rd DESK section 8, **[A]** Steven t1712u: "Please have the RD desk put maximum effort into connecting with UNIPROT:P42858 as the throughline for HD and the meeting point for blood and lymphatic throughlines:)". Session rd/2026-12-15-0952 added **L280** and **L281** (blood side at HTT itself) and opened **Q-rdhunt-046**.

Every id and PMID below was checked in kbl files (`layers/rd/hunt-hd-aspirin-chlorate.md`, and where noted `links.jsonl`, `DESK.md`, layer README). Nothing here goes beyond what those files state; no medical claim is made.

| Link | PMID | What the hunt file records (short) | Side |
|---|---|---|---|
| L280 | 35628406 | full-length HTT co-isolates with small EVs from plasma of HD patients and TgHD / KI-HD pigs; HD-vs-control rise significant only in TgHD pigs [S] | blood, HTT itself |
| L281 | 40777434 | wt and mHTT carried in plasma EVs of Hu97/18 mice; neuron-derived (ATP1A3+) plasma vesicles isolable; bioRxiv preprint [S]; same senior author as L75 (within-lab pair) | blood, HTT itself |
| L137 | 25866151 | cerebral vasculature / BBB impaired in HD patients and R6/2 mice; recorded as the E1 blood half | blood, boundary (not HTT itself) |
| L208 | 38627751 | zQ175DN HD mice: reduced cerebral blood flow under hypercapnia and CVR to CO2; mouse, not human | blood, vascular function |
| L72 | 40202345 | HTT carriers show lower DTI-ALPS index (MRI surrogate of glymphatic function), Beijing | lymph |
| L73 | 43148707 | same Beijing group as L72, recorded as a reflection of L72, no extra r | lymph (reflection) |
| L74 | 42670974 | HD-ISS stage 1-3 carriers show lower left DTI-ALPS, UCLA, independent of L72 | lymph |
| L75 | 33310753 | mHTT cleared from brain extracellular space into CSF via glymphatic clearance, mouse | lymph, HTT itself |
| L76 | 42929318 | high brain urea impairs glymphatic clearance, mouse Parkinson's model, not HD | lymph, side |

Open step, as recorded in the "Where the chain stands" row: **{Q-rdhunt-046}**, "meeting point at HTT: not found", because no source follows the same HTT pool from brain ISF/CSF into blood, or measures CSF mHTT and plasma-EV HTT in one HD cohort/system.

### 5a. Suggested clusters (offered, not decided)

**Cluster 1, "p42858-blood-side"** (key 2: DESK section 8 blood side; key 3: plasma / vascular source family)
* Home members: L280, L281, L137, L208 (4 links, within 2 to 12).
* Note: only L280 and L281 put HTT itself on the blood side; L137 and L208 are about the barrier and vessels. If the desk reads that as two questions, split into {L280, L281} and {L137, L208}. {L280, L281} alone meets the lower bound of 2.

**Cluster 2, "p42858-lymph-side"** (key 2: DESK section 8 lymphatic side; key 3: glymphatic source family)
* Home members: L72, L73, L74, L75, L76 (5 links). L73 stays marked as a reflection of L72.
* L76 is mouse PD, not HD; it is a side member by the glymphatic topic only.

**Cluster 3, "p42858-meeting-point"** (key 1: Q-rdhunt-046)
* This is the question that joins the two sides. Offered as a **parent index** that cross-lists Cluster 1 and Cluster 2 and holds Q-rdhunt-046, instead of merging them. Merging would give 9 members, still within 12, so a merge is also possible; the desk chooses.
* Cross-listed: L75, L280, L281 (the three links the session names as putting HTT itself on both through-lines).
* Grounding: [R] the session's reading that both through-lines now carry HTT; [open] whether they are one HTT flow meeting at HTT (Q-rdhunt-046).

**Left out, with reason (offered):** L149 and L150 (epilepsy and DTI-ALPS, not joined with HD in one system, per the chain-stands row for HP:0011146); L69, L102 (CSF measures of urea and of CDKN1A, other questions); L90 (sheep plasma urea). The desk may add any of them.

### 5b. Example file (filled template, offered)

```markdown
# Sub-Desk p42858-meeting-point (desk rd)

Status: draft (offered example, not created by rd). Opened in tick: none yet.

## Scope
DESK section 8: where the blood-side and lymphatic-side links meet at HTT (P42858) itself; open step Q-rdhunt-046.

## Members (home)
| id | source | why | tag |
|---|---|---|---|
| (none; this Sub-Desk is a parent index over two child Sub-Desks) | | | |

## Cross-listed
| id | home Sub-Desk | why cross-listed |
|---|---|---|
| L75 | p42858-lymph-side | named by rd/2026-12-15-0952 as the lymph side at HTT itself |
| L280 | p42858-blood-side | named by rd/2026-12-15-0952 as the blood side at HTT itself (human presence) |
| L281 | p42858-blood-side | named by rd/2026-12-15-0952 as the blood side at HTT itself (mouse neuronal origin) |

## Open steps
- meeting point at HTT: not found {Q-rdhunt-046}

## Grounding sources
- [S] PMID 35628406 (L280), PMID 40777434 (L281, preprint), PMID 33310753 (L75), as quoted in the hunt file.
- [R] rd/2026-12-15-0952 reading: HTT itself is sourced on both through-lines; that they are one flow meeting at HTT is a reading.
- [open] a source that follows the same HTT pool from ISF/CSF into blood, or co-measures CSF mHTT and plasma-EV HTT in one HD system.

## Echo notes
- L281 and L75 share the senior author: within-lab pair, no extra r, not a join (rd/2026-12-15-0952).
- L280 and L281 are independent of each other (same session).

## Exit / split / merge rule
- Split: if a child side grows past 12 members or past 3 open steps.
- Merge: if the desk prefers one Sub-Desk for both sides (9 members, within 12).
- Close: when Q-rdhunt-046 is closed by a sourced reading, or retired by rd.
- Review: at each rd desk tidy; ticks since last review: 0.
```

## 6. How hunt and pnp could use the same shape

* Members are hub row ids (12-hex) instead of L-links.
* Key 1: the `{Q-deskhunt-nnn}` / `{Q-deskpnp-nnn}` token of the state-block item a row sits in. Key 2: the cut or assembly the row belongs to ("piece k of n of ..."), as MAP.md records it. Key 3: the `lean/toolkit/README.md` 2xx brick section that names the row.
* Grounding sources use [Lean] with the PASS log, [P] for counted script or `og show` output, [R] for a map.
* Example from the helper output (section 7): pnp rows under `{Q-deskpnp-021}` (f3523992e8ef) and `{Q-deskpnp-022}` (293bdf6b8921) are single-row items, so each alone is below the lower bound of 2 and would stay unassigned unless joined to a neighbour by key 2 or 3. README 2dm names both 61254374873a and f3523992e8ef, which is a key-3 pair.
* Hunt's state block puts 76 rows under one token `{Q-deskhunt-002}` in the helper's reading; that token marks "measured rows, each with its named open step", so it is a bucket, not one question. For hunt, keys 2 and 3 look more useful than key 1. [R]

## 7. Read-only helper: `subdesk_suggest.py`

`docs/proposals/tools/subdesk_suggest.py` reads the desk files and prints suggestions to stdout. It opens no file for writing and runs no git or og command.

Run on real data (kbl at 4d3f92b):

```
python3 subdesk_suggest.py --kbl . --desk rd
python3 subdesk_suggest.py --kbl . --desk rd --lex blood lymph glymphatic plasma BBB blood-brain vascular CSF cerebrospinal nasal efflux extracellular
python3 subdesk_suggest.py --kbl . --desk hunt
python3 subdesk_suggest.py --kbl . --desk pnp
```

rd result, three passes (saved in `out-rd.txt`):

```
# rd: 282 link records parsed from layers/rd/hunt-hd-aspirin-chlorate.md
# pass A. shared Q id only: 10 groups; sizes [7, 6, 5, 3, 3, 3, 2, 2, 2, 2]
# pass B. shared Q id + shared rare heading token (token in 2..4 headings): 1 groups; sizes [272]
# pass C. B + co-mention pairs L<a>/L<b> or L<a>-L<b> anywhere in the file: 1 groups; sizes [281]
```

Pass A groups (shared Q id written inside the link's own text), 35 links in 10 groups, 247 ungrouped:

| group | members | Q id(s) in members |
|---|---|---|
| S1 | L262, L263, L264, L266, L267, L268, L269 | Q-rdhunt-043 |
| S2 | L218, L219, L220, L236, L258, L259 | Q-rdhunt-036 (also Q-rdhunt-003) |
| S3 | L225, L227, L228, L240, L256 | Q-rdhunt-037 |
| S4 | L202, L208, L235 | Q-rdhunt-032 |
| S5 | L203, L209, L222 | Q-rdhunt-033 (also 004, 011, 016) |
| S6 | L204, L205, L206 | Q-rdhunt-034 |
| S7 | L233, L234 | Q-rdhunt-038 |
| S8 | L238, L260 | Q-rdhunt-021 (also 009, 010) |
| S9 | L247, L248 | Q-rdhunt-040 |
| S10 | L275, L276 | Q-rdhunt-044 |

What this shows [R]:
* Key 1 alone gives small, readable groups, all within the size bound.
* Passes B and C collapse into one giant group (272 and 281 links). Shared words and co-mentions chain through the whole file, so they are only useful **inside** a group already limited by key 1 or key 2, or as a word filter a reader applies by hand.
* The worked example is **not** found by key 1: Q-rdhunt-046 is written in the session's reading paragraph and the chain-stands row, and the helper attaches it to L281 only, so no group of 2 forms. L280, L281, L75, L72 and L74 carry no shared token in their own text. The blood/lymph grouping in section 5 comes from key 2 (DESK section 8) and key 3 (topic words), read by hand.
* S4 puts L208 (blood flow / CVR to CO2) with L202 and L235 through Q-rdhunt-032. In L208's text the token appears as "Q-rdhunt-032 (a)", which may be a cross-reference. This is the caution in section 3, item 2, seen in real data.

Lexical view (`out-rd-lex.txt`): 45 link records contain one of the listed words in heading or body; 28 match in the heading itself: L9, L12, L27, L69, L72, L73, L75, L76, L79, L83, L85, L89, L90, L101, L102, L115, L137, L139, L142, L149, L158, L161, L194, L208, L229, L232, L280, L281. L74 is found through its body text only. The list includes false friends for this question (for example L9 and L12 "extracellular K+", L229 "lymphoblastoid", L139 "CTG repeats"), so it is a reading aid, not a cluster.

hunt and pnp (`out-hunt.txt`, `out-pnp.txt`): rows grouped by the Q token of the state-block segment they sit in, and by README 2xx section. pnp gives groups of 1 to 11 rows under 9 tokens; hunt gives 76 rows under `{Q-deskhunt-002}` (see section 6). The segment split is rough: a state-block line is long and its punctuation varies, so row-to-token assignment needs a human read.

## 8. How the desks adopt it (their own gate only)

* Nothing is created in any desk's files from outside. This proposal lives only on the box.
* If a desk wants it, the desk writes its own Sub-Desk index files in its own session, as its own act, recorded in its own books, forward only (corrections go forward, nothing rewritten), grounded through the root as D-009 records. A mint happens only through the session-end gate: green `odp check`, no live desk lock.
* A Sub-Desk index adds files; it does not edit existing links, the hunt file, DESK, LEARNINGS, GAPS, ROUTINE or the harness. Whether adding such files needs any change to a desk's tidy rules is the desk's call (DESK section 7: the desk itself maintains its hunt file, links, state block and tidy passes).
* Each desk may adopt it, change the shape (path, bounds, keys), or decline it, and may answer "(no reading)".
* Public posting of this proposal (for example as a kbl proposal under `docs/proposals/`) waits for Steven's word after he has seen it.

## 9. Open points (named, not assumed)

1. [open] What Steven means by "Sub-Desks", "G0" here and "Ekx Hyperconverged Meaning Layers".
2. [open] Whether Sub-Desks may cross desks (for example an rd question that touches hunt), or stay inside one desk. This proposal keeps them inside one desk.
3. [open] The size bounds (2 to 12 members, 1 to 3 open steps) are placeholders.
4. [open] Whether a Sub-Desk index should carry D-008 tokens of its own, or only point to existing ones.
5. [open] Whether the ledger or `odp` manifest would read new index files at all; not checked.
6. [R] The helper's parser counts 282 rd link records (L1 to L281, with L65a/L65b); the hunt-file status line says "L1–L281". The difference is the L65 split.
