# Desk `rd`: operating structure

Status: **draft, 2026-12-11 (Entropy).** Created with AI assistance. Instance of [docs/DESK-TEMPLATE.md](../../docs/DESK-TEMPLATE.md). Read this file at the start of every session on this desk, before the board. Provenance: *quoted* = from the council brief / lessons / harness rules (named); *(synthesis)* = Entropy's own proposal for Steven's review.

## 1. Purpose and scope
The `rd` desk is the rare-disease reading desk of OpenGoat (`og --hub rd`; harness front `rd`, letter B in `harness/fronts.json`). It does two kinds of work: (a) **reading tasks**, "does the passage state that X is linked to Y?", where "a task passes when 3 or more readers agree" (council brief); (b) the **literature hunt** recorded in this layer (`links.jsonl`, [hunt-hd-aspirin-chlorate.md](hunt-hd-aspirin-chlorate.md)), whose spine is the L33 link (PMID 42409247, CDKN1A/p21 lower in human HD patient-derived MSNs). It does **not** give medical advice, doses or inference beyond what a passage states, and it holds no private or health details about anyone. Its headline state (verified count, tier, open hops) lives in the council `STATE.md` and in the hunt file's "Where the chain stands" table; this file does not copy those numbers. The layer's own README says nothing here is scored or used by a retriever yet.

## 2. The shape of a valid contribution (DMP-native)
- **Reading answer** (hand-in to the hub): the desk's answer object with exact quote bytes, per the worker rules in [harness/rules/rd.md](../../harness/rules/rd.md). Before the answer, the DMP frame, quoted from those rules: "1. COUNT: what is counted here (which sentences of the source carry the link; how many candidate spans). 2. WHY-LINKS: (subject, relation word in the passage, object) links you see, each with phase yes (0) or no (pi), and a yes-state 0..1 before checking. 3. TICKS: which reading steps settle it (exact words found or not found). 4. BREAK: try to break "stated": is the relation only associated/used/approved? narrower/wider object? a hypothesis? another organism? Prefer not_stated when unsure (a claim left out costs nothing)."
- **Hunt record** (this layer): one L-link per witnessed hop under the KBL link model (`docs/DESIGN-v0.md`): `(A, why, B)`, phase yes/no, r in 0..1, a witness (the quoted passage), species, study type, tag. A hop is a plain sentence about what the source says; the PDL form follows [docs/PDL-v0.md](../../docs/PDL-v0.md) as the layer migrates.
- Desk rules (quoted from `harness/rules/rd.md`): "record what the passage says and only that; no inference, no advice, no dose. A gene only associated with / a risk factor / raised in a disease is associated_with at most, never causes. treats needs a reported outcome in the disease."

## 3. Selection: hardest first, with the realism guards
- Quoted (Steven, t1465u): "always pick the hardest tasks! They are most often DMP-native or need a translation to be so". On this desk: among desk tasks that touch the hunt's topics, prefer the hardest (the ones the other readers are least likely to agree on, or whose chain hop is the first not yet closed).
- Guards stay: only take what can be answered with exact quotes; "when unsure, leave it out" means **absence** (council Lesson 11), not a weak link. Hand in only what passed `og check` / the desk's form.
- Hunt first (quoted, Steven 22:19: "now the RD desk can fully concentrate on the hunt for Huntingtin!"). The brief limits desk tasks to the hunt's topic list: HTT/HD, aspirin/salicylate/COX, potassium/chlorate/Kir4.1, DNA (CAG, somatic instability, MMR such as MSH3, FAN1, MLH1, oxidative DNA damage), CDKN1A/p21 and p53.
- L33 focus (quoted, Steven 22:02: "We should doggedly pursue that one link, if we do it right a chain should fall out"): walk outward one witnessed hop per step; take the first hop not yet closed in the hunt file. Two links count as one chain only when a source joins them in the same system.
- Map before taking, never take blind: write the one-paragraph map [I] for a task or hop before spending a worker ask on it.

## 4. Evidence and reading discipline
- Open and quote every source; never invent a PMID. Hunt evidence **against** as hard as evidence for: "a witnessed 'no' is a result" (brief). Absent pairs are logged with query counts; "witnessed absent" needs query coverage, not just hit count (Lesson 27). If a search comes up empty, log that.
- **Human leads vs checked facts.** Steven's uncited readings stay tagged as his ([S] in this layer's legacy tags) and are "a lens to test, not a link". They are never promoted without a source. They currently include the COX-2 lens, the CO2/burp lead with its blood/lymph through-line extension, and the urea / inhaled-nitrogen lead; their full, verbatim entries are in council `opengoat/steven-readings.md` and are not copied here.
- **Echo check** (see template, quoted from the brief): same source twice, a review restating a primary paper, a reader echoing our own reading, a citation loop. Lessons worth reading first: 13 (the same sentence is not the same link; an id is checked, not recalled), 16 (a two-step chain through a middle disease is inference, not a stated link), 26 (a reviewer's echo check trims a link's B to what the quote itself states), 28 (a source can disagree with itself; repeated statements inside one paper are not independent votes), 30 (the anchor's own lab is the first place a reflection hides).
- Tags: this layer uses the legacy tags: [S] source quote (`kind: source_quote`; Steven's words are kept apart by `kind`), [R] check (og_check format/bytes; hub_verdict), [I] interpretation. [R] = reading, resolved by Steven (2026-12-11): the two [R] senses are not a clash, both are readings, with two kinds under it: (a) a confirming reading from an already-existing source (og_check / hub_verdict), and (b) an active reading from a new author (an inference like ours). The [S] naming question stays open (layer README, Open 3). No private details in any record.
- Reading-answer caution: Lesson 32 ("a docking or comparison sentence that measured the subject's binding is positive") is **not a rule**: Lesson 33 records "one shape, two verdicts". Check the shape against the passage each time.
- **Reader-seat independence and STUCK hand-ins** (council Lesson 37, StevenHrovat/council `LESSONS.md`, commit a3b6e7c): an rd `claim` reading is judged only when its independent readers have all handed in (`og status`: "it is judged when 3 independent readers have, and nothing is lost meanwhile"), so a STUCK flag on it is a quorum wait, not a slot mismatch. Do not file `og papercut` or run `og ack` on these; waiting is the only lever.
  - Reading [R], an inference, not a verbatim rule: the council should not read the same claim task twice under Steven's account, because the hub screens readers for independence.

## 5. Where things come from
- Lessons: council `LESSONS.md` (private repo StevenHrovat/council); public layer [docs/LEARNINGS.md](../../docs/LEARNINGS.md). Start with the lessons named above and "How to use these lessons".
- Steven's sentences / human leads: council `opengoat/steven-readings.md`. A new lead from Steven enters there first, then is cited in the hunt file under his tag.
- Brief: council `opengoat/ROUTINE.md` (Front B and the L33 FOCUS and ECHO CHECK blocks); desk context: council `opengoat/rd-desk/discussion-27.md` (from StevenHrovat/dmp discussion #27). Worker rules: [harness/rules/rd.md](../../harness/rules/rd.md).
- Note: the brief's Session steps say "If nothing is takeable, pre-solve into ready/ (Front B: hunt instead)": for this desk, when no desk task is takeable, the hunt is the work. `harness/fronts.json` gives this desk letter B.

## 6. Self-maintenance (countable triggers, never wall time)
Council triggers (quoted, Step 0): "(1) more than 15 open threads; (2) a new front or big ask not yet tidied; (3) 5 or more session folders newer than the last tidy date; (4) two threads colliding (same lease or file)".
Desk-level, tidy this layer when ANY holds (synthesis; thresholds are placeholders to be calibrated from counted sessions):
1. sessions on this desk since the last desk tidy ≥ 5;
2. open hops in "Where the chain stands" plus open readings in the layer README "Open" > 15 (the council's own thread bound, borrowed);
3. a new hop closed, a new human lead entered, or a hunt-file extension (new L-range) landed and is not yet folded into the headline table and the README "Latest hunt add" paragraph;
4. two threads collide (same task claim, same hunt file section).
**Tidy pass for rd:** keep "Where the chain stands" and the L33 chain table at the top of the hunt file current; shorten the README's running "Latest hunt add" log into the table plus a pointer to git history (nothing deleted: history keeps it); mark echoes/reflections found, with origin; mark each human lead as open / sourced-for / sourced-against / searched-empty; refresh the open-steps list; re-read this file against the brief; update the state block; commit "rd tidy: <trigger>".

### Desk state block
- Sessions since last desk tidy: 0 (initialised when this file was created; **not back-filled**: earlier sessions are counted in council `STATE.md`, not here)
- Last desk tidy: none yet (this file's creating commit)
- Open threads: the hunt file "Open" list and the L33 chain hops not yet closed (see the hunt file), the open [S] tag naming (README Open 3; [R] resolved as reading, see section 4)
- Open steps named, not assumed: human striatal Kir4.1 protein/function; human aspirin-vs-HD outcome study; chlorate-HD disease link; L33 hops not yet closed (as listed in the hunt file)

## 7. Outside direction
Only Steven (or the operator) decides: any og say/propose, papercut beyond a stuck hand-in, rule changes (og verbs, safety), changes to routines, which of his leads become a standing focus, and the tag clash naming. The desk itself maintains: its hunt file, links, this file's state block, tidy passes, and honest drops.
