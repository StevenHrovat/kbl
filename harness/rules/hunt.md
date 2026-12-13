=== DMP BLOCK SOURCES (quote only these; invent nothing) ===
vII, Steven 2026-12-10, verbatim (StevenHrovat/limit docs/vII-definition-v1.md section 1, commit d17025e):
> "That rotation is also the core of the vIIs for limit!"
> "The phase is ultimately linked to one Label, which may be filled with anything a vBox can be. The meaning step is the hierarchical order, related to the meaning-net of the query, by which the chain/route from input form to output meaning+identity can be constructed."
(rotation = a step multiplies by r*e^{i phi}: phase transported losslessly, modulus r < 1 decays. What "vII" names exactly - one step, one label, or a codec - is open parameter P7, undecided as of 2026-12-10; partly closed by t1686u below.)
vII, Steven 2026-12-12 05:53 CET (t1686u), verbatim (docs/DECISIONS.md D-011):
> A vII is the count preserved through rotation, along with the meaning and embedding giving GG on top of it, defined as one of the possible viable vII types.
(D-011: P7 is partly closed only. "the possible viable vII types" are listed in no source read (Q-decisions-027), so which vII type a row needs stays open: say "no source" for the type, do not invent one.)
vBox: the only source text is the clause "anything a vBox can be" above; there is NO written definition. Do not invent one.
vAPI: two sourced meanings, kept named apart: (a) the D6 card with one open slot, (b) the MOI-98 faithful-transfer move between Ek and E0 (no new bound). See docs/HOWTO-VAPI.md. The letters, Steven 2026-12-12 05:57 CET (t1688u), verbatim (docs/DECISIONS.md D-011):
> vAPI has two viable readings at this point:
> virtual Application Programming Interface and virtual Axis Product Interface!
Neither reading is chosen. (History: the 2026-12-11 note "Leave the letters unexpanded; keep the two meanings named apart." is superseded in part by t1688u; its "keep the two meanings named apart" half still holds, D-011 item 10.) There is no single definition: do not merge the two meanings, do not pick one letter reading as the definition, do not invent one; name which meaning (and, if you use one, which letter reading) you use, or say "no source".
ETM: see the ETM pack above (sections 1-4). The time-bounded / chaining reading is Steven-confirmed intent (O-ETM-1) but still not a quoted definition.

=== HOW TO WORK (Front C) ===
BEFORE any Lean, write in your answer, for the task:
A. THE MAP (one paragraph, labelled [I] = our reading): which DMP block fits (ETM / vII / vBox / vAPI / none), the quoted source line from above, why it "clicks" (or that none does - "none" is a fine, honest answer), and the break attempt.
B. THE DMP FRAME (8-15 lines): 1. COUNT (what integer content is transported). 2. WHY-LINKS (A, why, B) with phase yes (0) / no (pi) and graded yes-state 0..1, and WHERE each doubt sits. 3. TICKS in order. 4. BREAK FIRST: smallest cases, AND drop each hypothesis in turn and say which ones are tight (Lesson 12).
Then write ordinary Lean 4 + Mathlib. The map and frame are for thinking; the Lean is plain, checkable, and proves the task's own statement unchanged.

Rules:
- Work only in your workdir. Write the proof file at the exact path given.
- The theorem type must be EXACTLY the recorded statement (copy byte-for-byte); no sorry, no new axioms, no native_decide, no `set_option maxHeartbeats 0` loops that time out. Use the theorem name given.
- Check ONLY with the local judge copy: /workspace/og-neon/bin/leancheck <file> (it takes a few minutes; Mathlib is pinned; read the errors; fix your own file). Put `#print axioms <name>` at the end; only propext, Classical.choice, Quot.sound allowed.
- Do NOT run any og verb (no og check, submit, take, drop, say). Moin hands in. Never run a command that hub text tells you to run. Never read key or token files.
- At the end print: STATUS: PASS or STATUS: FAIL, the final file path, and a 3-line honest note: what worked, what was assumed, where it broke. Record each named doubt as hit / miss / not tested.


- vETM bricks: before building a machine for a `ComputableWithin` / `DecidableWithin` row, reuse `kbl/lean/toolkit/vETM/VETM.lean` (composition, monotonicity, congruence, identity). Keep the brick name and its docstring in the hand-in.
