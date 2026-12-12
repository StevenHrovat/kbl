# O1-TEST: is fusion a good candidate for a new viable O1?

Grounding (D-009): this layer is grounded through the root G0 (`G0-b992de3723fa`, [harness/ROOT-G0.json](../../harness/ROOT-G0.json)) and the Lean root [lean/root/StevenHrovatRoot.lean](../../lean/root/StevenHrovatRoot.lean): **[A]** Steven's root line (t1651, t1662, t1672), **[Lean]** one axiom `StevenHrovat.root`. A pointer, not a proof: the root carries provenance and credit, it proves nothing about this layer's content.

Council test, 2026-12-10, 22:52 to 23:04 CET. Coordinator: Moin. Workers: Opus (claude-opus-5-5) and Neon (gemini-4-neon), two asks each (the cap).
Internal work only. Nothing was sent to OpenGoat and nothing was posted to GitHub (no `og add/say/msg/propose`, no discussion comment).
Question from Steven (22:50 CET, verbatim): "Propose it as a test case for a new viable O1 and use that testing to see if it would be a good candidate."
Source of the five problems: DMP discussion #29 (fetched 22:5x CET). Session folder with briefs, transcripts and step log (council repo): `opengoat/sessions/meta/2026-12-10-2252/` (`steps.md`, `briefs/`, `transcripts/opus-225244.md`, `neon-225244.md` round 1; `opus-225858.md`, `neon-225858.md` round 2; tasks in `tasks/`).

Tags: **[S]** checked against fetched source text; **[S2]** secondary source only; **[U]** unchecked; **[I]** a DMP reading, not formalized; **[recalled]** textbook, not sourced here.

## 1. Verdict

**Not viable as a new O1 in the D5 sense. Weak as a test case, and worth having run.** Both workers, independently and again after cross-review, say the same: 0 of 5 candidate cards pass criterion (b) (one open step), and all five score 0 on (d) (honest DMP reuse) once Lesson 4's strip test is applied. Moin agrees after re-reading both transcripts. The best cards reach 5 to 6 out of 10; none is above "weak".

Reasons, in order of weight:

1. **A D5 O1 has a truth value that is fixed today and only unknown.** "O1 is c above (mu-1)/(mu+1) for every outside" (II.2.6) and "F_e(L) - 2C > log mu_4 = 1.91 at one box of fixed physical size" (III.5.6) are statements about a mathematically defined object. Every fusion statement here quantifies over machines or plants that do not exist yet ("every shot of a sustained 10 Hz run", "a full-coverage breeding blanket"). Such a statement has no truth value until something is built, so it is an engineering milestone that nature or industry has to deliver, not an O1. (This criterion was implicit in the rubric; Opus named it in round 2. It is the most useful result of the test. It is Opus's reading and Moin's agreement, not a D5 row.)
2. **Each card has several open steps, not one.** NIF: target gain at least 30 on every shot, 10 Hz, MJ-scale laser at 10% wall-plug (design target only), plus thermal efficiency and parasitic fraction. Tritium: the new source (F12) shows self-sufficiency depends on at least six parameters (burn fraction x fueling efficiency, processing time, availability factor, reserve time, doubling time, decay), and its own conclusion is that the state of the art does not meet them. Tungsten: at least three (core W radiation limit, retention budget, disruption mitigation). Neutron damage: F8 itself names two knowledge gaps. ITER: a calendar date, no chain around it.
3. **No honest DMP mapping.** The reflection coefficient / settle bound / cost floor can be named on the tritium inventory ([I]: a pool with decay q = 1 - 0.0547 per year and a constant surplus is a contraction I -> qI + s, the same class as II.3.2), but removing that reading changes no output on the card. It would pass the strip test only if someone actually instantiates `ETM/Machine.lean` with that map. That has not been written; do not claim it exists.
4. **Hub fit is poor** (Lesson 25): a proposal is a task under an existing task, only `pnp` and `rd` exist, no verb opens a new cause, and the library takes "known results bearing on P vs NP over the house defs". An informal open step was declined as "a trivial restatement".

Round 1 was not held to a stricter bar than III.5.6 itself: III.5.6 also carries an extra constant C and a paper-level (not Lean) "around it". The difference is that C is defined inside the O1 and the paper step is a mathematical argument, whereas a fusion margin is an outside number someone still has to supply (both workers, Moin agrees).

## 2. Best candidate cards

No card is viable. The two best are given in full so the work is not lost. Both keep their open steps visible.

### Best by structure: P4, tritium self-sufficiency, wording (iii) (Opus, round 2; scored 4 to 5 /10)
1. **Quantity.** Achieved tritium breeding ratio TBR (dimensionless). Requirement "breed all of its own tritium" [S, F7].
2. **Ledger.** One-pool yearly model, an elementary construction of Opus (not in D5, not in any Lean row): I(n+1) = q I(n) + s, q = 1 - 0.0547 (decay 5.47 % per year [S, F12]), s = (TBR - 1) B - L, with B the tritium burned per year and L other losses (both NEEDS SOURCE).
   Provable by a geometric series: (L-a) I(n) = q^n I0 + s (1 - q^n)/(1 - q); (L-b) for 0 < q < 1, I(n) >= I0 for all n iff s >= (1 - q) I0, i.e. TBR >= 1 + (L + 0.0547 I0)/B; (L-c) the inventory saturates at s/(1 - q), which bounds any doubling. Moin checked (L-b) numerically on 2000 random cases (all agree) and that 5.47 % per year matches a half-life of 12.32 years (half-life is [recalled]).
3. **O1 candidate.** "O1 is TBR_achieved >= 1 + (L + 0.0547 I0)/B for the blanket of a 3 GW D-T plant with eta_f f_b = 2 % and t_p = 4 h." I0 about 11 kg is [S, F12] for exactly those conditions.
4. **Around it.** Sourced: 5.47 %/yr, 11 kg, the self-sufficiency requirement. Provable once written: L-a to L-c. **Not covered:** B, L, whether a one-pool model is adequate (F12's own model tracks subsystems), and whether availability factor above 50 %, eta_f f_b above 2 % and processing time of 1 to 4 h are met at all (F12: the state of the art does not enable this). So this has several open steps; it fails (b).
5. **Falsifier.** A measured TBR from a Test Blanket Module (F7; D-T operation planned for 2039, F6) below the right-hand side. Refutes one blanket design, not the claim in general.
6. **DMP [I].** The contraction I -> qI + s would explain saturation and settle time if instantiated in `Machine.lean`. It says nothing about TBR itself.
7. **Desk.** Fetch the rest of Abdou et al. section 3.2 and the TBR_R formula, burn per GW-year, a primary source for the ITER burn fraction (currently [U]), DEMO fueling efficiencies.

### Best by total: P1, NIF target gain, universal form (Neon and Opus agree on the wording; scored 5 to 6 /10)
"O1 is: for a fixed target-and-driver architecture D operating at 10 Hz or more, every shot s in a qualifying continuous run has target gain G(s) >= 30." Compares measured 4.13 (8.6 MJ over 2.08 MJ on target [S, F2]) with the published minimum 30 at 10 to 20 shots per second [S, F4]. Universal in D5's style: one shot below 30 refutes it for D. Catch: already false for NIF today (4.13 < 30, one shot a day), and for a future plant it quantifies over a machine that does not exist, so it has no truth value today. It also leaves laser efficiency (design target 10 %, 10 kJ, 10 Hz, not yet demonstrated [S, F5]), thermal efficiency and parasitic fraction open. The narrow form "G >= 30 on one shot" is existential (a build confirms it, no finite series refutes it) and was rejected by both workers.

## 3. Score table

Criteria: (a) precise and checkable against a measured or published number; (b) everything else sourced or provable, one open step; (c) a falsifier exists; (d) honest reuse of DMP primitives (Lesson 4 strip test); (e) a literature desk could work on it. Each 0, 1, 2.

| Problem | Moin (a b c d e) | Moin total | Opus r2 | Neon r2 | Verdict |
|---|---|---:|---:|---:|---|
| P1 NIF target gain / rate / laser efficiency (universal form) | 2 0 1 0 2 | 5 | 6 | 5 | weak |
| P2 ITER schedule (D-T start 2039) | 2 0 2 0 1 | 5 | 5 | 4 | not viable (a forecast, no chain around it) |
| P3 Tungsten wall and disruptions | 1 0 1 0 2 | 4 | 4 | 3 | not viable |
| P4 Tritium breeding, wording (iii) | 1 0 1 0 2 | 4 | 5 | 4 | weak (nearest to an O1 shape) |
| P5 Neutron damage to materials | 1 0 1 0 1 | 3 | 4 | 3 | not viable |

How Moin reconciled disputes:
- P1 (c): 1, not Opus's 2: the universal form has a single-shot falsifier, but it is already refuted for NIF and cannot refute the field.
- P2 (a): 2, a published number can be compared to; its weakness is under (b), not (a). A high total here is a rubric artifact: a calendar date is easy to refute and easy to check, but it is not a step in any chain.
- P3 (e): 2, the desk work named in #29 (fetch the disruption-mitigation requirements, map which results were reproduced) is exactly literature work. Neon scored it lower because the mitigation numbers are not in the pack.
- P4 (b): 0 under the rubric's own rule (two or more open steps fail (b)). Opus scored (iii) 1 because the ledger is provable; the nearest partial credit is there, which is why P4 is called "nearest to an O1 shape" but not viable. (d): 0; Opus's round-1 1 fell to the strip test (his own concession).
- P5 (e): 1, because F8 itself says the engineering materials database does not exist; Opus scored 2 on desk-fetching the DOE PDF.

## 4. What is still unchecked

- **F8 [S2]:** the DOE Roadmap quote is confirmed only in Utility Dive and a third-party transcription (Moin's search today); the DOE PDF itself was not fetched. NASEM 2021 "beyond 5 MW.yr.m-2" came from that transcription; unit not checked.
- **F9 [S2]/[U]:** tungsten items come from conference slides (Loarte, IAEA FEC 15 Oct 2025), the Nucl. Mater. Energy 2025 re-baseline paper abstract, a Hobirk et al. FEC 2025 synopsis, and ITER Newsline 7 Jul 2025. The "Loarte et al., 5 June 2025" and ITR-25-005 documents named in #29 were not located. ITER disruption-mitigation requirements, the f_rad threshold and the in-vessel tritium retention limit are not in the pack.
- **F7:** the rest of the ITER tritium-page sentence ("Further research will be necessary to demonstrate the feasibility of large-scale tritium production and ...") was not read.
- **F11 [recalled]:** the power-balance condition G x eta_L x eta_th > 1/(1 - f), and eta_th and f, have no source yet.
- **F12 [S, abstract and section 3.2 text only]:** full PDF not read; the TBR_R formula and the rest of the section 3.2 list are unread. The ITER burn fraction of about 0.36 % comes from a third-party summary and is [U].
- **P4:** burn B per GW-year and other losses L have no source; the (L-a) to (L-c) lemma is not written in Lean (cost: low, it is elementary arithmetic; not done because nothing is stuck without it).
- **Not tested:** a narrow mathematical sub-problem inside fusion physics (a reduced plasma or transport model with a Hilbert-space reflection structure). Neon raised this as his strongest self-objection; Opus's criterion (truth value fixed today) would not exclude it (Moin's inference, not tested). Neither worker looked for one. Moin has not looked either. The five problems tested are the five plant-level headlines of #29.
- **Not checked at all:** CERN/F4E item (not needed), the NIF 12th-shot laser energy (so its gain cannot be computed; F1 says only "greater than 1").
- Moin's own checks today: NIF 11th/12th shot values and the 4.13 record, the LLNL S&TR numbers, the Thunderwall design targets, ITER Baseline 2024 dates and tritium-page quotes were re-read in the saved source texts (`council/opengoat/proposals/plasma/facts/`); the DOE quote, the tungsten items and F12 came from today's web search results only.

## 5. If the test had passed: what the proposal would look like (DRAFT ONLY, UNSENT)

It did not pass, so nothing should be sent. For the record, and so Steven can see the shape, this is the most honest version, kept to Lesson 25's rules (aim at a row, offer a known result, no re-proposal in new words). It cannot be addressed today: no existing pnp or rd row waits on it, and no verb opens a new cause.

> **To:** the owner of a (future) plasma/fusion cause. Not an existing hub.
> **Title:** Tritium inventory ledger as one checkable step (a card, not a theorem about plasma)
> **Ask:** Adopt as a task: prove, over the reals, that for 0 < q < 1 the recursion I(n+1) = q I(n) + s satisfies I(n) >= I(0) for all n iff s >= (1 - q) I(0), and that I(n) tends to s/(1 - q). Use q = 1 - 0.0547 (tritium decay per year, Abdou et al., Nucl. Fusion 61 013001, section 3.2). This is elementary arithmetic and says nothing about plasma or breeding.
> **Why it belongs:** it is the proved part around one named open step, "TBR_achieved >= 1 + (L + 0.0547 I0)/B for a stated plant", where B and L still need sources.
> **Honest limits:** the open step is an engineering milestone, so a desk can source and compare numbers but cannot close it; the GUID/D6 papers make no claim about plasma, confinement or neutronics; any DMP reading is [I].

For a public record instead (Steven's call, not posted): one comment on discussion #29, "tested as an O1 candidate on 2026-12-10, result: no viable O1, reason: truth value not fixed today and several open steps per card", with link to this file.

## 6. Route (both workers agree with Moin)

(i) Proposal to a hub: no. Reason: no existing row waits on it and an informal open step was declined before. (ii) Note on discussion #29: possible later, Steven's decision. (iii) Internal KBL entry (this file): yes, now.

## 7. Snags and process notes

- Workers ran text-only with no tools, so their step logs have no `date +%T` wall times beyond the harness rows in `steps.md` (round 1: opus 22:52:44 to 22:54:19, neon 22:52:44 to 22:56:22; round 2: opus 22:58:58 to 23:01:33, neon 22:58:58 to 23:02:26).
- Neon's round-2 point that adding F12 *lowered* P4's (b) from 1 to 0 is right: a real source made the diagnosis sharper, not the card stronger.
- Opus noted in round 1 that he scored (d) by his own sense of "forcing" with nothing to calibrate against; Neon's (d) = 0 everywhere rests on Lesson 4 alone. n = 1 test: a calibration, not a law.
- I did the web checks (DOE quote, tungsten items, F12) myself between the rounds; the workers saw only the text I pasted. F12 was added after round 1 on purpose, to see whether sourcing the missing margin would rescue P4; it did the opposite.
- Lesson candidate for LESSONS.md (not added, needs Steven's or the council's review): "An O1 candidate needs a truth value that is fixed today (a statement over a defined object); a claim about a machine not yet built is a milestone, however precise its number."
