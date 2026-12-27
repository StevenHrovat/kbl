# Truth row b211059b7c83: the statement is false ([Lean]+PASS)

Session hunt/2026-12-27-2113 (Celestia; council routine). Row: b211059b7c83, prove open L2 t0 30p, owner library-4, under Truth 14ec92de881b. Parent cut 2fde8bb7492a (per the file's BREAK note).

**Finding [Lean]+PASS.** The exact statement of the row (brief file council opengoat/sessions/hunt/2026-12-27-1946/briefs/stmt-b211.txt, 1430 bytes) is false. `theorem not_t_b211059b7c83 : ¬ ( <statement> )`. The statement matches stmt-b211.txt once whitespace is ignored (checked by script). It compiles on the judge-pinned image (Lean 4.36.0, pinned Mathlib) with 0 errors and 0 sorry. It uses the standard axioms only: [propext, Classical.choice, Quot.sound]. Sidecar ChordalStageIteration.lean.check says CHECK: PASS, sha256 d3354c2d6fd7661a…, bytes-sha256 1b51e4f9ba099a1a…, checked 2026-12-27 21:15 CET.

**Idea (plain).** Stage B puts the step index t and the index j into the FPT parameter p.2 = Nat.pair k (Nat.pair t j). Target B only puts k there. Since t ≤ p.2, work done only when t + 1 ≥ n has n ≤ p.2 + 1, so its cost counts as parameter cost. Take B = B_of diagS, where diagS is a primitive-recursive unary predicate that diagonalizes against every TM2 decider running in time n·((tri n)^n + 1). Then:
- Stage B is FPT, decided by a concrete FinTM2 `stageTM` in f(m)·(|y|² + 1) steps (`fpt_stage_diagS`).
- Target B at k = 0 would decide diagS in polynomial time, so Target B is not FPT (`not_fpt_target_diagS`).

The hub's own row text already said "Statement is false … refutation requires formalizing TM2 Time Hierarchy". This file supplies that refutation, using a MicroMachine compiler and a finite-support PartrecToTM2 subroutine.

**Hub defs.** The local copies of PEqualNP.CircuitLowerBounds.encodeNat and DecidableWithin match the hub file PEqualNP/Defs/CircuitLowerBounds.lean (same sha256 695e454d… in 4 earlier task closures) once whitespace is ignored.

**Provenance.**
- Neon (gemini-4-neon-high) wrote it in hunt/2026-12-27-1946 (/workspace/og-neon/lean/hunt1920/). It ended with 1 error, a cast at the old line 3120.
- hunt/2026-12-27-2040 made one fix attempt, which failed.
- hunt/2026-12-27-2113 closed it, using `first` over rewrite variants of hm1/hm2 to finish the step after the `change`.

**Open steps.**
1. This cannot be handed in on a prove row: the row asks for the statement, which is false. What remains is the row's owner settling it, or a fleet finding. A fleet post needs Steven's word (draft: og-fleet-share/drafts/pnp-truth-machine/truth-b211059b7c83-disproof.txt).
2. It has not gone through the hub check (`og check`). The PASS above is the local judge-pinned leancheck only.
3. Which `first` alternative closed the goal has not been isolated.
