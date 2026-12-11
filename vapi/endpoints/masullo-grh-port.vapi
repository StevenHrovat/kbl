-- vAPI v0.1, the worked reference example: the Masullo GRH gap ported into Mathlib's language.
-- Format: vapi/README.md section 5. Created with AI assistance. DRAFT: nothing is final without Steven's word.
-- Nothing here is GRH mathematics of ours. Every Lean line quoted below is from the cited commit and is re-read by vapi/check.py.
-- The label "Masullo vAPI port" is the drafting brief's; the sources call the artefact a "Mathlib-only restatement" / "port" of
-- Arsenal.GRH (see the NOTE). No source read calls it a "vAPI" in so many words.

VAPI vapi:masullo-grh-port : perelman
  FROM ek:grh TO E0

  MOVES "the one open step of A. M. Masullo's route to GRH, the gap at every width (the formalization's `traceFormula_exteriorZeros`: the zeros outside the band |Re s - 1/2| < alpha cancel, for every alpha > 0), read at the zeros as `∀ α : ℝ, 0 < α → Gap f α`, in the card shape: an L-series by its coefficients, a proved structure on it, and one named open step answered `R136a1`, never an axiom"

  CHANNEL "gg:masullo-gap-card (a : ℕ → ℂ the coefficients; f : ℂ → ℂ a continuation of a; α : ℝ a width; the statement `∀ α : ℝ, 0 < α → Gap f α`; the open-step name 'Masullo: the exterior zeros cancel at every width'); drops: the trace-formula machinery and the 940-page draft's prose, none of which crosses; compose: n/a (a Prop-valued statement, no rotation-carrying numeric part crosses, so the complex-multiplication clause does not apply)"

  BOUND none_added "no zero-free region, no width bound and no rate is added: the port states that the gap at every width is equivalent to the conclusion (`masullo_gap_iff_grh`), so the open step stays exactly as open as GRH itself, the card stays circular, and no ledger (W, q) is declared because no step structure is fixed in the sources"

  FAITHFUL [P] check REPO im COMMIT 6b37eb2 arsenal/Arsenal/GRH.lean @257..258
    "theorem masullo_gap_iff_grh {a : ℕ → ℂ} {f : ℂ → ℂ} (hf : Continues a f) : (∀ α : ℝ, 0 < α → Gap f α) ↔ SeriesGRH a := (onLine_iff_gap f).symm.trans (grh_iff hf).symm"
  FAITHFUL [P] check REPO im COMMIT 6b37eb2 arsenal/Arsenal/GRH.lean @240..240
    "theorem onLine_iff_gap (f : ℂ → ℂ) : OnLine f ↔ ∀ α : ℝ, 0 < α → Gap f α := by"
  FAITHFUL [P] check REPO im COMMIT 6b37eb2 arsenal/Arsenal/GRH.lean @43..45
    "The formalization proved this first, at the level of the trace formula and over every number field (`introTrace_exterior_cancellation_iff_all_zeros_in_window`, `introTrace_cofinal_exterior_cancellation_iff_critical_line`); here it is restated at the zeros."
  FAITHFUL [P] review REPO gravity COMMIT a87567a docs/guid-v9/guid-v9-grh.md @479..479
    "whose own description says that it \"adds no mathematics the project lacks\"."
  FAITHFUL [P] review REPO gravity COMMIT a87567a docs/guid-v9/guid-v9-grh.md @481..481
    "So the card \"open step gives conclusion\" is proved and empty: the named hypothesis carries the whole claim."
  FAITHFUL [P] review URL "https://github.com/mccorvie/riemann-masullo/pull/7519"
    "This file adds no mathematics the project lacks. What it adds is the same facts in a Mathlib-only shape that DMP tooling reads."

  NEED [P] precedent REPO gravity COMMIT a87567a docs/guid-v9/guid-v9-grh.md @479..479
    "Our Mathlib-only restatement was offered as"

  SEE [P] review REPO im COMMIT 6b37eb2 arsenal/Arsenal/GRH.lean @47..47
    "This module proves nothing that is open. Standard axioms only."

  IMPL REPO im COMMIT 6b37eb2 arsenal/Arsenal/GRH.lean
  STATE minted
  NOTE "Evidence strength: PRECEDENT, not a stall. This is the reference case the layer is named after, so it carries no og row or session-log stall line; the NEED quote only records that the port exists and was offered. If Steven wants minted to require a stall, this example is `open` by that rule. State of the port: IM Arsenal.GRH exists and (per its docstring and the PR) uses standard axioms only; the upstream pull request mccorvie/riemann-masullo#7519 is OPEN, not merged (fetched 2026-12-11). Its checks are the PR author's report ('18 theorems', Lean/Mathlib v4.36.0) and were not re-run here. Layers: `ek:grh` has no layers/grh/ek.pdl in KBL yet (README Q6); the target `E0` is read as the shared checker vocabulary Lean + pinned Mathlib (README Q1). The same equivalence also exists restated against the v9 statements (gravity guid-v9-grh.md, F14, `V9GRH/Masullo.lean`); that Lean file is not in a repo clone on this box and is not cited as checked.";
