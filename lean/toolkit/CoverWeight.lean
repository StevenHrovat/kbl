import Mathlib

/-! CoverWeight: the weighting (fractional-cover / LP-duality) lower bound for covers by all-zero
rectangles, in the shape of the pnp AG25 cover rows (pnp row fd1e6a8bf67c: "Could twelve arbitrary
allowed rectangles cover the rest of the required cells?"). Council pnp/2026-12-14-0423, run-0421-1214,
Celestia executor, no worker ask. Created with AI assistance.

English: put a nonnegative weight on each required cell so that every all-zero rectangle carries total
weight at most 1. Then any cover of the required cells by `k` all-zero rectangles has `k ≥` the total
weight; so a total weight above `k` rules out every `k`-cover. A fooling set is the 0/1 case.

DMP frame. COUNT: one weight per required cell, one unit per rectangle. WHY-LINKS: each required cell lies
in some rectangle of the cover (`hcov`), so its weight is at most the sum of its weight over the rectangles
that hold it; swapping the two sums gives, per rectangle, the weight it carries, at most 1 (`hrect`).
TICKS: `weight_le_cover` (the bound), `no_cover_of_weight` (the row-shaped `¬ ∃` form).
BREAK: with a negative weight the first step fails (a cell counted in two rectangles could lower the sum);
the bound is only as strong as the best weighting, and for fd1e6a8bf67c the best weighting found on the box
(LP over all 360907 closed all-zero rectangles of the table, script fact [P], kbl README 2bt) totals
about 10.65 < 12, so this brick does NOT prove that row; it records why that route is spent. -/

namespace CoverWeight

open Finset

variable {α β : Type*} [DecidableEq α] [DecidableEq β]

/-- Weighting bound: a `k`-cover by all-zero rectangles carries at least the total weight. -/
theorem weight_le_cover (z : α → β → Prop) (req : Finset (α × β)) (w : α × β → ℚ)
    (hw : ∀ c ∈ req, 0 ≤ w c)
    (hrect : ∀ (R : Finset α) (C : Finset β), (∀ i ∈ R, ∀ j ∈ C, z i j) →
      ∑ c ∈ req.filter (fun c => c.1 ∈ R ∧ c.2 ∈ C), w c ≤ 1)
    (k : ℕ) (R : Fin k → Finset α) (C : Fin k → Finset β)
    (hall : ∀ t, ∀ i ∈ R t, ∀ j ∈ C t, z i j)
    (hcov : ∀ c ∈ req, ∃ t, c.1 ∈ R t ∧ c.2 ∈ C t) :
    ∑ c ∈ req, w c ≤ k := by
  classical
  have h1 : ∀ c ∈ req, w c ≤ ∑ t : Fin k, (if c.1 ∈ R t ∧ c.2 ∈ C t then w c else 0) := by
    intro c hc
    obtain ⟨t, ht⟩ := hcov c hc
    have hnn : ∀ s ∈ (univ : Finset (Fin k)), 0 ≤ (if c.1 ∈ R s ∧ c.2 ∈ C s then w c else 0) := by
      intro s _; split_ifs <;> simp [hw c hc]
    have := Finset.single_le_sum hnn (mem_univ t)
    simpa [ht] using this
  calc ∑ c ∈ req, w c
      ≤ ∑ c ∈ req, ∑ t : Fin k, (if c.1 ∈ R t ∧ c.2 ∈ C t then w c else 0) := sum_le_sum h1
    _ = ∑ t : Fin k, ∑ c ∈ req, (if c.1 ∈ R t ∧ c.2 ∈ C t then w c else 0) := sum_comm
    _ = ∑ t : Fin k, ∑ c ∈ req.filter (fun c => c.1 ∈ R t ∧ c.2 ∈ C t), w c := by
        refine sum_congr rfl (fun t _ => ?_); rw [sum_filter]
    _ ≤ ∑ _t : Fin k, (1 : ℚ) := sum_le_sum (fun t _ => hrect (R t) (C t) (hall t))
    _ = k := by simp

/-- The row-shaped form: a weighting with total above `k` rules out every `k`-cover. -/
theorem no_cover_of_weight (z : α → β → Prop) (req : Finset (α × β)) (w : α × β → ℚ)
    (hw : ∀ c ∈ req, 0 ≤ w c)
    (hrect : ∀ (R : Finset α) (C : Finset β), (∀ i ∈ R, ∀ j ∈ C, z i j) →
      ∑ c ∈ req.filter (fun c => c.1 ∈ R ∧ c.2 ∈ C), w c ≤ 1)
    (k : ℕ) (hk : (k : ℚ) < ∑ c ∈ req, w c) :
    ¬ ∃ (R : Fin k → Finset α) (C : Fin k → Finset β),
      (∀ t, ∀ i ∈ R t, ∀ j ∈ C t, z i j) ∧ (∀ c ∈ req, ∃ t, c.1 ∈ R t ∧ c.2 ∈ C t) := by
  rintro ⟨R, C, hall, hcov⟩
  have := weight_le_cover z req w hw hrect k R C hall hcov
  linarith

/-- Fooling-set case (weights 0/1): if no all-zero rectangle holds two cells of `F ⊆ req`, a cover
needs at least `F.card` rectangles. -/
theorem fooling_le_cover (z : α → β → Prop) (req F : Finset (α × β)) (hF : F ⊆ req)
    (hfool : ∀ (R : Finset α) (C : Finset β), (∀ i ∈ R, ∀ j ∈ C, z i j) →
      (F.filter (fun c => c.1 ∈ R ∧ c.2 ∈ C)).card ≤ 1)
    (k : ℕ) (R : Fin k → Finset α) (C : Fin k → Finset β)
    (hall : ∀ t, ∀ i ∈ R t, ∀ j ∈ C t, z i j)
    (hcov : ∀ c ∈ req, ∃ t, c.1 ∈ R t ∧ c.2 ∈ C t) :
    F.card ≤ k := by
  classical
  have h := weight_le_cover z F (fun _ => (1 : ℚ)) (fun _ _ => zero_le_one)
    (fun R C h => by
      have := hfool R C h
      simp only [sum_const, nsmul_eq_mul, mul_one]
      exact_mod_cast this)
    k R C hall (fun c hc => hcov c (hF hc))
  simp only [sum_const, nsmul_eq_mul, mul_one] at h
  exact_mod_cast h

end CoverWeight
