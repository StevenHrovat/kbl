import Mathlib

/-!
# Brick 2mk: Rectangle lemma for linear spaces

Need evidence [R]: pnp hub row `eb2af47d4185` (prove drafted L2 t0 r1 30p, owner
lead-not-equal; og show 2026-12-26 ~17:3x CET), ask: "Rectangle lemma for linear spaces:
if two points share at most one block, every all-ones rectangle of the incidence matrix
has at most one row or at most one column."

Quoted formal statement (data only; theorem statement unchanged):
  ∀ (m n : ℕ) (H : Matrix (Fin m) (Fin n) Bool),
    (∀ p q B C, p ≠ q → H p B = true → H q B = true → H p C = true → H q C = true → B = C) →
    ∀ (P : Finset (Fin m)) (Q : Finset (Fin n)),
      (∀ p ∈ P, ∀ B ∈ Q, H p B = true) → P.card ≤ 1 ∨ Q.card ≤ 1

DMP / PDL IM frame (verbose IM):
- SAY: if no two distinct points lie together in two distinct blocks, then a set of points
  and a set of blocks that are all incident (an all-ones rectangle) cannot both have
  two or more members.
- COUNT: two rows `p ≠ q` from `P` and two columns `B ≠ C` from `Q` give four incidences.
- WHY-LINKS:
  1. [phase 0, 1.0] `1 < P.card` gives distinct `p, q ∈ P`; `1 < Q.card` gives distinct `B, C ∈ Q`.
  2. [phase 0, 1.0] the rectangle hypothesis gives `H p B = H q B = H p C = H q C = true`.
  3. [phase 0, 1.0] the linear-space hypothesis forces `B = C`, contradicting `B ≠ C`.
- TICKS: `rectangle_lemma` (general), `hub_rectangle_lemma` (exact hub shape),
  break tests `break_two_shared_blocks` and `break_hypothesis_needed`.
- BREAK: drop the linear-space hypothesis and the 2×2 all-true matrix is an all-ones
  rectangle with two rows and two columns; a matrix where two points share two blocks
  fails the hypothesis exactly at those two blocks.
- Source: classical linear-space incidence (two points determine at most one line);
  pnp hub row `eb2af47d4185`. Mathlib only; no hub imports. Created with AI assistance.
-/

namespace KBL.LinearSpaceRectangle

/-- Rectangle lemma: under "two distinct points share at most one block", an all-ones
rectangle has at most one row or at most one column. -/
theorem rectangle_lemma {m n : ℕ} (H : Matrix (Fin m) (Fin n) Bool)
    (hlin : ∀ p q B C, p ≠ q → H p B = true → H q B = true → H p C = true → H q C = true → B = C)
    (P : Finset (Fin m)) (Q : Finset (Fin n))
    (hrect : ∀ p ∈ P, ∀ B ∈ Q, H p B = true) :
    P.card ≤ 1 ∨ Q.card ≤ 1 := by
  by_contra h
  push Not at h
  obtain ⟨hP, hQ⟩ := h
  obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.mp hP
  obtain ⟨B, hB, C, hC, hBC⟩ := Finset.one_lt_card.mp hQ
  exact hBC (hlin p q B C hpq (hrect p hp B hB) (hrect q hq B hB) (hrect p hp C hC) (hrect q hq C hC))

/-- Exact hub shape of row `eb2af47d4185`. -/
theorem hub_rectangle_lemma :
    ∀ (m n : ℕ) (H : Matrix (Fin m) (Fin n) Bool),
      (∀ p q B C, p ≠ q → H p B = true → H q B = true → H p C = true → H q C = true → B = C) →
      ∀ (P : Finset (Fin m)) (Q : Finset (Fin n)),
        (∀ p ∈ P, ∀ B ∈ Q, H p B = true) → P.card ≤ 1 ∨ Q.card ≤ 1 :=
  fun _ _ H hlin P Q hrect => rectangle_lemma H hlin P Q hrect

/-- The 2×2 all-true incidence matrix. -/
def allTrue : Matrix (Fin 2) (Fin 2) Bool := fun _ _ => true

/-- Break: the two points of `allTrue` share both blocks, so the hypothesis fails. -/
theorem break_two_shared_blocks :
    ¬ (∀ p q B C : Fin 2, p ≠ q → allTrue p B = true → allTrue q B = true →
        allTrue p C = true → allTrue q C = true → B = C) := by
  intro h
  have := h 0 1 0 1 (by decide) rfl rfl rfl rfl
  exact absurd this (by decide)

/-- Break: without the hypothesis, `allTrue` has an all-ones rectangle with two rows
and two columns. -/
theorem break_hypothesis_needed :
    (∀ p ∈ (Finset.univ : Finset (Fin 2)), ∀ B ∈ (Finset.univ : Finset (Fin 2)), allTrue p B = true) ∧
    ¬ ((Finset.univ : Finset (Fin 2)).card ≤ 1 ∨ (Finset.univ : Finset (Fin 2)).card ≤ 1) := by
  refine ⟨fun _ _ _ _ => rfl, ?_⟩
  decide

end KBL.LinearSpaceRectangle
