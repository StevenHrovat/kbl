import Mathlib

/-!
# LinearDegree: point degrees in a linear family of k-sets (KBL toolkit)

Read from the live pnp rows 110f523f4b10 (`prove open L2 t0 r1 90p`, owner sub-ne-k, parent
fbf5bc460390; ask: "Can 47 seven-sets on 47 cells meet pairwise at most once? ... Try several shorter
orbits and fixed points with a four-regular leave.") and 99a387795601 (`prove open L2 t0 r1 30p`, same
owner and parent; "Exclude 40 linear seven-sets on 43 points."), og show 2026-12-14 19:5x CET, council
pnp/2026-12-14-1950 (run-1949-1214). Both rows use the same linearity hypothesis
`∀ i j, i ≠ j → ((B i).filter fun t => t ∈ B j).card ≤ 1`, copied here byte for byte.

Need: the counts any witness search on these rows starts from. The blocks through a point p meet only
in p, so their k - 1 other points are disjoint: `deg p * (k - 1) ≤ v - 1`. On 47 cells with 47 seven-sets
the degree sum is 47 * 7, so every point lies on exactly 7 blocks, and every point is collinear with
exactly 42 others: the "leave" of every point has exactly 4 points (the row's "four-regular leave").
On 43 points with 40 seven-sets every degree is at most 7 and the degrees sum to 280.

Necessary conditions only: neither row statement is proved or refuted here. Double counting as in
`KBL.RowDegree.sum_deg_eq_sum_card` (README 2-series RowDegree), restated so the file stands alone.
Created with AI assistance.
-/

set_option linter.unusedSectionVars false

namespace KBL.LinearDegree

open Finset

variable {v : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The number of blocks through the point `p`. -/
def deg (B : ι → Finset (Fin v)) (p : Fin v) : ℕ := (univ.filter fun i => p ∈ B i).card

/-- The points other than `p` that share a block with `p`. -/
def nbhd (B : ι → Finset (Fin v)) (p : Fin v) : Finset (Fin v) :=
  (univ.filter fun i => p ∈ B i).biUnion fun i => (B i).erase p

/-- The leave of `p`: the points other than `p` that share no block with `p`. -/
def leave (B : ι → Finset (Fin v)) (p : Fin v) : Finset (Fin v) := (univ.erase p) \ nbhd B p

theorem mem_leave (B : ι → Finset (Fin v)) (p t : Fin v) :
    t ∈ leave B p ↔ t ≠ p ∧ ∀ i, p ∈ B i → t ∉ B i := by
  simp only [leave, nbhd, mem_sdiff, mem_erase, mem_univ, and_true, mem_biUnion, mem_filter,
    true_and, not_exists, not_and]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun i hi ht => h2 i hi h1 ht⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun i hi _ ht => h2 i hi ht⟩

/-- Two blocks through `p` share no other point (the rows' linearity hypothesis). -/
theorem erase_disjoint (B : ι → Finset (Fin v))
    (hlin : ∀ i j, i ≠ j → ((B i).filter fun t => t ∈ B j).card ≤ 1)
    (p : Fin v) {i j : ι} (hi : p ∈ B i) (hj : p ∈ B j) (hij : i ≠ j) :
    Disjoint ((B i).erase p) ((B j).erase p) := by
  rw [Finset.disjoint_left]
  intro t hti htj
  have hp : p ∈ (B i).filter fun t => t ∈ B j := mem_filter.2 ⟨hi, hj⟩
  have ht : t ∈ (B i).filter fun t => t ∈ B j :=
    mem_filter.2 ⟨(mem_erase.1 hti).2, (mem_erase.1 htj).2⟩
  have hne : t ≠ p := (mem_erase.1 hti).1
  have h2 : 1 < ((B i).filter fun t => t ∈ B j).card := one_lt_card.2 ⟨t, ht, p, hp, hne⟩
  have := hlin i j hij
  omega

/-- The neighbourhood of `p` has exactly `deg p * (k - 1)` points. -/
theorem card_nbhd (B : ι → Finset (Fin v)) (k : ℕ) (hk : ∀ i, (B i).card = k)
    (hlin : ∀ i j, i ≠ j → ((B i).filter fun t => t ∈ B j).card ≤ 1) (p : Fin v) :
    (nbhd B p).card = deg B p * (k - 1) := by
  unfold nbhd deg
  rw [card_biUnion]
  · rw [sum_congr rfl (g := fun _ => k - 1)]
    · simp
    · intro i hi
      rw [card_erase_of_mem (mem_filter.1 hi).2, hk]
  · intro i hi j hj hij
    simp only [Finset.mem_coe, mem_filter, mem_univ, true_and] at hi hj
    exact erase_disjoint B hlin p hi hj hij

theorem nbhd_subset (B : ι → Finset (Fin v)) (p : Fin v) : nbhd B p ⊆ univ.erase p := by
  intro t ht
  simp only [nbhd, mem_biUnion, mem_erase] at ht ⊢
  obtain ⟨i, _, hne, _⟩ := ht
  exact ⟨hne, mem_univ _⟩

/-- **The brick.** In a linear family of `k`-sets on `v` points, `deg p * (k - 1) ≤ v - 1`. -/
theorem deg_mul_le (B : ι → Finset (Fin v)) (k : ℕ) (hk : ∀ i, (B i).card = k)
    (hlin : ∀ i j, i ≠ j → ((B i).filter fun t => t ∈ B j).card ≤ 1) (p : Fin v) :
    deg B p * (k - 1) ≤ v - 1 := by
  have h := card_le_card (nbhd_subset B p)
  rw [card_nbhd B k hk hlin, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin] at h
  exact h

/-- The leave of `p` has `v - 1 - deg p * (k - 1)` points. -/
theorem card_leave (B : ι → Finset (Fin v)) (k : ℕ) (hk : ∀ i, (B i).card = k)
    (hlin : ∀ i j, i ≠ j → ((B i).filter fun t => t ∈ B j).card ≤ 1) (p : Fin v) :
    (leave B p).card = v - 1 - deg B p * (k - 1) := by
  unfold leave
  rw [card_sdiff_of_subset (nbhd_subset B p), card_nbhd B k hk hlin, card_erase_of_mem (mem_univ _),
    card_univ, Fintype.card_fin]

/-- Double counting (as `KBL.RowDegree.sum_deg_eq_sum_card`): the degrees sum to the block sizes. -/
theorem sum_deg (B : ι → Finset (Fin v)) :
    ∑ p : Fin v, deg B p = ∑ i : ι, (B i).card := by
  unfold deg
  simp only [card_eq_sum_ones, sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_filter]
  congr 1
  ext p
  simp

/-- Row 110f523f4b10's hypotheses: every point lies on exactly 7 blocks. -/
theorem deg_eq_seven_47 (B : Fin 47 → Finset (Fin 47)) (hk : ∀ i, (B i).card = 7)
    (hlin : ∀ i j, i ≠ j → ((B i).filter fun t => t ∈ B j).card ≤ 1) (p : Fin 47) :
    deg B p = 7 := by
  have hle : ∀ q, deg B q ≤ 7 := fun q => by
    have := deg_mul_le B 7 hk hlin q
    omega
  by_contra hne
  have hlt : deg B p < 7 := lt_of_le_of_ne (hle p) hne
  have hs : ∑ q : Fin 47, deg B q < ∑ _q : Fin 47, 7 :=
    sum_lt_sum (fun q _ => hle q) ⟨p, mem_univ _, hlt⟩
  rw [sum_deg] at hs
  simp [hk] at hs

/-- Row 110f523f4b10's hypotheses: the leave of every point has exactly 4 points ("four-regular leave"). -/
theorem card_leave_47 (B : Fin 47 → Finset (Fin 47)) (hk : ∀ i, (B i).card = 7)
    (hlin : ∀ i j, i ≠ j → ((B i).filter fun t => t ∈ B j).card ≤ 1) (p : Fin 47) :
    (leave B p).card = 4 := by
  rw [card_leave B 7 hk hlin, deg_eq_seven_47 B hk hlin]

/-- The leave relation is symmetric, so the leaves form a simple 4-regular graph on the 47 cells. -/
theorem mem_leave_symm (B : ι → Finset (Fin v)) (p t : Fin v) :
    t ∈ leave B p ↔ p ∈ leave B t := by
  rw [mem_leave, mem_leave]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨Ne.symm h1, fun i ht hp => h2 i hp ht⟩
  · rintro ⟨h1, h2⟩
    exact ⟨Ne.symm h1, fun i hp ht => h2 i ht hp⟩

/-- Row 99a387795601's hypotheses: every degree is at most 7 and the degrees sum to 280. -/
theorem deg_bounds_43 (B : Fin 40 → Finset (Fin 43)) (hk : ∀ i, (B i).card = 7)
    (hlin : ∀ i j, i ≠ j → ((B i).filter fun t => t ∈ B j).card ≤ 1) :
    (∀ p, deg B p ≤ 7) ∧ ∑ p : Fin 43, deg B p = 280 := by
  refine ⟨fun p => ?_, ?_⟩
  · have := deg_mul_le B 7 hk hlin p
    omega
  · rw [sum_deg]
    simp [hk]

end KBL.LinearDegree
