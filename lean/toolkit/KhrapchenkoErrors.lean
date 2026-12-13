import Mathlib

/-! # KhrapchenkoErrors: Khrapchenko's bound with errors, charged to the mistaken endpoints (council pnp/2026-12-13-2007, run-2006, Celestia). Created with AI assistance.

Need evidence [R]: pnp hub row c5138f20818f (prove open L2 90p, owner lead-not-equal, og show 2026-12-13 20:08 CET), quoted ASK:
"Extend Khrapchenko to errors on arbitrary disjoint promise classes. Charge lost unit edges to a mistaken endpoint and
the unique flipped coordinate. Apply the checked inequality on the surviving classes and AM-GM."

English: for any classifier `f` on `n` bits and any cost `L` for which Khrapchenko's inequality holds on every pair of
classes `f` separates (`h(A,B)^2 ≤ L·|A|·|B|`, `h` = pairs at Hamming distance one), and for ANY two classes `A`, `B`
with `e` points `f` gets wrong: `4·(h - n·e)^2 ≤ L·(|A| + |B| - e)^2`. Over the hub's `DMFormula` with `L = φ.leaves`
the hypothesis is the hub's accepted rest 4cb5e6bea082; this file assumes it, it proves nothing about formulas.

* `unit_nbrs_le`, `unit_nbrs_le'`: a point has at most `n` points at Hamming distance one in any finset (each is the
  point with one coordinate flipped, `Function.update`), in both argument orders.
* `khrapchenko_errors`: the transfer. Keep the correctly classified points, apply the hypothesis there, charge every lost
  unit edge to its mistaken endpoint (at most `n` per mistaken point: `h - n·e ≤ h'`), AM-GM `4ab ≤ (a + b)^2`.
* BREAK: the charge needs the distance-one filter (without it one mistaken point can lose up to `|B|` edges); no
  disjointness of `A` and `B` is used (a point in both is right in exactly one).
-/

namespace KhrapchenkoErrors

/-- For a fixed point `x`, the points at Hamming distance one from it inside any finset number at most `n`:
each is `x` with one coordinate flipped. -/
theorem unit_nbrs_le {n : ℕ} (x : Fin n → Bool) (T : Finset (Fin n → Bool)) :
    (T.filter fun y => (Finset.univ.filter fun i => x i ≠ y i).card = 1).card ≤ n := by
  classical
  calc (T.filter fun y => (Finset.univ.filter fun i => x i ≠ y i).card = 1).card
      ≤ ((Finset.univ : Finset (Fin n)).image fun i => Function.update x i (!x i)).card := by
        apply Finset.card_le_card
        intro y hy
        rw [Finset.mem_filter] at hy
        obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hy.2
        rw [Finset.mem_image]
        refine ⟨i, Finset.mem_univ _, ?_⟩
        funext j
        by_cases hj : j = i
        · subst hj
          have : j ∈ (Finset.univ.filter fun i => x i ≠ y i) := by rw [hi]; simp
          simp at this
          simp only [Function.update_self]
          cases hx : x j <;> cases hy' : y j <;> simp_all
        · have : j ∉ (Finset.univ.filter fun i => x i ≠ y i) := by rw [hi]; simpa using hj
          simp at this
          rw [Function.update_of_ne hj]
          exact this
    _ ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_image_le
    _ = n := by simp

theorem unit_nbrs_le' {n : ℕ} (y : Fin n → Bool) (T : Finset (Fin n → Bool)) :
    (T.filter fun x => (Finset.univ.filter fun i => x i ≠ y i).card = 1).card ≤ n := by
  have h := unit_nbrs_le y T
  have e : ∀ x : Fin n → Bool, (Finset.univ.filter fun i => x i ≠ y i) = (Finset.univ.filter fun i => y i ≠ x i) := by
    intro x; ext i; simp [ne_comm]
  simpa [e] using h

open Finset in
/-- Khrapchenko with errors: the separating bound for `f` and `L` gives the error bound on any two classes. -/
theorem khrapchenko_errors
    {n : ℕ} (f : (Fin n → Bool) → Bool) (L : ℕ)
    (hrest : ∀ (A B : Finset (Fin n → Bool)), (∀ x ∈ A, f x = true) → (∀ y ∈ B, f y = false) → ((A ×ˢ B).filter fun p => (Finset.univ.filter fun i => p.1 i ≠ p.2 i).card = 1).card ^ 2 ≤ L * A.card * B.card) :
    ∀ (A B : Finset (Fin n → Bool)),
   let e := (A.filter fun x => f x = false).card + (B.filter fun y => f y = true).card
   let h := ((A ×ˢ B).filter fun p => (Finset.univ.filter fun i => p.1 i ≠ p.2 i).card = 1).card
   4 * (h - n * e) ^ 2 ≤ L * (A.card + B.card - e) ^ 2 := by
  classical
  intro A B e h
  set D : (Fin n → Bool) × (Fin n → Bool) → Prop := fun p => (Finset.univ.filter fun i => p.1 i ≠ p.2 i).card = 1 with hD
  set A' := A.filter fun x => f x = true with hA'
  set B' := B.filter fun y => f y = false with hB'
  set Af := A.filter fun x => f x = false with hAf
  set Bt := B.filter fun y => f y = true with hBt
  set P := (A ×ˢ B).filter D with hP
  have hcardA : A'.card + Af.card = A.card := by
    have := Finset.card_filter_add_card_filter_not (s := A) (fun x => f x = true)
    simpa [hA', hAf] using this
  have hcardB : B'.card + Bt.card = B.card := by
    have := Finset.card_filter_add_card_filter_not (s := B) (fun y => f y = false)
    simpa [hB', hBt] using this
  have he : e = Af.card + Bt.card := rfl
  -- the rest on the correctly classified points
  have hk := hrest A' B' (by intro x hx; simp [hA'] at hx; exact hx.2) (by intro y hy; simp [hB'] at hy; exact hy.2)
  set h' := ((A' ×ˢ B').filter fun p => (Finset.univ.filter fun i => p.1 i ≠ p.2 i).card = 1).card with hh'
  -- charge lost edges
  have hsplit : P.card ≤ h' + (P.filter fun p => f p.1 = false).card + (P.filter fun p => f p.2 = true).card := by
    have hsub : P ⊆ ((A' ×ˢ B').filter fun p => (Finset.univ.filter fun i => p.1 i ≠ p.2 i).card = 1)
        ∪ (P.filter fun p => f p.1 = false) ∪ (P.filter fun p => f p.2 = true) := by
      intro p hp
      have hp' := hp
      simp only [hP, Finset.mem_filter, Finset.mem_product] at hp'
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_product, hA', hB']
      cases h1 : f p.1 <;> cases h2 : f p.2 <;> simp_all
    calc P.card ≤ _ := Finset.card_le_card hsub
      _ ≤ _ := Finset.card_union_le _ _
      _ ≤ _ := by have := Finset.card_union_le ((A' ×ˢ B').filter fun p => (Finset.univ.filter fun i => p.1 i ≠ p.2 i).card = 1) (P.filter fun p => f p.1 = false); omega
  have hfib1 : (P.filter fun p => f p.1 = false).card ≤ Af.card * n := by
    rw [Finset.card_eq_sum_card_fiberwise (f := fun p => p.1) (t := Af)]
    · apply Finset.sum_le_card_nsmul
      intro x _
      calc ((P.filter fun p => f p.1 = false).filter fun p => p.1 = x).card
          ≤ ((B.filter fun y => (Finset.univ.filter fun i => x i ≠ y i).card = 1)).card := by
            apply Finset.card_le_card_of_injOn (fun p => p.2)
            · intro p hp
              simp only [Finset.coe_filter, Set.mem_ofPred_eq, hP, Finset.mem_filter, Finset.mem_product] at hp
              simp only [Finset.coe_filter, Set.mem_ofPred_eq]
              obtain ⟨⟨⟨⟨_, hb⟩, hd⟩, _⟩, rfl⟩ := hp
              exact ⟨hb, hd⟩
            · intro p hp q hq hpq
              simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hp hq
              exact Prod.ext (hp.2.trans hq.2.symm) hpq
        _ ≤ n := unit_nbrs_le x B
    · intro p hp
      simp only [Finset.coe_filter, Set.mem_ofPred_eq, hP, Finset.mem_filter, Finset.mem_product] at hp
      simp only [Finset.coe_filter, Set.mem_ofPred_eq, hAf, Finset.mem_filter]
      exact ⟨hp.1.1.1, hp.2⟩
  have hfib2 : (P.filter fun p => f p.2 = true).card ≤ Bt.card * n := by
    rw [Finset.card_eq_sum_card_fiberwise (f := fun p => p.2) (t := Bt)]
    · apply Finset.sum_le_card_nsmul
      intro y _
      calc ((P.filter fun p => f p.2 = true).filter fun p => p.2 = y).card
          ≤ ((A.filter fun x => (Finset.univ.filter fun i => x i ≠ y i).card = 1)).card := by
            apply Finset.card_le_card_of_injOn (fun p => p.1)
            · intro p hp
              simp only [Finset.coe_filter, Set.mem_ofPred_eq, hP, Finset.mem_filter, Finset.mem_product] at hp
              simp only [Finset.coe_filter, Set.mem_ofPred_eq]
              obtain ⟨⟨⟨⟨ha, _⟩, hd⟩, _⟩, rfl⟩ := hp
              exact ⟨ha, hd⟩
            · intro p hp q hq hpq
              simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hp hq
              exact Prod.ext hpq (hp.2.trans hq.2.symm)
        _ ≤ n := unit_nbrs_le' y A
    · intro p hp
      simp only [Finset.coe_filter, Set.mem_ofPred_eq, hP, Finset.mem_filter, Finset.mem_product] at hp
      simp only [Finset.coe_filter, Set.mem_ofPred_eq, hBt, Finset.mem_filter]
      exact ⟨hp.1.1.2, hp.2⟩
  have hhP : h = P.card := rfl
  have hle : h - n * e ≤ h' := by
    rw [he, hhP]
    have : n * (Af.card + Bt.card) = Af.card * n + Bt.card * n := by ring
    omega
  have hsum : A.card + B.card - e = A'.card + B'.card := by rw [he]; omega
  rw [hsum]
  have hsq : (h - n * e) ^ 2 ≤ h' ^ 2 := Nat.pow_le_pow_left hle 2
  have hamgm : 4 * (A'.card * B'.card) ≤ (A'.card + B'.card) ^ 2 := by
    nlinarith [sq_nonneg ((A'.card : ℤ) - B'.card)]
  calc 4 * (h - n * e) ^ 2 ≤ 4 * h' ^ 2 := by omega
    _ ≤ 4 * (L * A'.card * B'.card) := by omega
    _ = L * (4 * (A'.card * B'.card)) := by ring
    _ ≤ L * (A'.card + B'.card) ^ 2 := Nat.mul_le_mul_left _ hamgm

end KhrapchenkoErrors

#print axioms KhrapchenkoErrors.khrapchenko_errors
