import Mathlib.Data.Finset.Powerset
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic

/-!
# KBL Toolkit Brick 2md: the ZMod 3 Walsh filter grouped by intersection with T

Next open step named in brick 2mb (MoebiusInversionConverse.lean, hunt/2026-12-26-1333):
"the ZMod 3 Walsh filter on the degree-bounded zeta expansion", for the hub pnp
subset-table family (6bf6621de2cb, e287166fbe8a, c9bc1bc82f68).

The row 6bf6621de2cb defines (quoted from its formal statement, data only):
  let W:=fun s:N=>∑t:N,(-1:ZMod 3)^(s ∩ t).card*f t; let M:=Finset.univ.filter (fun s=>W s≠0)
and carries the clause
  ∀R⊆T,(∑s∈M.filter (fun s=>s ∩ T=R),W s)=(2:ZMod 3)^(n-T.card)*(-1)^R.card*f T
under (∀t:N,t.card<T.card→f t=0).

This brick proves that clause in general: for any f, any T, and any R ⊆ T,
  ∑ s ∈ M.filter (s ∩ T = R), W s = 2^(n - |T|) * ∑ t ⊆ T, (-1)^|R ∩ t| * f t,
and, when f vanishes below |T|, the right side is 2^(n - |T|) * (-1)^|R| * f T.
Break test: without the vanishing hypothesis the clause fails (T = univ on Fin 1, f = 1).

Mathlib only; no hub imports. Created with AI assistance.
-/

namespace KBL.ZMod3WalshFilter

open Finset

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The row's Walsh transform W s = ∑ t, (-1)^|s ∩ t| * f t over ZMod 3. -/
def W (f : Finset α → ZMod 3) (s : Finset α) : ZMod 3 :=
  ∑ t : Finset α, (-1 : ZMod 3) ^ (s ∩ t).card * f t

/-- The row's support M = {s | W s ≠ 0}. -/
def M (f : Finset α → ZMod 3) : Finset (Finset α) :=
  Finset.univ.filter (fun s => W f s ≠ 0)

omit [Fintype α] in
theorem split_eq (T s : Finset α) : (s ∩ T) ∪ (s \ T) = s := by
  ext x; simp only [mem_union, mem_inter, mem_sdiff]; tauto

/-- Sum over all finsets = sum over the part inside T and the part outside T. -/
theorem sum_split (T : Finset α) (F : Finset α → ZMod 3) :
    ∑ s : Finset α, F s = ∑ R ∈ T.powerset, ∑ U ∈ Tᶜ.powerset, F (R ∪ U) := by
  rw [← Finset.sum_product']
  refine Finset.sum_bij'
    (fun s _ => (s ∩ T, s \ T)) (fun p _ => p.1 ∪ p.2) ?_ ?_ ?_ ?_ ?_
  · intro s _
    simp only [Finset.mem_product, Finset.mem_powerset]
    refine ⟨Finset.inter_subset_right, ?_⟩
    intro x hx
    exact Finset.mem_compl.mpr (Finset.mem_sdiff.mp hx).2
  · intro p _; exact Finset.mem_univ _
  · intro s _; exact split_eq T s
  · intro p hp
    simp only [Finset.mem_product, Finset.mem_powerset] at hp
    have h1 : (p.1 ∪ p.2) ∩ T = p.1 := by
      ext x
      simp only [mem_inter, mem_union]
      constructor
      · rintro ⟨h | h, hx⟩
        · exact h
        · exact absurd hx (Finset.mem_compl.mp (hp.2 h))
      · intro h; exact ⟨Or.inl h, hp.1 h⟩
    have h2 : (p.1 ∪ p.2) \ T = p.2 := by
      ext x
      simp only [mem_sdiff, mem_union]
      constructor
      · rintro ⟨h | h, hx⟩
        · exact absurd (hp.1 h) hx
        · exact h
      · intro h; exact ⟨Or.inr h, fun hx => (Finset.mem_compl.mp (hp.2 h)) hx⟩
    rw [h1, h2]
  · intro s _; rw [split_eq T s]

/-- The outside-part character sum: 2^|Tᶜ| if t meets Tᶜ nowhere, else 0. -/
theorem outside_sum (T t : Finset α) :
    ∑ U ∈ Tᶜ.powerset, (-1 : ZMod 3) ^ (U ∩ t).card =
      if t ⊆ T then (2 : ZMod 3) ^ (Tᶜ.card) else 0 := by
  have key : ∑ U ∈ Tᶜ.powerset, (-1 : ZMod 3) ^ (U ∩ t).card =
      ∑ U ∈ Tᶜ.powerset, ∏ y ∈ U, (if y ∈ t then (-1 : ZMod 3) else 1) := by
    refine Finset.sum_congr rfl fun U _ => ?_
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const, one_pow, mul_one]
    congr 2
  rw [key]
  rw [show (∑ U ∈ Tᶜ.powerset, ∏ y ∈ U, (if y ∈ t then (-1 : ZMod 3) else 1)) =
      ∏ y ∈ Tᶜ, (1 + (if y ∈ t then (-1 : ZMod 3) else 1)) from
      Eq.symm (Finset.prod_one_add (s := Tᶜ) (f := fun y => if y ∈ t then (-1 : ZMod 3) else 1))]
  have hfac : ∀ y ∈ Tᶜ, (1 + (if y ∈ t then (-1 : ZMod 3) else 1)) = if y ∈ t then 0 else 2 := by
    intro y _
    split_ifs <;> ring
  rw [Finset.prod_congr rfl hfac]
  by_cases ht : t ⊆ T
  · rw [ite_eq_left ht]
    refine Finset.prod_eq_pow_card ?_
    intro y hy
    have : y ∉ t := fun h => (Finset.mem_compl.mp hy) (ht h)
    rw [ite_eq_right this]
  · rw [ite_eq_right ht]
    obtain ⟨y, hy⟩ := Finset.not_subset.mp ht
    refine Finset.prod_eq_zero (i := y) ?_ ?_
    · exact Finset.mem_compl.mpr hy.2
    · rw [ite_eq_left hy.1]



/-- Intersection of a union with `t`, when the second part is outside `T` and the first inside. -/
theorem union_inter_card (T R U t : Finset α) (hR : R ⊆ T) (hU : U ⊆ Tᶜ) :
    ((R ∪ U) ∩ t).card = (R ∩ t).card + (U ∩ t).card := by
  have hd : Disjoint (R ∩ t) (U ∩ t) := by
    rw [Finset.disjoint_left]
    intro x hx hy
    have hxT : x ∈ T := hR (Finset.mem_inter.mp hx).1
    have hxC : x ∈ Tᶜ := hU (Finset.mem_inter.mp hy).1
    exact (Finset.mem_compl.mp hxC) hxT
  rw [Finset.union_inter_distrib_right, Finset.card_union_of_disjoint hd]

/-- Grouping the Walsh transform by the part of `s` inside `T`, over all `s`. -/
theorem sum_fibre_all (f : Finset α → ZMod 3) (T R : Finset α) (hR : R ⊆ T) :
    ∑ s ∈ Finset.univ.filter (fun s => s ∩ T = R), W f s =
      (2 : ZMod 3) ^ Tᶜ.card * ∑ t ∈ T.powerset, (-1 : ZMod 3) ^ (R ∩ t).card * f t := by
  have hfib : ∑ s ∈ Finset.univ.filter (fun s => s ∩ T = R), W f s =
      ∑ U ∈ Tᶜ.powerset, W f (R ∪ U) := by
    refine Finset.sum_bij' (fun s _ => s \ T) (fun U _ => R ∪ U) ?_ ?_ ?_ ?_ ?_
    · intro s _
      simp only [Finset.mem_powerset]
      intro x hx
      exact Finset.mem_compl.mpr (Finset.mem_sdiff.mp hx).2
    · intro U hU
      simp only [Finset.mem_powerset] at hU
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      ext x
      simp only [mem_inter, mem_union]
      constructor
      · rintro ⟨h | h, hx⟩
        · exact h
        · exact absurd hx (Finset.mem_compl.mp (hU h))
      · intro h; exact ⟨Or.inl h, hR h⟩
    · intro s hs
      simp only [Finset.mem_filter] at hs
      rw [← hs.2]
      exact split_eq T s
    · intro U hU
      simp only [Finset.mem_powerset] at hU
      ext x
      simp only [mem_sdiff, mem_union]
      constructor
      · rintro ⟨h | h, hx⟩
        · exact absurd (hR h) hx
        · exact h
      · intro h; exact ⟨Or.inr h, fun hx => (Finset.mem_compl.mp (hU h)) hx⟩
    · intro s hs
      simp only [Finset.mem_filter] at hs
      rw [← hs.2, split_eq T s]
  rw [hfib]
  simp only [W]
  rw [Finset.sum_comm]
  have step : ∀ t : Finset α,
      ∑ U ∈ Tᶜ.powerset, (-1 : ZMod 3) ^ ((R ∪ U) ∩ t).card * f t =
        (if t ⊆ T then (2 : ZMod 3) ^ Tᶜ.card else 0) * ((-1 : ZMod 3) ^ (R ∩ t).card * f t) := by
    intro t
    have : ∀ U ∈ Tᶜ.powerset, (-1 : ZMod 3) ^ ((R ∪ U) ∩ t).card * f t =
        ((-1 : ZMod 3) ^ (R ∩ t).card * f t) * (-1 : ZMod 3) ^ (U ∩ t).card := by
      intro U hU
      rw [union_inter_card T R U t hR (Finset.mem_powerset.mp hU), pow_add]
      ring
    rw [Finset.sum_congr rfl this, ← Finset.mul_sum, outside_sum, mul_comm]
  rw [Finset.sum_congr rfl (fun t _ => step t)]
  rw [Finset.mul_sum]
  symm
  rw [← Finset.sum_subset (Finset.subset_univ T.powerset) ?_]
  · refine Finset.sum_congr rfl fun t ht => ?_
    rw [ite_eq_left (Finset.mem_powerset.mp ht)]
  · intro t _ ht
    have : ¬ t ⊆ T := fun h => ht (Finset.mem_powerset.mpr h)
    rw [ite_eq_right this, zero_mul]

/-- Restricting to the support `M` does not change the grouped sum. -/
theorem sum_fibre_M (f : Finset α → ZMod 3) (T R : Finset α) :
    ∑ s ∈ (M f).filter (fun s => s ∩ T = R), W f s =
      ∑ s ∈ Finset.univ.filter (fun s => s ∩ T = R), W f s := by
  have hset : (M f).filter (fun s => s ∩ T = R) =
      (Finset.univ.filter (fun s => s ∩ T = R)).filter (fun s => W f s ≠ 0) := by
    ext s
    simp only [M, Finset.mem_filter, Finset.mem_univ, true_and]
    tauto
  rw [hset]
  have h := Finset.sum_filter_add_sum_filter_not
    (Finset.univ.filter (fun s => s ∩ T = R)) (fun s => W f s ≠ 0) (W f)
  have hz : ∑ s ∈ (Finset.univ.filter (fun s => s ∩ T = R)).filter (fun s => ¬ W f s ≠ 0), W f s = 0 := by
    refine Finset.sum_eq_zero fun s hs => ?_
    simp only [Finset.mem_filter, not_not] at hs
    exact hs.2
  rw [hz, add_zero] at h
  exact h

/-- The row's grouped Walsh clause, general form. -/
theorem walsh_group (f : Finset α → ZMod 3) (T R : Finset α) (hR : R ⊆ T) :
    ∑ s ∈ (M f).filter (fun s => s ∩ T = R), W f s =
      (2 : ZMod 3) ^ (Fintype.card α - T.card) *
        ∑ t ∈ T.powerset, (-1 : ZMod 3) ^ (R ∩ t).card * f t := by
  rw [sum_fibre_M, sum_fibre_all f T R hR, Finset.card_compl]

/-- If `f` vanishes below `|T|`, the inner sum collapses to the `t = T` term. -/
theorem inner_sum_of_vanish (f : Finset α → ZMod 3) (T R : Finset α) (hR : R ⊆ T)
    (hv : ∀ t : Finset α, t.card < T.card → f t = 0) :
    ∑ t ∈ T.powerset, (-1 : ZMod 3) ^ (R ∩ t).card * f t = (-1 : ZMod 3) ^ R.card * f T := by
  rw [Finset.sum_eq_single T]
  · rw [Finset.inter_eq_left.mpr hR]
  · intro t ht hne
    have hsub : t ⊆ T := Finset.mem_powerset.mp ht
    have hlt : t.card < T.card := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩)
    rw [hv t hlt, mul_zero]
  · intro h; exact absurd (Finset.mem_powerset.mpr (Finset.Subset.refl T)) h

/-- The row's clause: `∀ R ⊆ T, ∑ s ∈ M.filter (s ∩ T = R), W s = 2^(n - |T|) * (-1)^|R| * f T`. -/
theorem walsh_group_of_vanish (f : Finset α → ZMod 3) (T R : Finset α) (hR : R ⊆ T)
    (hv : ∀ t : Finset α, t.card < T.card → f t = 0) :
    ∑ s ∈ (M f).filter (fun s => s ∩ T = R), W f s =
      (2 : ZMod 3) ^ (Fintype.card α - T.card) * (-1 : ZMod 3) ^ R.card * f T := by
  rw [walsh_group f T R hR, inner_sum_of_vanish f T R hR hv, mul_assoc]

/-- Break test: without the vanishing hypothesis the clause fails. On `Fin 1`, `f = 1`,
`T = univ`, `R = ∅`: the grouped sum is `0` while the claimed right side is `1`. -/
theorem break_vanish_needed :
    ∃ (f : Finset (Fin 1) → ZMod 3) (T R : Finset (Fin 1)), R ⊆ T ∧
      ∑ s ∈ (M f).filter (fun s => s ∩ T = R), W f s ≠
        (2 : ZMod 3) ^ (Fintype.card (Fin 1) - T.card) * (-1 : ZMod 3) ^ R.card * f T := by
  refine ⟨fun _ => 1, Finset.univ, ∅, Finset.empty_subset _, ?_⟩
  decide

#print axioms walsh_group
#print axioms walsh_group_of_vanish
#print axioms break_vanish_needed

end KBL.ZMod3WalshFilter


