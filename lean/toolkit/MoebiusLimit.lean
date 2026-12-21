import Mathlib

/-! # MoebiusLimit: the "lim d G" predicate of the subset-table family (kbl lean/toolkit)

Created with AI assistance. Council hunt/2026-12-21-0152 (lock hunt-2026-12-21-0152, Celestia executor, no worker ask).
Need evidence [R]: pnp rows 6bf6621de2cb (depth 7) and e287166fbe8a (depth 6), subset-table / powers-of-two
divisibility mod 3 cut (og show 2026-12-21 01:5x CET). Their statements bind
"let lim:=fun (d:ℕ)(G:N→ℤ)=>∀s:N,d<s.card→(∑t∈s.powerset,(-1:ℤ)^t.card*G t)=0" with N := Finset (Fin n).
Council hunter/MAP.md (hunt/2026-12-21-0035) names the open step: "a brick for lim d G (vanishing Moebius sums
above degree d) would be the first piece any of this family needs".

English: lim d G says the Moebius transform of the table G vanishes on every set of more than d elements,
i.e. G has degree at most d as a set function. This file proves it is a linear subspace condition, monotone in
d, holds for constants at d = 0, and (the inversion direction) holds for every zeta sum t ↦ ∑_{u ⊆ t} c u
whose coefficients c vanish above d (lim_zeta).
BREAK: the converse (every lim d G table is such a zeta sum) is Moebius inversion in the other direction and is
NOT proved here; nothing about the rows' ZMod 3 Walsh hypotheses is proved here. No row is closed by this file.
-/

namespace KBL.MoebiusLimit

open Finset

variable {α : Type*} [DecidableEq α]

/-- The rows' predicate, over any finite-set index type: Moebius sums vanish above degree d. -/
def lim (d : ℕ) (G : Finset α → ℤ) : Prop :=
  ∀ s : Finset α, d < s.card → (∑ t ∈ s.powerset, (-1 : ℤ) ^ t.card * G t) = 0

theorem lim_zero (d : ℕ) : lim d (fun _ : Finset α => (0 : ℤ)) := by
  intro s _; simp

theorem lim_mono {d e : ℕ} (h : d ≤ e) {G : Finset α → ℤ} (hG : lim d G) : lim e G :=
  fun s hs => hG s (lt_of_le_of_lt h hs)

theorem lim_add {d : ℕ} {G H : Finset α → ℤ} (hG : lim d G) (hH : lim d H) :
    lim d (fun t => G t + H t) := by
  intro s hs
  simp only [mul_add, sum_add_distrib, hG s hs, hH s hs, add_zero]

theorem lim_smul {d : ℕ} (c : ℤ) {G : Finset α → ℤ} (hG : lim d G) : lim d (fun t => c * G t) := by
  intro s hs
  have : (∑ t ∈ s.powerset, (-1 : ℤ) ^ t.card * (c * G t)) =
      c * ∑ t ∈ s.powerset, (-1 : ℤ) ^ t.card * G t := by
    rw [mul_sum]; refine sum_congr rfl fun t _ => by ring
  rw [this, hG s hs, mul_zero]

theorem lim_neg {d : ℕ} {G : Finset α → ℤ} (hG : lim d G) : lim d (fun t => - G t) := by
  have := lim_smul (-1) hG
  intro s hs; have h := this s hs; simpa using h

theorem lim_sub {d : ℕ} {G H : Finset α → ℤ} (hG : lim d G) (hH : lim d H) :
    lim d (fun t => G t - H t) := by
  have := lim_add hG (lim_neg hH)
  intro s hs; have h := this s hs; simpa [sub_eq_add_neg] using h

theorem lim_max_left {d e : ℕ} {G : Finset α → ℤ} (hG : lim d G) : lim (max d e) G :=
  lim_mono (le_max_left d e) hG

/-- Constants have degree 0: the alternating sum over the powerset of a nonempty set is 0. -/
theorem lim_const (c : ℤ) : lim 0 (fun _ : Finset α => c) := by
  intro s hs
  have hne : s ≠ ∅ := by
    intro h; subst h; simp at hs
  rw [← sum_mul, sum_powerset_neg_one_pow_card, if_neg hne, zero_mul]

/-- Alternating sum over the sets between u and s: it is 0 unless u = s. -/
theorem sum_between (u s : Finset α) (hu : u ⊆ s) (hne : u ≠ s) :
    (∑ t ∈ s.powerset.filter (fun t => u ⊆ t), (-1 : ℤ) ^ t.card) = 0 := by
  have himg : s.powerset.filter (fun t => u ⊆ t) = (s \ u).powerset.image (fun w => u ∪ w) := by
    ext t
    simp only [mem_filter, mem_powerset, mem_image]
    constructor
    · rintro ⟨hts, hut⟩
      refine ⟨t \ u, sdiff_subset_sdiff hts le_rfl, ?_⟩
      exact union_sdiff_of_subset hut
    · rintro ⟨w, hw, rfl⟩
      exact ⟨union_subset hu (hw.trans sdiff_subset), subset_union_left⟩
  have hinj : Set.InjOn (fun w => u ∪ w) ((s \ u).powerset : Set (Finset α)) := by
    intro w₁ h₁ w₂ h₂ heq
    have d₁ : Disjoint u w₁ := disjoint_of_subset_right (mem_powerset.mp h₁) disjoint_sdiff
    have d₂ : Disjoint u w₂ := disjoint_of_subset_right (mem_powerset.mp h₂) disjoint_sdiff
    have := congrArg (fun x => x \ u) heq
    simpa [union_sdiff_left, sdiff_eq_self_of_disjoint d₁.symm,
      sdiff_eq_self_of_disjoint d₂.symm] using this
  rw [himg, sum_image hinj]
  have hcard : ∀ w ∈ (s \ u).powerset, (-1 : ℤ) ^ (u ∪ w).card = (-1) ^ u.card * (-1) ^ w.card := by
    intro w hw
    have dj : Disjoint u w := disjoint_of_subset_right (mem_powerset.mp hw) disjoint_sdiff
    rw [card_union_of_disjoint dj, pow_add]
  rw [sum_congr rfl hcard, ← mul_sum, sum_powerset_neg_one_pow_card]
  have : s \ u ≠ ∅ := by
    intro h
    apply hne
    exact le_antisymm hu (sdiff_eq_empty_iff_subset.mp h)
  rw [if_neg this, mul_zero]

/-- Inversion direction: a zeta sum of coefficients vanishing above d satisfies lim d. -/
theorem lim_zeta (d : ℕ) (c : Finset α → ℤ) (hc : ∀ u : Finset α, d < u.card → c u = 0) :
    lim d (fun t => ∑ u ∈ t.powerset, c u) := by
  intro s hs
  have swap : (∑ t ∈ s.powerset, (-1 : ℤ) ^ t.card * ∑ u ∈ t.powerset, c u) =
      ∑ u ∈ s.powerset, c u * ∑ t ∈ s.powerset.filter (fun t => u ⊆ t), (-1 : ℤ) ^ t.card := by
    simp_rw [mul_sum]
    rw [sum_comm' (t' := s.powerset) (s' := fun u => s.powerset.filter (fun t => u ⊆ t))]
    · refine sum_congr rfl fun u _ => sum_congr rfl fun t _ => by ring
    · intro t u
      simp only [mem_powerset, mem_filter]
      constructor
      · rintro ⟨hts, hut⟩; exact ⟨⟨hts, hut⟩, hut.trans hts⟩
      · rintro ⟨⟨hts, hut⟩, _⟩; exact ⟨hts, hut⟩
  rw [swap]
  refine sum_eq_zero fun u hu => ?_
  by_cases hus : u = s
  · subst hus; rw [hc u hs, zero_mul]
  · rw [sum_between u s (mem_powerset.mp hu) hus, mul_zero]

/-- The rows' own shape: over Finset (Fin n), the predicate as written in 6bf6621de2cb unfolds to lim. -/
theorem row_lim_iff (n d : ℕ) (G : Finset (Fin n) → ℤ) :
    (∀ s : Finset (Fin n), d < s.card → (∑ t ∈ s.powerset, (-1 : ℤ) ^ t.card * G t) = 0) ↔ lim d G :=
  Iff.rfl

end KBL.MoebiusLimit
