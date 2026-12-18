import Mathlib

/-!
Affine subspace intersection bounds for the 3-block cubic D on (Fin 9 → ZMod 2).
Targets pnp hub row 3216cd33a4c5 (piece 1 of 4 of certified cut 54d97bbae563).

Proof architecture (pure cardinality + product decomposition, zero case-explosion):
- Decompose V = (Fin 9 → ZMod 2) into 3 blocks B3 = (Fin 3 → ZMod 2) via p0, p1, p2.
- For any affine subspace s of V and any additive map f : V →+ β, every nonempty fiber
  has equal cardinality, so s.card = (s.image f).card * fiber_card, and (s.image f).card
  divides Fintype.card β (Lagrange on the direction subgroup).
- By block-swap symmetry (swap01, swap12), reduce to r0 ≤ r1 ≤ r2 ∈ {1, 2, 4, 8}
  with s.card ≤ r0 * r1 * r2.
- Combine pointwise inclusion-exclusion on A, B, C with exact product decomposition
  whenever s.card = r0 * r1 * r2 or s.card = r01 * r2.
-/

namespace AffineCubic3216

open Finset

abbrev B3 := Fin 3 → ZMod 2
abbrev V9 := Fin 9 → ZMod 2

def one3 : B3 := fun _ => 1

def p0 : V9 →+ B3 where
  toFun x i := x ⟨i.1, by omega⟩
  map_zero' := rfl
  map_add' _ _ := rfl

def p1 : V9 →+ B3 where
  toFun x i := x ⟨i.1 + 3, by omega⟩
  map_zero' := rfl
  map_add' _ _ := rfl

def p2 : V9 →+ B3 where
  toFun x i := x ⟨i.1 + 6, by omega⟩
  map_zero' := rfl
  map_add' _ _ := rfl

def p01 : V9 →+ B3 × B3 where
  toFun x := (p0 x, p1 x)
  map_zero' := rfl
  map_add' _ _ := rfl

def p02 : V9 →+ B3 × B3 where
  toFun x := (p0 x, p2 x)
  map_zero' := rfl
  map_add' _ _ := rfl

@[simp] lemma p01_apply (x : V9) : p01 x = (p0 x, p1 x) := rfl
@[simp] lemma p02_apply (x : V9) : p02 x = (p0 x, p2 x) := rfl

def split3 (x : V9) : B3 × B3 × B3 := (p0 x, p1 x, p2 x)

def join3 (t : B3 × B3 × B3) : V9 := fun i =>
  if h0 : i.1 < 3 then t.1 ⟨i.1, h0⟩
  else if h1 : i.1 < 6 then t.2.1 ⟨i.1 - 3, by omega⟩
  else t.2.2 ⟨i.1 - 6, by omega⟩

lemma split3_join3 (t : B3 × B3 × B3) : split3 (join3 t) = t := by
  rcases t with ⟨a, b, c⟩
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · ext i; simp [split3, join3, p0]
  · ext i
    have h1 : ¬ (i.1 + 3 < 3) := by omega
    have h2 : i.1 + 3 < 6 := by omega
    simp [split3, join3, p1, h2]
  · ext i
    have h1 : ¬ (i.1 + 6 < 3) := by omega
    have h2 : ¬ (i.1 + 6 < 6) := by omega
    simp [split3, join3, p2, h1]

lemma join3_split3 (x : V9) : join3 (split3 x) = x := by
  ext i
  by_cases h0 : i.1 < 3
  · simp [join3, split3, p0, h0]
  · by_cases h1 : i.1 < 6
    · simp only [join3, split3, p1, h0, h1, dite_false, dite_true]
      exact congrArg x (Fin.ext (by dsimp; omega))
    · simp only [join3, split3, p2, h0, h1, dite_false]
      exact congrArg x (Fin.ext (by dsimp; omega))

lemma split3_injective : Function.Injective split3 :=
  Function.LeftInverse.injective join3_split3

def isAff {α : Type*} [AddCommGroup α] (s : Finset α) : Prop :=
  s.Nonempty ∧ ∀ x ∈ s, ∀ y ∈ s, ∀ z ∈ s, x + y + z ∈ s

lemma zmod2_add_self (a : ZMod 2) : a + a = 0 := by fin_cases a <;> decide

lemma v9_add_self (x : V9) : x + x = 0 := by ext i; exact zmod2_add_self (x i)
lemma b3_add_self (x : B3) : x + x = 0 := by ext i; exact zmod2_add_self (x i)
lemma b3x_add_self (x : B3 × B3) : x + x = 0 := Prod.ext (b3_add_self x.1) (b3_add_self x.2)

lemma isAff_image {α β : Type*} [AddCommGroup α] [AddCommGroup β] [DecidableEq β]
    (f : α →+ β) {s : Finset α} (hs : isAff s) : isAff (s.image f) := by
  refine ⟨hs.1.image f, ?_⟩
  intro a ha b hb c hc
  rcases mem_image.mp ha with ⟨x, hx, rfl⟩
  rcases mem_image.mp hb with ⟨y, hy, rfl⟩
  rcases mem_image.mp hc with ⟨z, hz, rfl⟩
  exact mem_image.mpr ⟨x + y + z, hs.2 x hx y hy z hz, by simp [map_add]⟩

lemma aff_card_dvd {α : Type*} [AddCommGroup α] [Fintype α] [DecidableEq α]
    (h2 : ∀ x : α, x + x = 0) {s : Finset α} (hs : isAff s) : s.card ∣ Fintype.card α := by
  rcases hs.1 with ⟨x0, hx0⟩
  let W : AddSubgroup α := {
    carrier := {w | w + x0 ∈ s}
    zero_mem' := by simp [hx0]
    add_mem' := by
      intro a b ha hb
      change (a + b) + x0 ∈ s
      have h := hs.2 (a + x0) ha (b + x0) hb x0 hx0
      have heq : (a + x0) + (b + x0) + x0 = (a + b) + x0 := by
        calc (a + x0) + (b + x0) + x0 = (a + b) + (x0 + x0) + x0 := by abel
        _ = (a + b) + 0 + x0 := by rw [h2 x0]
        _ = (a + b) + x0 := by abel
      rwa [heq] at h
    neg_mem' := by
      intro a ha
      have hneg : -a = a := neg_eq_iff_add_eq_zero.mpr (h2 a)
      change (-a) + x0 ∈ s
      rwa [hneg]
  }
  letI : DecidablePred (· ∈ W) := fun w => inferInstanceAs (Decidable (w + x0 ∈ s))
  have hcard : Fintype.card W = s.card := by
    rw [Fintype.card_of_subtype (s.image (fun x => x + x0))]
    · rw [Finset.card_image_of_injective]
      intro a b hab
      have := congrArg (· + x0) hab
      simpa [add_assoc, h2 x0] using this
    · intro w
      simp only [mem_image, AddSubgroup.mem_mk, AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk,
        Set.mem_ofPred_eq, W]
      constructor
      · rintro ⟨x, hx, rfl⟩
        simpa [add_assoc, h2 x0] using hx
      · intro hw
        exact ⟨w + x0, hw, by simp [add_assoc, h2 x0]⟩
  rw [← hcard]
  have h := AddSubgroup.index_mul_card W
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at h
  exact ⟨W.index, by rw [mul_comm]; exact h.symm⟩

lemma aff_fiber_card_eq {α β : Type*} [AddCommGroup α] [AddCommGroup β]
    [DecidableEq α] [DecidableEq β]
    (h2 : ∀ x : α, x + x = 0) (f : α →+ β) {s : Finset α} (hs : isAff s)
    {y1 y2 : β} (hy1 : y1 ∈ s.image f) (hy2 : y2 ∈ s.image f) :
    (s.filter (fun x => f x = y1)).card = (s.filter (fun x => f x = y2)).card := by
  rcases mem_image.mp hy1 with ⟨x1, hx1, rfl⟩
  rcases mem_image.mp hy2 with ⟨x2, hx2, rfl⟩
  refine Finset.card_bij (fun x _ => x + x1 + x2) ?_ ?_ ?_
  · intro x hx
    rw [mem_filter] at hx ⊢
    refine ⟨hs.2 x hx.1 x1 hx1 x2 hx2, ?_⟩
    rw [map_add, map_add, hx.2]
    have hxx : f x1 + f x1 = 0 := by rw [← map_add, h2 x1, map_zero]
    rw [hxx, zero_add]
  · intro a _ b _ hab
    have h1 := congrArg (fun t => t + x2 + x1) hab
    have simp1 : ∀ t : α, t + x1 + x2 + x2 + x1 = t := fun t => by
      calc t + x1 + x2 + x2 + x1 = t + x1 + (x2 + x2) + x1 := by abel
      _ = t + x1 + 0 + x1 := by rw [h2 x2]
      _ = t + (x1 + x1) := by abel
      _ = t + 0 := by rw [h2 x1]
      _ = t := add_zero t
    simpa [simp1] using h1
  · intro b hb
    rw [mem_filter] at hb
    refine ⟨b + x2 + x1, ?_, ?_⟩
    · rw [mem_filter]
      refine ⟨hs.2 b hb.1 x2 hx2 x1 hx1, ?_⟩
      rw [map_add, map_add, hb.2]
      have hxx : f x2 + f x2 = 0 := by rw [← map_add, h2 x2, map_zero]
      rw [hxx, zero_add]
    · calc b + x2 + x1 + x1 + x2 = b + x2 + (x1 + x1) + x2 := by abel
      _ = b + x2 + 0 + x2 := by rw [h2 x1]
      _ = b + (x2 + x2) := by abel
      _ = b + 0 := by rw [h2 x2]
      _ = b := add_zero b

lemma aff_card_eq_image_mul_fiber {α β : Type*} [AddCommGroup α] [AddCommGroup β]
    [DecidableEq α] [DecidableEq β]
    (h2 : ∀ x : α, x + x = 0) (f : α →+ β) {s : Finset α} (hs : isAff s)
    {y : β} (hy : y ∈ s.image f) :
    s.card = (s.image f).card * (s.filter (fun x => f x = y)).card := by
  have hpart : s.card = ∑ z ∈ s.image f, (s.filter (fun x => f x = z)).card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext x
      simp only [mem_biUnion, mem_image, mem_filter]
      constructor
      · intro hx; exact ⟨f x, ⟨x, hx, rfl⟩, hx, rfl⟩
      · rintro ⟨_, _, hx, _⟩; exact hx
    · intro z1 _ z2 _ hne
      simp only [Function.onFun, Finset.disjoint_left]
      intro x hx1 hx2
      rw [mem_filter] at hx1 hx2
      exact hne (hx1.2.symm.trans hx2.2)
  rw [hpart]
  have hconst : ∀ z ∈ s.image f, (s.filter (fun x => f x = z)).card =
      (s.filter (fun x => f x = y)).card :=
    fun z hz => aff_fiber_card_eq h2 f hs hz hy
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul]

lemma card_b3 : Fintype.card B3 = 8 := by decide

lemma aff_b3_card_cases {t : Finset B3} (ht : isAff t) :
    t.card = 1 ∨ t.card = 2 ∨ t.card = 4 ∨ t.card = 8 := by
  have hdvd : t.card ∣ 8 := card_b3 ▸ aff_card_dvd b3_add_self ht
  have hpos : 0 < t.card := ht.1.card_pos
  have hle : t.card ≤ 8 := Nat.le_of_dvd (by decide) hdvd
  rcases hdvd with ⟨k, hk⟩
  have hk_le : k ≤ 8 := by nlinarith
  interval_cases t.card <;> omega

lemma aff_b3x_card_dvd {t : Finset (B3 × B3)} (ht : isAff t) : t.card ∣ 64 := by
  have hcard : Fintype.card (B3 × B3) = 64 := by decide
  exact hcard ▸ aff_card_dvd b3x_add_self ht

-- Definitions matching the task statement
def Dset : Finset V9 :=
  univ.filter fun x : V9 => x 0 * x 1 * x 2 + x 3 * x 4 * x 5 + x 6 * x 7 * x 8 ≠ 0

def Aset : Finset V9 := univ.filter fun x : V9 => x 0 = 1 ∧ x 1 = 1 ∧ x 2 = 1
def Bset : Finset V9 := univ.filter fun x : V9 => x 3 = 1 ∧ x 4 = 1 ∧ x 5 = 1
def Cset : Finset V9 := univ.filter fun x : V9 => x 6 = 1 ∧ x 7 = 1 ∧ x 8 = 1

lemma mem_Aset_iff (x : V9) : x ∈ Aset ↔ p0 x = one3 := by
  simp only [Aset, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨h0, h1, h2⟩; ext i; fin_cases i <;> simpa [p0, one3]
  · intro h; exact ⟨congrFun h 0, congrFun h 1, congrFun h 2⟩

lemma mem_Bset_iff (x : V9) : x ∈ Bset ↔ p1 x = one3 := by
  simp only [Bset, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨h0, h1, h2⟩; ext i; fin_cases i <;> simpa [p1, one3]
  · intro h; exact ⟨congrFun h 0, congrFun h 1, congrFun h 2⟩

lemma mem_Cset_iff (x : V9) : x ∈ Cset ↔ p2 x = one3 := by
  simp only [Cset, mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨h0, h1, h2⟩; ext i; fin_cases i <;> simpa [p2, one3]
  · intro h; exact ⟨congrFun h 0, congrFun h 1, congrFun h 2⟩

lemma prod3_eq_ite (a b c : ZMod 2) :
    a * b * c = if a = 1 ∧ b = 1 ∧ c = 1 then 1 else 0 := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> decide

lemma mem_Dset_iff (x : V9) :
    x ∈ Dset ↔ (decide (x ∈ Aset) ^^ decide (x ∈ Bset) ^^ decide (x ∈ Cset)) = true := by
  simp only [Dset, Aset, Bset, Cset, mem_filter, mem_univ, true_and]
  rw [prod3_eq_ite (x 0) (x 1) (x 2), prod3_eq_ite (x 3) (x 4) (x 5), prod3_eq_ite (x 6) (x 7) (x 8)]
  by_cases hA : x 0 = 1 ∧ x 1 = 1 ∧ x 2 = 1 <;>
  by_cases hB : x 3 = 1 ∧ x 4 = 1 ∧ x 5 = 1 <;>
  by_cases hC : x 6 = 1 ∧ x 7 = 1 ∧ x 8 = 1 <;>
  simp [hA, hB, hC] <;> decide

lemma mem_Dset_iff_p (x : V9) :
    x ∈ Dset ↔ (decide (p0 x = one3) ^^ decide (p1 x = one3) ^^ decide (p2 x = one3)) = true := by
  rw [mem_Dset_iff]
  have hA : decide (x ∈ Aset) = decide (p0 x = one3) := decide_eq_decide.mpr (mem_Aset_iff x)
  have hB : decide (x ∈ Bset) = decide (p1 x = one3) := decide_eq_decide.mpr (mem_Bset_iff x)
  have hC : decide (x ∈ Cset) = decide (p2 x = one3) := decide_eq_decide.mpr (mem_Cset_iff x)
  rw [hA, hB, hC]

lemma inter_Aset_eq_filter (s : Finset V9) : s ∩ Aset = s.filter (fun x => p0 x = one3) := by
  ext x; simp [mem_Aset_iff]

lemma inter_Bset_eq_filter (s : Finset V9) : s ∩ Bset = s.filter (fun x => p1 x = one3) := by
  ext x; simp [mem_Bset_iff]

lemma inter_Cset_eq_filter (s : Finset V9) : s ∩ Cset = s.filter (fun x => p2 x = one3) := by
  ext x; simp [mem_Cset_iff]

lemma inter_AB_eq_filter (s : Finset V9) :
    s ∩ Aset ∩ Bset = s.filter (fun x => p01 x = (one3, one3)) := by
  ext x; simp [mem_Aset_iff, mem_Bset_iff, Prod.ext_iff]

lemma inter_AC_eq_filter (s : Finset V9) :
    s ∩ Aset ∩ Cset = s.filter (fun x => p02 x = (one3, one3)) := by
  ext x; simp [mem_Aset_iff, mem_Cset_iff, Prod.ext_iff]

lemma card_ABC_le_one (s : Finset V9) : (s ∩ Aset ∩ Bset ∩ Cset).card ≤ 1 := by
  have hsub : s ∩ Aset ∩ Bset ∩ Cset ⊆ {join3 (one3, one3, one3)} := by
    intro x hx
    simp only [mem_inter, mem_Aset_iff, mem_Bset_iff, mem_Cset_iff, mem_singleton] at hx ⊢
    rw [← join3_split3 x]
    simp [split3, hx.1.1.2, hx.1.2, hx.2]
  exact (Finset.card_le_card hsub).trans (by simp)

-- Exact inclusion-exclusion for |s ∩ D|
lemma incl_excl_D (s : Finset V9) :
    (s ∩ Dset).card + 2 * ((s ∩ Aset ∩ Bset).card + (s ∩ Aset ∩ Cset).card + (s ∩ Bset ∩ Cset).card) =
    (s ∩ Aset).card + (s ∩ Bset).card + (s ∩ Cset).card + 4 * (s ∩ Aset ∩ Bset ∩ Cset).card := by
  have hcard : ∀ T : Finset V9, (s ∩ T).card = ∑ x ∈ s, if x ∈ T then 1 else 0 := by
    intro T; rw [← Finset.card_filter, Finset.filter_mem_eq_inter]
  have hcard2 : ∀ T1 T2 : Finset V9, (s ∩ T1 ∩ T2).card = ∑ x ∈ s, if x ∈ T1 ∧ x ∈ T2 then 1 else 0 := by
    intro T1 T2; rw [← Finset.card_filter]; congr 1; ext x; simp
  have hcard3 : ∀ T1 T2 T3 : Finset V9,
      (s ∩ T1 ∩ T2 ∩ T3).card = ∑ x ∈ s, if x ∈ T1 ∧ x ∈ T2 ∧ x ∈ T3 then 1 else 0 := by
    intro T1 T2 T3; rw [← Finset.card_filter]; congr 1; ext x; simp
  rw [hcard Dset, hcard Aset, hcard Bset, hcard Cset,
      hcard2 Aset Bset, hcard2 Aset Cset, hcard2 Bset Cset, hcard3 Aset Bset Cset]
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  have hD : x ∈ Dset ↔ (decide (x ∈ Aset) ^^ decide (x ∈ Bset) ^^ decide (x ∈ Cset)) = true :=
    mem_Dset_iff x
  by_cases hA : x ∈ Aset <;> by_cases hB : x ∈ Bset <;> by_cases hC : x ∈ Cset <;>
  simp [hD, hA, hB, hC]

lemma card_D_le_sum (s : Finset V9) :
    (s ∩ Dset).card ≤ (s ∩ Aset).card + (s ∩ Bset).card + (s ∩ Cset).card := by
  have h := incl_excl_D s
  have h1 : (s ∩ Aset ∩ Bset ∩ Cset).card ≤ (s ∩ Aset ∩ Bset).card :=
    Finset.card_le_card (by intro x hx; simp only [mem_inter] at hx ⊢; exact hx.1)
  have h2 : (s ∩ Aset ∩ Bset ∩ Cset).card ≤ (s ∩ Aset ∩ Cset).card :=
    Finset.card_le_card (by intro x hx; simp only [mem_inter] at hx ⊢; exact ⟨hx.1.1, hx.2⟩)
  omega

lemma card_D_subset_A {s : Finset V9} (hsA : s ⊆ Aset) :
    (s ∩ Dset).card + (s ∩ Bset).card + (s ∩ Cset).card = s.card + 2 * (s ∩ Bset ∩ Cset).card := by
  have h := incl_excl_D s
  have hA : s ∩ Aset = s := Finset.inter_eq_left.mpr hsA
  rw [hA] at h
  omega

lemma card_A_le (s : Finset V9) (hs : isAff s) :
    (s ∩ Aset).card = 0 ∨ (s.image p0).card * (s ∩ Aset).card = s.card := by
  rw [inter_Aset_eq_filter]
  by_cases h : one3 ∈ s.image p0
  · right; exact (aff_card_eq_image_mul_fiber v9_add_self p0 hs h).symm
  · left
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro x hx hpx
    exact h (mem_image.mpr ⟨x, hx, hpx⟩)

lemma card_B_le (s : Finset V9) (hs : isAff s) :
    (s ∩ Bset).card = 0 ∨ (s.image p1).card * (s ∩ Bset).card = s.card := by
  rw [inter_Bset_eq_filter]
  by_cases h : one3 ∈ s.image p1
  · right; exact (aff_card_eq_image_mul_fiber v9_add_self p1 hs h).symm
  · left
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro x hx hpx
    exact h (mem_image.mpr ⟨x, hx, hpx⟩)

lemma card_C_le (s : Finset V9) (hs : isAff s) :
    (s ∩ Cset).card = 0 ∨ (s.image p2).card * (s ∩ Cset).card = s.card := by
  rw [inter_Cset_eq_filter]
  by_cases h : one3 ∈ s.image p2
  · right; exact (aff_card_eq_image_mul_fiber v9_add_self p2 hs h).symm
  · left
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro x hx hpx
    exact h (mem_image.mpr ⟨x, hx, hpx⟩)

lemma card_le_mul_images (s : Finset V9) :
    s.card ≤ (s.image p0).card * (s.image p1).card * (s.image p2).card := by
  have hsub : s.image split3 ⊆ (s.image p0) ×ˢ ((s.image p1) ×ˢ (s.image p2)) := by
    intro t ht
    rcases mem_image.mp ht with ⟨x, hx, rfl⟩
    simp only [split3, mem_product]
    exact ⟨mem_image_of_mem p0 hx, mem_image_of_mem p1 hx, mem_image_of_mem p2 hx⟩
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective s split3_injective, Finset.card_product,
      Finset.card_product, ← mul_assoc] at hcard
  exact hcard

lemma card_le_p01_mul_p2 (s : Finset V9) :
    s.card ≤ (s.image p01).card * (s.image p2).card := by
  let f : V9 → (B3 × B3) × B3 := fun x => (p01 x, p2 x)
  have hf : Function.Injective f := by
    intro x y hxy
    apply split3_injective
    simp only [f, p01_apply, Prod.mk.injEq] at hxy
    simp only [split3, hxy.1.1, hxy.1.2, hxy.2]
  have hsub : s.image f ⊆ (s.image p01) ×ˢ (s.image p2) := by
    intro t ht
    rcases mem_image.mp ht with ⟨x, hx, rfl⟩
    exact mem_product.mpr ⟨mem_image_of_mem p01 hx, mem_image_of_mem p2 hx⟩
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective s hf, Finset.card_product] at hcard
  exact hcard

lemma card_p01_bounds (s : Finset V9) :
    (s.image p0).card ≤ (s.image p01).card ∧
    (s.image p1).card ≤ (s.image p01).card ∧
    (s.image p01).card ≤ (s.image p0).card * (s.image p1).card := by
  refine ⟨?_, ?_, ?_⟩
  · have : s.image p0 = (s.image p01).image Prod.fst := by ext y; simp
    rw [this]; exact Finset.card_image_le
  · have : s.image p1 = (s.image p01).image Prod.snd := by ext y; simp
    rw [this]; exact Finset.card_image_le
  · have hsub : s.image p01 ⊆ (s.image p0) ×ˢ (s.image p1) := by
      intro t ht
      rcases mem_image.mp ht with ⟨x, hx, rfl⟩
      exact mem_product.mpr ⟨mem_image_of_mem p0 hx, mem_image_of_mem p1 hx⟩
    exact (Finset.card_le_card hsub).trans (by rw [Finset.card_product])

lemma card_p02_bounds (s : Finset V9) :
    (s.image p0).card ≤ (s.image p02).card ∧
    (s.image p2).card ≤ (s.image p02).card ∧
    (s.image p02).card ≤ (s.image p0).card * (s.image p2).card := by
  refine ⟨?_, ?_, ?_⟩
  · have : s.image p0 = (s.image p02).image Prod.fst := by ext y; simp
    rw [this]; exact Finset.card_image_le
  · have : s.image p2 = (s.image p02).image Prod.snd := by ext y; simp
    rw [this]; exact Finset.card_image_le
  · have hsub : s.image p02 ⊆ (s.image p0) ×ˢ (s.image p2) := by
      intro t ht
      rcases mem_image.mp ht with ⟨x, hx, rfl⟩
      exact mem_product.mpr ⟨mem_image_of_mem p0 hx, mem_image_of_mem p2 hx⟩
    exact (Finset.card_le_card hsub).trans (by rw [Finset.card_product])

lemma prod3_eq_iff {s : Finset V9}
    (heq : s.card = (s.image p0).card * (s.image p1).card * (s.image p2).card) :
    s.image split3 = (s.image p0) ×ˢ ((s.image p1) ×ˢ (s.image p2)) := by
  refine Finset.eq_of_subset_of_card_le ?_ ?_
  · intro t ht
    rcases mem_image.mp ht with ⟨x, hx, rfl⟩
    exact mem_product.mpr ⟨mem_image_of_mem p0 hx, mem_product.mpr ⟨mem_image_of_mem p1 hx, mem_image_of_mem p2 hx⟩⟩
  · rw [Finset.card_image_of_injective s split3_injective, Finset.card_product,
        Finset.card_product, ← mul_assoc, heq]

lemma prod3_mem {s : Finset V9}
    (heq : s.card = (s.image p0).card * (s.image p1).card * (s.image p2).card)
    {a b c : B3} (ha : a ∈ s.image p0) (hb : b ∈ s.image p1) (hc : c ∈ s.image p2) :
    join3 (a, b, c) ∈ s := by
  have hmem : (a, b, c) ∈ s.image split3 := by
    rw [prod3_eq_iff heq]
    exact mem_product.mpr ⟨ha, mem_product.mpr ⟨hb, hc⟩⟩
  rcases mem_image.mp hmem with ⟨x, hx, hxt⟩
  have : x = join3 (a, b, c) := by rw [← join3_split3 x, hxt]
  rwa [← this]

lemma prod3_card_AB {s : Finset V9}
    (heq : s.card = (s.image p0).card * (s.image p1).card * (s.image p2).card)
    (h0 : one3 ∈ s.image p0) (h1 : one3 ∈ s.image p1) :
    (s ∩ Aset ∩ Bset).card = (s.image p2).card := by
  refine Finset.card_bij (fun x _ => p2 x) ?_ ?_ ?_
  · intro x hx; simp only [mem_inter] at hx; exact mem_image_of_mem p2 hx.1.1
  · intro x hx y hy hxy
    simp only [mem_inter, mem_Aset_iff, mem_Bset_iff] at hx hy
    apply split3_injective
    simp only [split3, hx.1.2, hx.2, hy.1.2, hy.2, hxy]
  · intro c hc
    refine ⟨join3 (one3, one3, c), ?_, ?_⟩
    · simp only [mem_inter, mem_Aset_iff, mem_Bset_iff]
      have hsp := split3_join3 (one3, one3, c); simp [split3] at hsp
      exact ⟨⟨prod3_mem heq h0 h1 hc, hsp.1⟩, hsp.2.1⟩
    · have hsp := split3_join3 (one3, one3, c); simp [split3] at hsp; exact hsp.2.2

lemma prod3_card_AC {s : Finset V9}
    (heq : s.card = (s.image p0).card * (s.image p1).card * (s.image p2).card)
    (h0 : one3 ∈ s.image p0) (h2 : one3 ∈ s.image p2) :
    (s ∩ Aset ∩ Cset).card = (s.image p1).card := by
  refine Finset.card_bij (fun x _ => p1 x) ?_ ?_ ?_
  · intro x hx; simp only [mem_inter] at hx; exact mem_image_of_mem p1 hx.1.1
  · intro x hx y hy hxy
    simp only [mem_inter, mem_Aset_iff, mem_Cset_iff] at hx hy
    apply split3_injective
    simp only [split3, hx.1.2, hx.2, hy.1.2, hy.2, hxy]
  · intro b hb
    refine ⟨join3 (one3, b, one3), ?_, ?_⟩
    · simp only [mem_inter, mem_Aset_iff, mem_Cset_iff]
      have hsp := split3_join3 (one3, b, one3); simp [split3] at hsp
      exact ⟨⟨prod3_mem heq h0 hb h2, hsp.1⟩, hsp.2.2⟩
    · have hsp := split3_join3 (one3, b, one3); simp [split3] at hsp; exact hsp.2.1

lemma prod3_card_BC {s : Finset V9}
    (heq : s.card = (s.image p0).card * (s.image p1).card * (s.image p2).card)
    (h1 : one3 ∈ s.image p1) (h2 : one3 ∈ s.image p2) :
    (s ∩ Bset ∩ Cset).card = (s.image p0).card := by
  refine Finset.card_bij (fun x _ => p0 x) ?_ ?_ ?_
  · intro x hx; simp only [mem_inter] at hx; exact mem_image_of_mem p0 hx.1.1
  · intro x hx y hy hxy
    simp only [mem_inter, mem_Bset_iff, mem_Cset_iff] at hx hy
    apply split3_injective
    simp only [split3, hx.1.2, hx.2, hy.1.2, hy.2, hxy]
  · intro a ha
    refine ⟨join3 (a, one3, one3), ?_, ?_⟩
    · simp only [mem_inter, mem_Bset_iff, mem_Cset_iff]
      have hsp := split3_join3 (a, one3, one3); simp [split3] at hsp
      exact ⟨⟨prod3_mem heq ha h1 h2, hsp.2.1⟩, hsp.2.2⟩
    · have hsp := split3_join3 (a, one3, one3); simp [split3] at hsp; exact hsp.1

-- Product s = (s.image p01) × B3 when s.card = (s.image p01).card * 8
lemma prod01_card_D {s : Finset V9}
    (heq : s.card = (s.image p01).card * 8) :
    (s ∩ Dset).card = (s.image p01).card +
      6 * ((s.image p01).filter (fun q => (decide (q.1 = one3) ^^ decide (q.2 = one3)) = true)).card := by
  let f : V9 → (B3 × B3) × B3 := fun x => (p01 x, p2 x)
  have hf : Function.Injective f := by
    intro x y hxy; apply split3_injective
    simp only [f, p01_apply, Prod.mk.injEq] at hxy
    simp only [split3, hxy.1.1, hxy.1.2, hxy.2]
  have hf_img : s.image f = (s.image p01) ×ˢ (univ : Finset B3) := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro t ht; rcases mem_image.mp ht with ⟨x, hx, rfl⟩
      exact mem_product.mpr ⟨mem_image_of_mem p01 hx, mem_univ _⟩
    · rw [Finset.card_image_of_injective s hf, Finset.card_product, Finset.card_univ, card_b3, heq]
  have hbij : (s ∩ Dset).card =
      (((s.image p01) ×ˢ (univ : Finset B3)).filter
        (fun t => (decide (t.1.1 = one3) ^^ decide (t.1.2 = one3) ^^ decide (t.2 = one3)) = true)).card := by
    refine Finset.card_bij (fun x _ => f x) ?_ ?_ ?_
    · intro x hx
      rw [mem_inter, mem_Dset_iff_p] at hx
      rw [mem_filter]
      exact ⟨hf_img ▸ mem_image_of_mem f hx.1, hx.2⟩
    · intro x _ y _ hxy; exact hf hxy
    · intro t ht
      rw [mem_filter] at ht
      have hmem : t ∈ s.image f := hf_img ▸ ht.1
      rcases mem_image.mp hmem with ⟨x, hx, rfl⟩
      refine ⟨x, ?_, rfl⟩
      rw [mem_inter, mem_Dset_iff_p]
      exact ⟨hx, ht.2⟩
  rw [hbij]
  have hsum : ∀ (S : Finset (B3 × B3)),
      ((S ×ˢ (univ : Finset B3)).filter
        (fun t => (decide (t.1.1 = one3) ^^ decide (t.1.2 = one3) ^^ decide (t.2 = one3)) = true)).card =
      ∑ q ∈ S, ((univ : Finset B3).filter
        (fun c => (decide (q.1 = one3) ^^ decide (q.2 = one3) ^^ decide (c = one3)) = true)).card := by
    intro S
    rw [Finset.card_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Finset.card_filter]
  rw [hsum]
  have h7 : ((univ : Finset B3).filter (fun c => (true ^^ decide (c = one3)) = true)).card = 7 := by decide
  have h1 : ((univ : Finset B3).filter (fun c => (false ^^ decide (c = one3)) = true)).card = 1 := by decide
  have hstep : ∑ q ∈ s.image p01,
      ((univ : Finset B3).filter
        (fun c => (decide (q.1 = one3) ^^ decide (q.2 = one3) ^^ decide (c = one3)) = true)).card =
      ∑ q ∈ s.image p01, (1 + if (decide (q.1 = one3) ^^ decide (q.2 = one3)) = true then 6 else 0) := by
    refine Finset.sum_congr rfl fun q _ => ?_
    cases h : (decide (q.1 = one3) ^^ decide (q.2 = one3))
    · simp only [Bool.false_eq_true, ↓reduceIte, add_zero]; exact h1
    · simp only [↓reduceIte]; exact h7
  rw [hstep, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one,
      Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul, mul_comm]

-- Product s = (s.image p01) × B3 with |s.image p01| = 8 and |E| = 5: every 16-elem affine u ⊆ s has |u ∩ D| ≥ 2
lemma prod01_sub_u_ge_two {s u : Finset V9} (hu : isAff u) (hus : u ⊆ s) (huc : u.card = 16)
    (hp01c : (s.image p01).card = 8)
    (hEc : ((s.image p01).filter (fun q => (decide (q.1 = one3) ^^ decide (q.2 = one3)) = true)).card = 5) :
    2 ≤ (u ∩ Dset).card := by
  let E := (s.image p01).filter (fun q => (decide (q.1 = one3) ^^ decide (q.2 = one3)) = true)
  have hu_img_sub : u.image p01 ⊆ s.image p01 := Finset.image_subset_image hus
  have hu_img_le : (u.image p01).card ≤ 8 := hp01c ▸ Finset.card_le_card hu_img_sub
  rcases (hu.1.image p01) with ⟨q0, hq0⟩
  have hfac := aff_card_eq_image_mul_fiber v9_add_self p01 hu hq0
  rw [huc] at hfac
  have hfib_le : ∀ q ∈ u.image p01, (u.filter (fun x => p01 x = q)).card ≤ 8 := by
    intro q _
    have hinj : Set.InjOn p2 (u.filter (fun x => p01 x = q) : Set V9) := by
      intro x hx y hy hxy
      simp only [mem_coe, mem_filter] at hx hy
      apply split3_injective
      have h01 : p01 x = p01 y := hx.2.trans hy.2.symm
      simp only [p01_apply, Prod.mk.injEq] at h01
      simp only [split3, h01.1, h01.2, hxy]
    calc (u.filter (fun x => p01 x = q)).card
        = ((u.filter (fun x => p01 x = q)).image p2).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (univ : Finset B3).card := Finset.card_le_univ _
      _ = 8 := card_b3
  have hfib0_le : (u.filter (fun x => p01 x = q0)).card ≤ 8 := hfib_le q0 hq0
  have hcard_cases : (u.image p01).card = 2 ∨ (u.image p01).card = 4 ∨ (u.image p01).card = 8 := by
    have hge2 : 2 ≤ (u.image p01).card := by nlinarith
    have hle8 : (u.image p01).card ≤ 8 := hu_img_le
    interval_cases (u.image p01).card <;> omega
  have hfib_one3 : ∀ q : B3 × B3, (u.filter (fun x => p01 x = q ∧ p2 x = one3)).card ≤ 1 := by
    intro q
    have hsub : u.filter (fun x => p01 x = q ∧ p2 x = one3) ⊆ {join3 (q.1, q.2, one3)} := by
      intro x hx; rw [mem_filter] at hx; rw [mem_singleton, ← join3_split3 x]
      simp only [p01_apply, Prod.ext_iff] at hx
      simp [split3, hx.2.1.1, hx.2.1.2, hx.2.2]
    exact (Finset.card_le_card hsub).trans (by simp)
  have hfib_E : ∀ q ∈ u.image p01, q ∈ E →
      (u.filter (fun x => p01 x = q)).card - 1 ≤ (u.filter (fun x => p01 x = q ∧ x ∈ Dset)).card := by
    intro q _ hqE
    have hqE' : (decide (q.1 = one3) ^^ decide (q.2 = one3)) = true := (mem_filter.mp hqE).2
    have hsub : u.filter (fun x => p01 x = q) ⊆
        u.filter (fun x => p01 x = q ∧ x ∈ Dset) ∪ u.filter (fun x => p01 x = q ∧ p2 x = one3) := by
      intro x hx
      rw [mem_filter] at hx
      rw [mem_union, mem_filter, mem_filter]
      by_cases h2 : p2 x = one3
      · right; exact ⟨hx.1, hx.2, h2⟩
      · left; refine ⟨hx.1, hx.2, ?_⟩
        rw [mem_Dset_iff_p]
        have h01 : p0 x = q.1 ∧ p1 x = q.2 := Prod.ext_iff.mp hx.2
        rw [h01.1, h01.2, hqE']
        simp [h2]
    have hc := Finset.card_le_card hsub
    have hu_le := Finset.card_union_le (u.filter (fun x => p01 x = q ∧ x ∈ Dset))
      (u.filter (fun x => p01 x = q ∧ p2 x = one3))
    have h1 := hfib_one3 q
    omega
  have hsum_le : ∀ T ⊆ u.image p01,
      ∑ q ∈ T, (u.filter (fun x => p01 x = q ∧ x ∈ Dset)).card ≤ (u ∩ Dset).card := by
    intro T _
    rw [← Finset.card_biUnion]
    · refine Finset.card_le_card ?_
      intro x hx
      rcases mem_biUnion.mp hx with ⟨q, _, hxq⟩
      rw [mem_filter] at hxq
      exact mem_inter.mpr ⟨hxq.1, hxq.2.2⟩
    · intro q1 _ q2 _ hne
      simp only [Function.onFun, Finset.disjoint_left]
      intro x hx1 hx2
      rw [mem_filter] at hx1 hx2
      exact hne (hx1.2.1.symm.trans hx2.2.1)
  rcases hcard_cases with hc2 | hc4 | hc8
  · have hfib8 : ∀ q ∈ u.image p01, (u.filter (fun x => p01 x = q)).card = 8 := by
      intro q hq
      have hqfac := aff_card_eq_image_mul_fiber v9_add_self p01 hu hq
      rw [huc, hc2] at hqfac; omega
    have hge1 : ∀ q ∈ u.image p01, 1 ≤ (u.filter (fun x => p01 x = q ∧ x ∈ Dset)).card := by
      intro q hq
      have h8 := hfib8 q hq
      have hinj : Set.InjOn p2 (u.filter (fun x => p01 x = q) : Set V9) := by
        intro x hx y hy hxy
        simp only [mem_coe, mem_filter] at hx hy
        apply split3_injective
        have h01 : p01 x = p01 y := hx.2.trans hy.2.symm
        simp only [p01_apply, Prod.mk.injEq] at h01
        simp only [split3, h01.1, h01.2, hxy]
      have himg : (u.filter (fun x => p01 x = q)).image p2 = univ := by
        refine Finset.eq_univ_of_card _ ?_
        rw [Finset.card_image_of_injOn hinj, h8, card_b3]
      by_cases hqE : (decide (q.1 = one3) ^^ decide (q.2 = one3)) = true
      · have hmem : (0 : B3) ∈ (u.filter (fun x => p01 x = q)).image p2 := by rw [himg]; exact mem_univ _
        rcases mem_image.mp hmem with ⟨x, hx, hx0⟩
        rw [mem_filter] at hx
        refine Finset.card_pos.mpr ⟨x, mem_filter.mpr ⟨hx.1, hx.2, ?_⟩⟩
        rw [mem_Dset_iff_p]
        have h01 : p0 x = q.1 ∧ p1 x = q.2 := Prod.ext_iff.mp hx.2
        have hne : (0 : B3) ≠ one3 := by decide
        rw [h01.1, h01.2, hqE, hx0]; simp [hne]
      · have hmem : one3 ∈ (u.filter (fun x => p01 x = q)).image p2 := by rw [himg]; exact mem_univ _
        rcases mem_image.mp hmem with ⟨x, hx, hx1⟩
        rw [mem_filter] at hx
        refine Finset.card_pos.mpr ⟨x, mem_filter.mpr ⟨hx.1, hx.2, ?_⟩⟩
        rw [mem_Dset_iff_p]
        have h01 : p0 x = q.1 ∧ p1 x = q.2 := Prod.ext_iff.mp hx.2
        have hqF : (decide (q.1 = one3) ^^ decide (q.2 = one3)) = false := Bool.eq_false_iff.mpr hqE
        rw [h01.1, h01.2, hqF, hx1]; decide
    have hsum := hsum_le (u.image p01) Subset.rfl
    have hge : 2 ≤ ∑ q ∈ u.image p01, (u.filter (fun x => p01 x = q ∧ x ∈ Dset)).card := by
      calc 2 = ∑ _q ∈ u.image p01, 1 := by rw [Finset.sum_const, smul_eq_mul, mul_one, hc2]
        _ ≤ _ := Finset.sum_le_sum hge1
    omega
  · have hnonempty : ((u.image p01) ∩ E).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hemp
      have hdisj : Disjoint (u.image p01) E := Finset.disjoint_iff_inter_eq_empty.mpr hemp
      have hunion_sub : (u.image p01) ∪ E ⊆ s.image p01 :=
        Finset.union_subset hu_img_sub (Finset.filter_subset _ _)
      have hcard := Finset.card_le_card hunion_sub
      rw [Finset.card_union_of_disjoint hdisj, hc4, hEc, hp01c] at hcard
      omega
    rcases hnonempty with ⟨q, hq⟩
    rw [mem_inter] at hq
    have hqfac := aff_card_eq_image_mul_fiber v9_add_self p01 hu hq.1
    rw [huc, hc4] at hqfac
    have hfib4 : (u.filter (fun x => p01 x = q)).card = 4 := by omega
    have hge3 := hfib_E q hq.1 hq.2
    rw [hfib4] at hge3
    have hle : (u.filter (fun x => p01 x = q ∧ x ∈ Dset)).card ≤ (u ∩ Dset).card := by
      refine Finset.card_le_card ?_
      intro x hx; rw [mem_filter] at hx; exact mem_inter.mpr ⟨hx.1, hx.2.2⟩
    omega
  · have heq_img : u.image p01 = s.image p01 :=
      Finset.eq_of_subset_of_card_le hu_img_sub (by rw [hc8, hp01c])
    have hE_sub : E ⊆ u.image p01 := by rw [heq_img]; exact Finset.filter_subset _ _
    have hge1 : ∀ q ∈ E, 1 ≤ (u.filter (fun x => p01 x = q ∧ x ∈ Dset)).card := by
      intro q hq
      have hqu : q ∈ u.image p01 := hE_sub hq
      have hqfac := aff_card_eq_image_mul_fiber v9_add_self p01 hu hqu
      rw [huc, hc8] at hqfac
      have hfib2 : (u.filter (fun x => p01 x = q)).card = 2 := by omega
      have h := hfib_E q hqu hq
      omega
    have hsum := hsum_le E hE_sub
    have hge5 : 5 ≤ ∑ q ∈ E, (u.filter (fun x => p01 x = q ∧ x ∈ Dset)).card := by
      calc 5 = ∑ _q ∈ E, 1 := by rw [Finset.sum_const, smul_eq_mul, mul_one, hEc]
        _ ≤ _ := Finset.sum_le_sum hge1
    omega

-- Block swap symmetries
def swap01 : V9 →+ V9 where
  toFun x := join3 (p1 x, p0 x, p2 x)
  map_zero' := by ext i; simp [join3, p0, p1, p2]
  map_add' x y := by
    ext i
    by_cases h0 : i.1 < 3
    · simp [join3, p1, h0]
    · by_cases h1 : i.1 < 6
      · simp [join3, p0, h0, h1]
      · simp [join3, p2, h0, h1]

def swap12 : V9 →+ V9 where
  toFun x := join3 (p0 x, p2 x, p1 x)
  map_zero' := by ext i; simp [join3, p0, p1, p2]
  map_add' x y := by
    ext i
    by_cases h0 : i.1 < 3
    · simp [join3, p0, h0]
    · by_cases h1 : i.1 < 6
      · simp [join3, p2, h0, h1]
      · simp [join3, p1, h0, h1]

lemma swap01_p (x : V9) :
    p0 (swap01 x) = p1 x ∧ p1 (swap01 x) = p0 x ∧ p2 (swap01 x) = p2 x := by
  have h := split3_join3 (p1 x, p0 x, p2 x)
  simp only [split3, Prod.mk.injEq] at h
  exact h

lemma swap12_p (x : V9) :
    p0 (swap12 x) = p0 x ∧ p1 (swap12 x) = p2 x ∧ p2 (swap12 x) = p1 x := by
  have h := split3_join3 (p0 x, p2 x, p1 x)
  simp only [split3, Prod.mk.injEq] at h
  exact h

lemma swap01_invol (x : V9) : swap01 (swap01 x) = x := by
  apply split3_injective
  have h1 := swap01_p (swap01 x)
  have h2 := swap01_p x
  simp only [split3, h1.1, h1.2.1, h1.2.2, h2.1, h2.2.1, h2.2.2]

lemma swap12_invol (x : V9) : swap12 (swap12 x) = x := by
  apply split3_injective
  have h1 := swap12_p (swap12 x)
  have h2 := swap12_p x
  simp only [split3, h1.1, h1.2.1, h1.2.2, h2.1, h2.2.1, h2.2.2]

lemma swap01_mem_D (x : V9) : swap01 x ∈ Dset ↔ x ∈ Dset := by
  rw [mem_Dset_iff_p, mem_Dset_iff_p]
  have hp := swap01_p x
  rw [hp.1, hp.2.1, hp.2.2]
  cases decide (p0 x = one3) <;> cases decide (p1 x = one3) <;> cases decide (p2 x = one3) <;> decide

lemma swap12_mem_D (x : V9) : swap12 x ∈ Dset ↔ x ∈ Dset := by
  rw [mem_Dset_iff_p, mem_Dset_iff_p]
  have hp := swap12_p x
  rw [hp.1, hp.2.1, hp.2.2]
  cases decide (p0 x = one3) <;> cases decide (p1 x = one3) <;> cases decide (p2 x = one3) <;> decide

def GoalProp (s : Finset V9) : Prop :=
  (s.card = 32 → (s ∩ Dset).card ≤ 28) ∧
  (s.card = 64 →
    ((s ∩ Dset).card ≤ 40 ∧ ∀ u ⊆ s, u.card = 16 →
      (∀ x ∈ u, ∀ y ∈ u, ∀ z ∈ u, x + y + z ∈ u) → ((s \ u) ∩ Dset).card ≤ 36) ∨
    (s ∩ Dset).card = 50 ∧ (s = Aset ∨ s = Bset ∨ s = Cset))

lemma goalProp_of_invol (f : V9 →+ V9) (hinvol : ∀ x, f (f x) = x)
    (hD : ∀ x, f x ∈ Dset ↔ x ∈ Dset)
    (hABC : ∀ s : Finset V9, (s.image f = Aset ∨ s.image f = Bset ∨ s.image f = Cset) →
      (s = Aset ∨ s = Bset ∨ s = Cset))
    {s : Finset V9} (hG : GoalProp (s.image f)) : GoalProp s := by
  have hinj : Function.Injective f := Function.LeftInverse.injective hinvol
  have hcard : (s.image f).card = s.card := Finset.card_image_of_injective s hinj
  have hcap : ∀ t : Finset V9, ((t.image f) ∩ Dset).card = (t ∩ Dset).card := by
    intro t
    have : (t.image f) ∩ Dset = (t ∩ Dset).image f := by
      ext y; simp only [mem_inter, mem_image]
      constructor
      · rintro ⟨⟨x, hx, rfl⟩, hy⟩; exact ⟨x, ⟨hx, (hD x).mp hy⟩, rfl⟩
      · rintro ⟨x, ⟨hx, hxD⟩, rfl⟩; exact ⟨⟨x, hx, rfl⟩, (hD x).mpr hxD⟩
    rw [this, Finset.card_image_of_injective _ hinj]
  rcases hG with ⟨h32, h64⟩
  refine ⟨fun hs32 => ?_, fun hs64 => ?_⟩
  · have := h32 (by rw [hcard, hs32]); rwa [hcap s] at this
  · rcases h64 (by rw [hcard, hs64]) with ⟨h40, hu⟩ | ⟨h50, hEq⟩
    · left
      refine ⟨by rwa [hcap s] at h40, fun u hus hu16 huaff => ?_⟩
      have huimg_sub : u.image f ⊆ s.image f := Finset.image_subset_image hus
      have huimg_16 : (u.image f).card = 16 := by rw [Finset.card_image_of_injective _ hinj, hu16]
      have huimg_aff : ∀ x ∈ u.image f, ∀ y ∈ u.image f, ∀ z ∈ u.image f, x + y + z ∈ u.image f := by
        intro a ha b hb c hc
        rcases mem_image.mp ha with ⟨x, hx, rfl⟩
        rcases mem_image.mp hb with ⟨y, hy, rfl⟩
        rcases mem_image.mp hc with ⟨z, hz, rfl⟩
        exact mem_image.mpr ⟨x + y + z, huaff x hx y hy z hz, by simp [map_add]⟩
      have hres := hu (u.image f) huimg_sub huimg_16 huimg_aff
      have hsdiff : (s.image f) \ (u.image f) = (s \ u).image f := by
        ext y; simp only [mem_sdiff, mem_image]
        constructor
        · rintro ⟨⟨x, hx, rfl⟩, hnu⟩
          exact ⟨x, ⟨hx, fun hxu => hnu ⟨x, hxu, rfl⟩⟩, rfl⟩
        · rintro ⟨x, ⟨hx, hxu⟩, rfl⟩
          exact ⟨⟨x, hx, rfl⟩, fun ⟨x', hx', heq⟩ => hxu (hinj heq ▸ hx')⟩
      rw [hsdiff, hcap (s \ u)] at hres
      exact hres
    · right
      rw [hcap s] at h50
      exact ⟨h50, hABC s hEq⟩

lemma swap01_ABC (s : Finset V9)
    (h : s.image swap01 = Aset ∨ s.image swap01 = Bset ∨ s.image swap01 = Cset) :
    s = Aset ∨ s = Bset ∨ s = Cset := by
  have heq : ∀ T : Finset V9, s.image swap01 = T → s = T.image swap01 := by
    intro T hT; rw [← hT, Finset.image_image]
    ext x; simp [swap01_invol]
  rcases h with hA | hB | hC
  · right; left; rw [heq _ hA]; ext x
    simp only [mem_image, mem_Aset_iff, mem_Bset_iff]
    constructor
    · rintro ⟨y, hy, rfl⟩; rw [(swap01_p y).2.1]; exact hy
    · intro hx; exact ⟨swap01 x, by rw [(swap01_p x).1]; exact hx, swap01_invol x⟩
  · left; rw [heq _ hB]; ext x
    simp only [mem_image, mem_Aset_iff, mem_Bset_iff]
    constructor
    · rintro ⟨y, hy, rfl⟩; rw [(swap01_p y).1]; exact hy
    · intro hx; exact ⟨swap01 x, by rw [(swap01_p x).2.1]; exact hx, swap01_invol x⟩
  · right; right; rw [heq _ hC]; ext x
    simp only [mem_image, mem_Cset_iff]
    constructor
    · rintro ⟨y, hy, rfl⟩; rw [(swap01_p y).2.2]; exact hy
    · intro hx; exact ⟨swap01 x, by rw [(swap01_p x).2.2]; exact hx, swap01_invol x⟩

lemma swap12_ABC (s : Finset V9)
    (h : s.image swap12 = Aset ∨ s.image swap12 = Bset ∨ s.image swap12 = Cset) :
    s = Aset ∨ s = Bset ∨ s = Cset := by
  have heq : ∀ T : Finset V9, s.image swap12 = T → s = T.image swap12 := by
    intro T hT; rw [← hT, Finset.image_image]
    ext x; simp [swap12_invol]
  rcases h with hA | hB | hC
  · left; rw [heq _ hA]; ext x
    simp only [mem_image, mem_Aset_iff]
    constructor
    · rintro ⟨y, hy, rfl⟩; rw [(swap12_p y).1]; exact hy
    · intro hx; exact ⟨swap12 x, by rw [(swap12_p x).1]; exact hx, swap12_invol x⟩
  · right; right; rw [heq _ hB]; ext x
    simp only [mem_image, mem_Bset_iff, mem_Cset_iff]
    constructor
    · rintro ⟨y, hy, rfl⟩; rw [(swap12_p y).2.2]; exact hy
    · intro hx; exact ⟨swap12 x, by rw [(swap12_p x).2.1]; exact hx, swap12_invol x⟩
  · right; left; rw [heq _ hC]; ext x
    simp only [mem_image, mem_Bset_iff, mem_Cset_iff]
    constructor
    · rintro ⟨y, hy, rfl⟩; rw [(swap12_p y).2.1]; exact hy
    · intro hx; exact ⟨swap12 x, by rw [(swap12_p x).2.2]; exact hx, swap12_invol x⟩

lemma swap01_images (s : Finset V9) :
    ((s.image swap01).image p0).card = (s.image p1).card ∧
    ((s.image swap01).image p1).card = (s.image p0).card ∧
    ((s.image swap01).image p2).card = (s.image p2).card := by
  refine ⟨?_, ?_, ?_⟩
  · rw [Finset.image_image]; exact congrArg Finset.card (Finset.image_congr fun x _ => (swap01_p x).1)
  · rw [Finset.image_image]; exact congrArg Finset.card (Finset.image_congr fun x _ => (swap01_p x).2.1)
  · rw [Finset.image_image]; exact congrArg Finset.card (Finset.image_congr fun x _ => (swap01_p x).2.2)

lemma swap12_images (s : Finset V9) :
    ((s.image swap12).image p0).card = (s.image p0).card ∧
    ((s.image swap12).image p1).card = (s.image p2).card ∧
    ((s.image swap12).image p2).card = (s.image p1).card := by
  refine ⟨?_, ?_, ?_⟩
  · rw [Finset.image_image]; exact congrArg Finset.card (Finset.image_congr fun x _ => (swap12_p x).1)
  · rw [Finset.image_image]; exact congrArg Finset.card (Finset.image_congr fun x _ => (swap12_p x).2.1)
  · rw [Finset.image_image]; exact congrArg Finset.card (Finset.image_congr fun x _ => (swap12_p x).2.2)

lemma card_Aset : Aset.card = 64 := by
  have hbij : Aset.card = ((univ : Finset B3) ×ˢ (univ : Finset B3)).card := by
    refine Finset.card_bij (fun x _ => (p1 x, p2 x)) (fun _ _ => mem_univ _) ?_ ?_
    · intro x hx y hy hxy
      rw [mem_Aset_iff] at hx hy
      apply split3_injective
      simp only [Prod.mk.injEq] at hxy
      simp only [split3, hx, hy, hxy.1, hxy.2]
    · intro t _
      refine ⟨join3 (one3, t.1, t.2), ?_, ?_⟩
      · rw [mem_Aset_iff]; have h := split3_join3 (one3, t.1, t.2); simp only [split3, Prod.mk.injEq] at h; exact h.1
      · have h := split3_join3 (one3, t.1, t.2); simp only [split3, Prod.mk.injEq] at h; exact Prod.ext h.2.1 h.2.2
  rw [hbij, Finset.card_product, Finset.card_univ, card_b3]

lemma card_Aset_inter_Dset : (Aset ∩ Dset).card = 50 := by
  have hbij : (Aset ∩ Dset).card =
      (((univ : Finset B3) ×ˢ (univ : Finset B3)).filter
        (fun t => (true ^^ decide (t.1 = one3) ^^ decide (t.2 = one3)) = true)).card := by
    refine Finset.card_bij (fun x _ => (p1 x, p2 x)) ?_ ?_ ?_
    · intro x hx
      rw [mem_inter, mem_Aset_iff, mem_Dset_iff_p] at hx
      rw [mem_filter]
      refine ⟨mem_univ _, ?_⟩
      simpa [hx.1] using hx.2
    · intro x hx y hy hxy
      rw [mem_inter, mem_Aset_iff] at hx hy
      apply split3_injective
      simp only [Prod.mk.injEq] at hxy
      simp only [split3, hx.1, hy.1, hxy.1, hxy.2]
    · intro t ht
      rw [mem_filter] at ht
      refine ⟨join3 (one3, t.1, t.2), ?_, ?_⟩
      · rw [mem_inter, mem_Aset_iff, mem_Dset_iff_p]
        have h := split3_join3 (one3, t.1, t.2); simp only [split3, Prod.mk.injEq] at h
        refine ⟨h.1, ?_⟩
        simpa [h.1, h.2.1, h.2.2] using ht.2
      · have h := split3_join3 (one3, t.1, t.2); simp only [split3, Prod.mk.injEq] at h; exact Prod.ext h.2.1 h.2.2
  rw [hbij]; decide

lemma left_of_le_36 {s : Finset V9} (h36 : (s ∩ Dset).card ≤ 36) :
    ((s ∩ Dset).card ≤ 40 ∧ ∀ u ⊆ s, u.card = 16 →
      (∀ x ∈ u, ∀ y ∈ u, ∀ z ∈ u, x + y + z ∈ u) → ((s \ u) ∩ Dset).card ≤ 36) ∨
    (s ∩ Dset).card = 50 ∧ (s = Aset ∨ s = Bset ∨ s = Cset) := by
  left
  refine ⟨by omega, fun u _ _ _ => ?_⟩
  have hsub : (s \ u) ∩ Dset ⊆ s ∩ Dset := Finset.inter_subset_inter_right Finset.sdiff_subset
  exact (Finset.card_le_card hsub).trans h36

lemma mem_image_p0_of_pos {s : Finset V9} (h : 0 < (s ∩ Aset).card) : one3 ∈ s.image p0 := by
  rcases Finset.card_pos.mp h with ⟨x, hx⟩
  rw [mem_inter, mem_Aset_iff] at hx
  exact mem_image.mpr ⟨x, hx.1, hx.2⟩

lemma mem_image_p1_of_pos {s : Finset V9} (h : 0 < (s ∩ Bset).card) : one3 ∈ s.image p1 := by
  rcases Finset.card_pos.mp h with ⟨x, hx⟩
  rw [mem_inter, mem_Bset_iff] at hx
  exact mem_image.mpr ⟨x, hx.1, hx.2⟩

lemma mem_image_p2_of_pos {s : Finset V9} (h : 0 < (s ∩ Cset).card) : one3 ∈ s.image p2 := by
  rcases Finset.card_pos.mp h with ⟨x, hx⟩
  rw [mem_inter, mem_Cset_iff] at hx
  exact mem_image.mpr ⟨x, hx.1, hx.2⟩

-- Main proof assuming sorted image sizes r0 ≤ r1 ≤ r2
lemma goalProp_sorted {s : Finset V9} (hs : isAff s)
    (h01 : (s.image p0).card ≤ (s.image p1).card)
    (h12 : (s.image p1).card ≤ (s.image p2).card) : GoalProp s := by
  have hr0 := aff_b3_card_cases (isAff_image p0 hs)
  have hr1 := aff_b3_card_cases (isAff_image p1 hs)
  have hr2 := aff_b3_card_cases (isAff_image p2 hs)
  have hmul := card_le_mul_images s
  have hA := card_A_le s hs
  have hB := card_B_le s hs
  have hC := card_C_le s hs
  have hDsum := card_D_le_sum s
  have hIE := incl_excl_D s
  have hABC1 := card_ABC_le_one s
  have hABC_AB : (s ∩ Aset ∩ Bset ∩ Cset).card ≤ (s ∩ Aset ∩ Bset).card :=
    Finset.card_le_card (fun x hx => (mem_inter.mp hx).1)
  have hABC_AC : (s ∩ Aset ∩ Bset ∩ Cset).card ≤ (s ∩ Aset ∩ Cset).card :=
    Finset.card_le_card (fun x hx => mem_inter.mpr ⟨(mem_inter.mp (mem_inter.mp hx).1).1, (mem_inter.mp hx).2⟩)
  have hABC_BC : (s ∩ Aset ∩ Bset ∩ Cset).card ≤ (s ∩ Bset ∩ Cset).card :=
    Finset.card_le_card (fun x hx => mem_inter.mpr ⟨mem_inter.mpr ⟨(mem_inter.mp (mem_inter.mp (mem_inter.mp hx).1).1).1, (mem_inter.mp (mem_inter.mp hx).1).2⟩, (mem_inter.mp hx).2⟩)
  constructor
  · -- Part 1: s.card = 32 → (s ∩ Dset).card ≤ 28
    intro hs32
    rw [hs32] at hmul hA hB hC
    rcases hr0 with hr0 | hr0 | hr0 | hr0 <;>
    rcases hr1 with hr1 | hr1 | hr1 | hr1 <;>
    rcases hr2 with hr2 | hr2 | hr2 | hr2 <;>
    simp only [hr0, hr1, hr2] at h01 h12 hmul hA hB hC
    all_goals try omega
    -- Remaining cases for s.card = 32:
    -- (1, 4, 8), (1, 8, 8), (2, 2, 8), (2, 4, 4)
    · -- (1, 4, 8)
      rcases hA with hA0 | hA32
      · omega
      · have hsA : s ⊆ Aset := by
          have heq : s ∩ Aset = s := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
          intro x hx; rw [← heq] at hx; exact (mem_inter.mp hx).2
        have hsubA := card_D_subset_A hsA
        rw [hs32] at hsubA
        have hprod : s.card = (s.image p0).card * (s.image p1).card * (s.image p2).card := by
          rw [hs32, hr0, hr1, hr2]
        have h2_in : one3 ∈ s.image p2 := by
          rw [Finset.eq_univ_of_card (s.image p2) (by rw [hr2, card_b3])]; exact mem_univ _
        have hC4 : (s ∩ Cset).card = 4 := by
          have := aff_card_eq_image_mul_fiber v9_add_self p2 hs h2_in
          rw [← inter_Cset_eq_filter, hs32, hr2] at this; omega
        rcases hB with hB0 | hB8
        · have hBC0 : (s ∩ Bset ∩ Cset).card = 0 := by
            have : (s ∩ Bset ∩ Cset).card ≤ (s ∩ Bset).card := Finset.card_le_card Finset.inter_subset_left
            omega
          omega
        · have h1_in : one3 ∈ s.image p1 := mem_image_p1_of_pos (by omega)
          have hBC1 : (s ∩ Bset ∩ Cset).card = 1 := by rw [prod3_card_BC hprod h1_in h2_in, hr0]
          omega
    · -- (1, 8, 8)
      rcases hA with hA0 | hA32
      · omega
      · have hsA : s ⊆ Aset := by
          have heq : s ∩ Aset = s := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
          intro x hx; rw [← heq] at hx; exact (mem_inter.mp hx).2
        have hsubA := card_D_subset_A hsA
        rw [hs32] at hsubA
        have h1_in : one3 ∈ s.image p1 := by
          rw [Finset.eq_univ_of_card (s.image p1) (by rw [hr1, card_b3])]; exact mem_univ _
        have h2_in : one3 ∈ s.image p2 := by
          rw [Finset.eq_univ_of_card (s.image p2) (by rw [hr2, card_b3])]; exact mem_univ _
        have hB4 : (s ∩ Bset).card = 4 := by
          have := aff_card_eq_image_mul_fiber v9_add_self p1 hs h1_in
          rw [← inter_Bset_eq_filter, hs32, hr1] at this; omega
        have hC4 : (s ∩ Cset).card = 4 := by
          have := aff_card_eq_image_mul_fiber v9_add_self p2 hs h2_in
          rw [← inter_Cset_eq_filter, hs32, hr2] at this; omega
        have hBC1 : (s ∩ Bset ∩ Cset).card ≤ 1 := by
          have : s ∩ Bset ∩ Cset = s ∩ Aset ∩ Bset ∩ Cset := by rw [Finset.inter_eq_left.mpr hsA]
          rw [this]; exact hABC1
        omega
    · -- (2, 2, 8)
      have hprod : s.card = (s.image p0).card * (s.image p1).card * (s.image p2).card := by
        rw [hs32, hr0, hr1, hr2]
      rcases hA with hA0 | hA16
      · omega
      · rcases hB with hB0 | hB16
        · omega
        · have hAB8 : (s ∩ Aset ∩ Bset).card = 8 := by
            rw [prod3_card_AB hprod (mem_image_p0_of_pos (by omega)) (mem_image_p1_of_pos (by omega)), hr2]
          omega
    · -- (2, 4, 4)
      have hprod : s.card = (s.image p0).card * (s.image p1).card * (s.image p2).card := by
        rw [hs32, hr0, hr1, hr2]
      rcases hA with hA0 | hA16
      · omega
      · rcases hB with hB0 | hB8
        · omega
        · have hAB4 : (s ∩ Aset ∩ Bset).card = 4 := by
            rw [prod3_card_AB hprod (mem_image_p0_of_pos (by omega)) (mem_image_p1_of_pos (by omega)), hr2]
          omega
  · -- Part 2: s.card = 64
    intro hs64
    rw [hs64] at hmul hA hB hC
    rcases hr0 with hr0 | hr0 | hr0 | hr0 <;>
    rcases hr1 with hr1 | hr1 | hr1 | hr1 <;>
    rcases hr2 with hr2 | hr2 | hr2 | hr2 <;>
    simp only [hr0, hr1, hr2] at h01 h12 hmul hA hB hC
    all_goals try omega
    all_goals try exact left_of_le_36 (by omega)
    -- Remaining cases for s.card = 64:
    -- (1, 8, 8), (2, 4, 8), (2, 8, 8), (4, 4, 4), (4, 4, 8)
    · -- (1, 8, 8)
      rcases hA with hA0 | hA64
      · exact left_of_le_36 (by omega)
      · have hsA : s = Aset := by
          have hs_sub : s ⊆ Aset := by
            have heq : s ∩ Aset = s := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
            intro x hx; rw [← heq] at hx; exact (mem_inter.mp hx).2
          exact Finset.eq_of_subset_of_card_le hs_sub (by rw [hs64, card_Aset])
        right
        exact ⟨by rw [hsA, card_Aset_inter_Dset], Or.inl hsA⟩
    · -- (2, 4, 8)
      have hprod : s.card = (s.image p0).card * (s.image p1).card * (s.image p2).card := by
        rw [hs64, hr0, hr1, hr2]
      rcases hA with hA0 | hA32
      · exact left_of_le_36 (by omega)
      · have h0_in : one3 ∈ s.image p0 := mem_image_p0_of_pos (by omega)
        have h2_in : one3 ∈ s.image p2 := by
          rw [Finset.eq_univ_of_card (s.image p2) (by rw [hr2, card_b3])]; exact mem_univ _
        have hAC4 : (s ∩ Aset ∩ Cset).card = 4 := by rw [prod3_card_AC hprod h0_in h2_in, hr1]
        rcases hB with hB0 | hB16
        · exact left_of_le_36 (by omega)
        · have hAB8 : (s ∩ Aset ∩ Bset).card = 8 := by
            rw [prod3_card_AB hprod h0_in (mem_image_p1_of_pos (by omega)), hr2]
          exact left_of_le_36 (by omega)
    · -- (2, 8, 8)
      rcases hA with hA0 | hA32
      · exact left_of_le_36 (by omega)
      · have h0_in : one3 ∈ s.image p0 := mem_image_p0_of_pos (by omega)
        have h1_in : one3 ∈ s.image p1 := by
          rw [Finset.eq_univ_of_card (s.image p1) (by rw [hr1, card_b3])]; exact mem_univ _
        have h2_in : one3 ∈ s.image p2 := by
          rw [Finset.eq_univ_of_card (s.image p2) (by rw [hr2, card_b3])]; exact mem_univ _
        have hp01_b := card_p01_bounds s
        rw [hr0, hr1] at hp01_b
        have hp01_dvd := aff_b3x_card_dvd (isAff_image p01 hs)
        have hr01_cases : (s.image p01).card = 8 ∨ (s.image p01).card = 16 := by
          rcases hp01_dvd with ⟨k, hk⟩
          have : (s.image p01).card ≤ 16 := by omega
          have : 8 ≤ (s.image p01).card := by omega
          interval_cases (s.image p01).card <;> omega
        have hp02_b := card_p02_bounds s
        rw [hr0, hr2] at hp02_b
        have hp02_dvd := aff_b3x_card_dvd (isAff_image p02 hs)
        have hr02_cases : (s.image p02).card = 8 ∨ (s.image p02).card = 16 := by
          rcases hp02_dvd with ⟨k, hk⟩
          have : (s.image p02).card ≤ 16 := by omega
          have : 8 ≤ (s.image p02).card := by omega
          interval_cases (s.image p02).card <;> omega
        rcases hr01_cases with hr01_8 | hr01_16
        · have heq01 : s.card = (s.image p01).card * 8 := by rw [hs64, hr01_8]
          have hD_eq := prod01_card_D heq01
          rw [hr01_8] at hD_eq
          let T := s.image p01
          have hT_aff : isAff T := isAff_image p01 hs
          have hT_fst : (T.filter (fun q => q.1 = one3)).card = 4 := by
            have himg : T.image Prod.fst = s.image p0 := by ext y; simp [T]
            have h := aff_card_eq_image_mul_fiber b3x_add_self (AddMonoidHom.fst B3 B3) hT_aff (himg ▸ h0_in)
            change T.card = (T.image Prod.fst).card * (T.filter (fun q => q.1 = one3)).card at h
            rw [himg, hr0] at h; change (s.image p01).card = _ at h; omega
          have hT_snd : (T.filter (fun q => q.2 = one3)).card = 1 := by
            have himg : T.image Prod.snd = s.image p1 := by ext y; simp [T]
            have h := aff_card_eq_image_mul_fiber b3x_add_self (AddMonoidHom.snd B3 B3) hT_aff (himg ▸ h1_in)
            change T.card = (T.image Prod.snd).card * (T.filter (fun q => q.2 = one3)).card at h
            rw [himg, hr1] at h; change (s.image p01).card = _ at h; omega
          have hE_eq : (T.filter (fun q => (decide (q.1 = one3) ^^ decide (q.2 = one3)) = true)).card +
              2 * (T.filter (fun q => q.1 = one3 ∧ q.2 = one3)).card =
              (T.filter (fun q => q.1 = one3)).card + (T.filter (fun q => q.2 = one3)).card := by
            simp only [Finset.card_filter, Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun q _ => ?_
            by_cases hq1 : q.1 = one3 <;> by_cases hq2 : q.2 = one3 <;> simp [hq1, hq2]
          have h11_le : (T.filter (fun q => q.1 = one3 ∧ q.2 = one3)).card ≤ 1 := by
            have : T.filter (fun q => q.1 = one3 ∧ q.2 = one3) ⊆ {(one3, one3)} := by
              intro q hq; rw [mem_filter] at hq; rw [mem_singleton]; exact Prod.ext hq.2.1 hq.2.2
            exact (Finset.card_le_card this).trans (by simp)
          dsimp only [T] at hT_fst hT_snd hE_eq h11_le
          by_cases h11 : ((s.image p01).filter (fun q => q.1 = one3 ∧ q.2 = one3)).card = 1
          · exact left_of_le_36 (by omega)
          · have hEc : ((s.image p01).filter (fun q => (decide (q.1 = one3) ^^ decide (q.2 = one3)) = true)).card = 5 := by omega
            left
            refine ⟨by omega, fun u hus hu16 huaff => ?_⟩
            have hu_ne : u.Nonempty := Finset.card_pos.mp (by omega)
            have hu2 := prod01_sub_u_ge_two ⟨hu_ne, huaff⟩ hus hu16 hr01_8 hEc
            have hpart : ((s \ u) ∩ Dset).card + (u ∩ Dset).card = (s ∩ Dset).card := by
              rw [← Finset.card_union_of_disjoint]
              · congr 1; ext x; simp only [mem_union, mem_inter, mem_sdiff]
                constructor
                · rintro (⟨⟨hx, _⟩, hd⟩ | ⟨hxu, hd⟩); exact ⟨hx, hd⟩; exact ⟨hus hxu, hd⟩
                · rintro ⟨hx, hd⟩; by_cases hxu : x ∈ u; exact Or.inr ⟨hxu, hd⟩; exact Or.inl ⟨⟨hx, hxu⟩, hd⟩
              · rw [Finset.disjoint_left]; intro x hx1 hx2; simp only [mem_inter, mem_sdiff] at hx1 hx2; exact hx1.1.2 hx2.1
            omega
        · rcases hr02_cases with hr02_8 | hr02_16
          · -- Symmetric via swap12
            let s' := s.image swap12
            have hs' : isAff s' := isAff_image swap12 hs
            have hs'64 : s'.card = 64 := by
              rw [Finset.card_image_of_injective s (Function.LeftInverse.injective swap12_invol), hs64]
            have hr01'_8 : (s'.image p01).card = 8 := by
              have : s'.image p01 = s.image p02 := by
                rw [Finset.image_image]; congr 1; funext x
                simp only [Function.comp_apply, p01_apply, p02_apply]
                exact Prod.ext (swap12_p x).1 (swap12_p x).2.1
              rw [this, hr02_8]
            have hsw := swap12_images s
            have heq01' : s'.card = (s'.image p01).card * 8 := by rw [hs'64, hr01'_8]
            have hD_eq := prod01_card_D heq01'
            rw [hr01'_8] at hD_eq
            let T := s'.image p01
            have hT_aff : isAff T := isAff_image p01 hs'
            have hT_fst : (T.filter (fun q => q.1 = one3)).card = 4 := by
              have himg : T.image Prod.fst = s'.image p0 := by ext y; simp [T]
              have h0'_in : one3 ∈ s'.image p0 := by
                rw [Finset.image_image]
                have : (p0 ∘ swap12) = p0 := by funext x; exact (swap12_p x).1
                rw [this]; exact h0_in
              have h := aff_card_eq_image_mul_fiber b3x_add_self (AddMonoidHom.fst B3 B3) hT_aff (himg ▸ h0'_in)
              change T.card = (T.image Prod.fst).card * (T.filter (fun q => q.1 = one3)).card at h
              rw [himg, hsw.1, hr0] at h; change (s'.image p01).card = _ at h; omega
            have hT_snd : (T.filter (fun q => q.2 = one3)).card = 1 := by
              have himg : T.image Prod.snd = s'.image p1 := by ext y; simp [T]
              have h1'_in : one3 ∈ s'.image p1 := by
                rw [Finset.eq_univ_of_card (s'.image p1) (by rw [hsw.2.1, hr2, card_b3])]; exact mem_univ _
              have h := aff_card_eq_image_mul_fiber b3x_add_self (AddMonoidHom.snd B3 B3) hT_aff (himg ▸ h1'_in)
              change T.card = (T.image Prod.snd).card * (T.filter (fun q => q.2 = one3)).card at h
              rw [himg, hsw.2.1, hr2] at h; change (s'.image p01).card = _ at h; omega
            have hE_eq : (T.filter (fun q => (decide (q.1 = one3) ^^ decide (q.2 = one3)) = true)).card +
                2 * (T.filter (fun q => q.1 = one3 ∧ q.2 = one3)).card =
                (T.filter (fun q => q.1 = one3)).card + (T.filter (fun q => q.2 = one3)).card := by
              simp only [Finset.card_filter, Finset.mul_sum, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun q _ => ?_
              by_cases hq1 : q.1 = one3 <;> by_cases hq2 : q.2 = one3 <;> simp [hq1, hq2]
            have h11_le : (T.filter (fun q => q.1 = one3 ∧ q.2 = one3)).card ≤ 1 := by
              have : T.filter (fun q => q.1 = one3 ∧ q.2 = one3) ⊆ {(one3, one3)} := by
                intro q hq; rw [mem_filter] at hq; rw [mem_singleton]; exact Prod.ext hq.2.1 hq.2.2
              exact (Finset.card_le_card this).trans (by simp)
            have hG' : ((s' ∩ Dset).card ≤ 40 ∧ ∀ u ⊆ s', u.card = 16 →
                (∀ x ∈ u, ∀ y ∈ u, ∀ z ∈ u, x + y + z ∈ u) → ((s' \ u) ∩ Dset).card ≤ 36) ∨
              (s' ∩ Dset).card = 50 ∧ (s' = Aset ∨ s' = Bset ∨ s' = Cset) := by
              dsimp only [T] at hT_fst hT_snd hE_eq h11_le
              by_cases h11 : ((s'.image p01).filter (fun q => q.1 = one3 ∧ q.2 = one3)).card = 1
              · exact left_of_le_36 (by omega)
              · have hEc : ((s'.image p01).filter (fun q => (decide (q.1 = one3) ^^ decide (q.2 = one3)) = true)).card = 5 := by omega
                left
                refine ⟨by omega, fun u hus hu16 huaff => ?_⟩
                have hu_ne : u.Nonempty := Finset.card_pos.mp (by omega)
                have hu2 := prod01_sub_u_ge_two ⟨hu_ne, huaff⟩ hus hu16 hr01'_8 hEc
                have hpart : ((s' \ u) ∩ Dset).card + (u ∩ Dset).card = (s' ∩ Dset).card := by
                  rw [← Finset.card_union_of_disjoint]
                  · congr 1; ext x; simp only [mem_union, mem_inter, mem_sdiff]
                    constructor
                    · rintro (⟨⟨hx, _⟩, hd⟩ | ⟨hxu, hd⟩); exact ⟨hx, hd⟩; exact ⟨hus hxu, hd⟩
                    · rintro ⟨hx, hd⟩; by_cases hxu : x ∈ u; exact Or.inr ⟨hxu, hd⟩; exact Or.inl ⟨⟨hx, hxu⟩, hd⟩
                  · rw [Finset.disjoint_left]; intro x hx1 hx2; simp only [mem_inter, mem_sdiff] at hx1 hx2; exact hx1.1.2 hx2.1
                omega
            have hG_full : GoalProp s' := ⟨fun h => by omega, fun _ => hG'⟩
            exact (goalProp_of_invol swap12 swap12_invol swap12_mem_D swap12_ABC hG_full).2 hs64
          · -- BOTH r01 = 16 and r02 = 16
            have h01_full : s.image p01 = (s.image p0) ×ˢ (s.image p1) := by
              refine Finset.eq_of_subset_of_card_le ?_ ?_
              · intro t ht; rcases mem_image.mp ht with ⟨x, hx, rfl⟩
                exact mem_product.mpr ⟨mem_image_of_mem p0 hx, mem_image_of_mem p1 hx⟩
              · rw [Finset.card_product, hr0, hr1, hr01_16]
            have h02_full : s.image p02 = (s.image p0) ×ˢ (s.image p2) := by
              refine Finset.eq_of_subset_of_card_le ?_ ?_
              · intro t ht; rcases mem_image.mp ht with ⟨x, hx, rfl⟩
                exact mem_product.mpr ⟨mem_image_of_mem p0 hx, mem_image_of_mem p2 hx⟩
              · rw [Finset.card_product, hr0, hr2, hr02_16]
            have hAB4 : (s ∩ Aset ∩ Bset).card = 4 := by
              have hmem : (one3, one3) ∈ s.image p01 := by rw [h01_full]; exact mem_product.mpr ⟨h0_in, h1_in⟩
              have h := aff_card_eq_image_mul_fiber v9_add_self p01 hs hmem
              rw [← inter_AB_eq_filter, hs64, hr01_16] at h; omega
            have hAC4 : (s ∩ Aset ∩ Cset).card = 4 := by
              have hmem : (one3, one3) ∈ s.image p02 := by rw [h02_full]; exact mem_product.mpr ⟨h0_in, h2_in⟩
              have h := aff_card_eq_image_mul_fiber v9_add_self p02 hs hmem
              rw [← inter_AC_eq_filter, hs64, hr02_16] at h; omega
            exact left_of_le_36 (by omega)
    · -- (4, 4, 4)
      have hprod : s.card = (s.image p0).card * (s.image p1).card * (s.image p2).card := by
        rw [hs64, hr0, hr1, hr2]
      rcases hA with hA0 | hA16
      · exact left_of_le_36 (by omega)
      · rcases hB with hB0 | hB16
        · exact left_of_le_36 (by omega)
        · have hAB4 : (s ∩ Aset ∩ Bset).card = 4 := by
            rw [prod3_card_AB hprod (mem_image_p0_of_pos (by omega)) (mem_image_p1_of_pos (by omega)), hr2]
          rcases hC with hC0 | hC16
          · exact left_of_le_36 (by omega)
          · have hAC4 : (s ∩ Aset ∩ Cset).card = 4 := by
              rw [prod3_card_AC hprod (mem_image_p0_of_pos (by omega)) (mem_image_p2_of_pos (by omega)), hr1]
            have hBC4 : (s ∩ Bset ∩ Cset).card = 4 := by
              rw [prod3_card_BC hprod (mem_image_p1_of_pos (by omega)) (mem_image_p2_of_pos (by omega)), hr0]
            exact left_of_le_36 (by omega)
    · -- (4, 4, 8)
      rcases hA with hA0 | hA16
      · exact left_of_le_36 (by omega)
      · rcases hB with hB0 | hB16
        · exact left_of_le_36 (by omega)
        · have hp01_b := card_p01_bounds s
          rw [hr0, hr1] at hp01_b
          have hp01_m := card_le_p01_mul_p2 s
          rw [hs64, hr2] at hp01_m
          have hp01_dvd := aff_b3x_card_dvd (isAff_image p01 hs)
          have hr01_cases : (s.image p01).card = 8 ∨ (s.image p01).card = 16 := by
            rcases hp01_dvd with ⟨k, hk⟩
            have : (s.image p01).card ≤ 16 := by omega
            have : 8 ≤ (s.image p01).card := by omega
            interval_cases (s.image p01).card <;> omega
          have h0_in : one3 ∈ s.image p0 := mem_image_p0_of_pos (by omega)
          have h1_in : one3 ∈ s.image p1 := mem_image_p1_of_pos (by omega)
          rcases hr01_cases with hr01_8 | hr01_16
          · have heq01 : s.card = (s.image p01).card * 8 := by rw [hs64, hr01_8]
            have hD_eq := prod01_card_D heq01
            let T := s.image p01
            have hT_aff : isAff T := isAff_image p01 hs
            have hT_fst : (T.filter (fun q => q.1 = one3)).card = 2 := by
              have himg : T.image Prod.fst = s.image p0 := by ext y; simp [T]
              have h := aff_card_eq_image_mul_fiber b3x_add_self (AddMonoidHom.fst B3 B3) hT_aff (himg ▸ h0_in)
              change T.card = (T.image Prod.fst).card * (T.filter (fun q => q.1 = one3)).card at h
              rw [himg, hr0] at h; change (s.image p01).card = _ at h; omega
            have hT_snd : (T.filter (fun q => q.2 = one3)).card = 2 := by
              have himg : T.image Prod.snd = s.image p1 := by ext y; simp [T]
              have h := aff_card_eq_image_mul_fiber b3x_add_self (AddMonoidHom.snd B3 B3) hT_aff (himg ▸ h1_in)
              change T.card = (T.image Prod.snd).card * (T.filter (fun q => q.2 = one3)).card at h
              rw [himg, hr1] at h; change (s.image p01).card = _ at h; omega
            have hE_le : (T.filter (fun q => (decide (q.1 = one3) ^^ decide (q.2 = one3)) = true)).card ≤
                (T.filter (fun q => q.1 = one3)).card + (T.filter (fun q => q.2 = one3)).card := by
              have hsub : T.filter (fun q => (decide (q.1 = one3) ^^ decide (q.2 = one3)) = true) ⊆
                  T.filter (fun q => q.1 = one3) ∪ T.filter (fun q => q.2 = one3) := by
                intro q hq; rw [mem_filter] at hq; rw [mem_union, mem_filter, mem_filter]
                by_cases h1 : q.1 = one3
                · exact Or.inl ⟨hq.1, h1⟩
                · right; refine ⟨hq.1, ?_⟩
                  by_contra h2; simp [h1, h2] at hq
              exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
            dsimp only [T] at hT_fst hT_snd hE_le
            exact left_of_le_36 (by omega)
          · have h01_full : s.image p01 = (s.image p0) ×ˢ (s.image p1) := by
              refine Finset.eq_of_subset_of_card_le ?_ ?_
              · intro t ht; rcases mem_image.mp ht with ⟨x, hx, rfl⟩
                exact mem_product.mpr ⟨mem_image_of_mem p0 hx, mem_image_of_mem p1 hx⟩
              · rw [Finset.card_product, hr0, hr1, hr01_16]
            have hAB4 : (s ∩ Aset ∩ Bset).card = 4 := by
              have hmem : (one3, one3) ∈ s.image p01 := by rw [h01_full]; exact mem_product.mpr ⟨h0_in, h1_in⟩
              have h := aff_card_eq_image_mul_fiber v9_add_self p01 hs hmem
              rw [← inter_AB_eq_filter, hs64, hr01_16] at h; omega
            exact left_of_le_36 (by omega)

-- Unsorted wrapper: sort (r0, r1, r2) using swap01 and swap12
lemma goalProp_of_le01 {s : Finset V9} (hs : isAff s)
    (h01 : (s.image p0).card ≤ (s.image p1).card) : GoalProp s := by
  by_cases h12 : (s.image p1).card ≤ (s.image p2).card
  · exact goalProp_sorted hs h01 h12
  · let s1 := s.image swap12
    have hs1 : isAff s1 := isAff_image swap12 hs
    have hsw1 := swap12_images s
    apply goalProp_of_invol swap12 swap12_invol swap12_mem_D swap12_ABC
    by_cases h02 : (s.image p0).card ≤ (s.image p2).card
    · exact goalProp_sorted hs1 (by rw [hsw1.1, hsw1.2.1]; exact h02) (by rw [hsw1.2.1, hsw1.2.2]; omega)
    · let s2 := s1.image swap01
      have hs2 : isAff s2 := isAff_image swap01 hs1
      have hsw2 := swap01_images s1
      apply goalProp_of_invol swap01 swap01_invol swap01_mem_D swap01_ABC
      exact goalProp_sorted hs2
        (by rw [hsw2.1, hsw2.2.1, hsw1.2.1, hsw1.1]; omega)
        (by rw [hsw2.2.1, hsw2.2.2, hsw1.1, hsw1.2.2]; exact h01)

lemma goalProp_all {s : Finset V9} (hs : isAff s) : GoalProp s := by
  by_cases h01 : (s.image p0).card ≤ (s.image p1).card
  · exact goalProp_of_le01 hs h01
  · apply goalProp_of_invol swap01 swap01_invol swap01_mem_D swap01_ABC
    have hsw := swap01_images s
    exact goalProp_of_le01 (isAff_image swap01 hs) (by rw [hsw.1, hsw.2.1]; omega)

end AffineCubic3216

open Finset in
theorem task_3216cd33a4c5 :
    let V := Fin 9 → ZMod 2
    let D := univ.filter fun x : V ↦ x 0*x 1*x 2 + x 3*x 4*x 5 + x 6*x 7*x 8 ≠ 0
    let A := univ.filter fun x : V ↦ x 0 = 1 ∧ x 1 = 1 ∧ x 2 = 1
    let B := univ.filter fun x : V ↦ x 3 = 1 ∧ x 4 = 1 ∧ x 5 = 1
    let C := univ.filter fun x : V ↦ x 6 = 1 ∧ x 7 = 1 ∧ x 8 = 1
    ∀ s : Finset V, s.Nonempty → (∀ x ∈ s, ∀ y ∈ s, ∀ z ∈ s, x+y+z ∈ s) →
      (s.card = 32 → (s ∩ D).card ≤ 28) ∧
      (s.card = 64 →
        ((s ∩ D).card ≤ 40 ∧ ∀ u ⊆ s, u.card = 16 →
          (∀ x ∈ u, ∀ y ∈ u, ∀ z ∈ u, x+y+z ∈ u) → ((s \ u) ∩ D).card ≤ 36) ∨
        (s ∩ D).card = 50 ∧ (s = A ∨ s = B ∨ s = C)) := by
  intro V D A B C s hne haff
  exact AffineCubic3216.goalProp_all ⟨hne, haff⟩

