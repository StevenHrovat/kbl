import Mathlib

/-!
# Overlap floor in t: rank boundaries and double-counting toward pnp row bfc7eefc74d0

Row bfc7eefc74d0 "OVERLAP FLOOR IN t" (L3 t2 r1 180p), statement read from `og --hub pnp show bfc7eefc74d0`:
  ∃ C : ℕ, ∀ (q r s t : ℕ) (f g : Fin r → Fin q → Fin q → ℚ) (h k : Fin s → Fin q → Fin q → ℚ),
    (∀ x y : Fin q, (Finset.univ.filter fun i : Fin r => f i x y ≠ 0 ∨ g i x y ≠ 0).card
      + (Finset.univ.filter fun j : Fin s => h j y x ≠ 0 ∨ k j x y ≠ 0).card ≤ t) →
    (∀ a b c d : Fin q, (∑ i, f i a b * g i c d) + (∑ j, h j b c * k j a d) = if a = c ∧ b = d then 1 else 0) →
    (q : ℤ) ^ 4 ≤ (C : ℤ) * (t : ℤ) ^ C * ((r : ℤ) + s) ^ 3

This brick extends `OverlapFloorSupport.lean` (brick 2iq) with off-diagonal rank and double-counting bounds:
- `card_le_of_left_inv_linear`: if `R ∘ₗ L = id` for ℚ-linear maps between `α → ℚ` and `β → ℚ`, then `|α| ≤ |β|`.
- `q_le_r_add_s`: fixing any diagonal slice `b = d` factors `I_q` through `Fin r ⊕ Fin s`, forcing `q ≤ r + s`.
- `q_sq_le_r_of_s_eq_zero`: when `s = 0`, `I_{q²}` factors through `Fin r`, forcing `q^2 ≤ r`.
- `q_sq_le_s_of_r_eq_zero`: when `r = 0`, the swapped `q² × q²` identity factors through `Fin s`, forcing `q^2 ≤ s`.
- `overlapFloor_of_s_eq_zero` and `overlapFloor_of_r_eq_zero`: the exact `bfc7eefc74d0` bound holds for every `C ≥ 1`
  on both pure-split boundaries (`s = 0` or `r = 0`).
- `sum_support_le_t_mul_q_sq`: double-counting the per-cell overlap cap `t` over `Fin q × Fin q` gives
  `∑ i, |supp(f i) ∪ supp(g i)| + ∑ j, |supp(h jᵀ) ∪ supp(k j)| ≤ t * q^2`.

Open step, named: the mixed case (`r ≥ 1`, `s ≥ 1`, `t ≥ 1`) of `q^4 ≤ C * t^C * (r + s)^3` stays open.

No sorry, no new axioms.
-/

namespace OverlapFloorRank

/-- If `(α → ℚ)` retracts onto `(β → ℚ)` via ℚ-linear maps, then `|α| ≤ |β|`. -/
lemma card_le_of_left_inv_linear {α β : Type*} [Fintype α] [Fintype β]
    (L : (α → ℚ) →ₗ[ℚ] (β → ℚ)) (R : (β → ℚ) →ₗ[ℚ] (α → ℚ))
    (hRL : ∀ v, R (L v) = v) :
    Fintype.card α ≤ Fintype.card β := by
  have hinj : Function.Injective L := Function.LeftInverse.injective hRL
  have hrank := LinearMap.finrank_le_finrank_of_injective hinj
  simpa [Module.finrank_pi] using hrank

/-- Fixing a slice `b = d` gives a rank-`(r + s)` factorization of `I_q`, so `q ≤ r + s`. -/
theorem q_le_r_add_s {q r s : ℕ}
    {f g : Fin r → Fin q → Fin q → ℚ} {h k : Fin s → Fin q → Fin q → ℚ}
    (hid : ∀ a b c d : Fin q,
      (∑ i, f i a b * g i c d) + (∑ j, h j b c * k j a d) =
        if a = c ∧ b = d then 1 else 0) :
    q ≤ r + s := by
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · exact Nat.zero_le _
  let b₀ : Fin q := ⟨0, hq⟩
  let L : (Fin q → ℚ) →ₗ[ℚ] (Fin r ⊕ Fin s → ℚ) :=
    { toFun := fun v x => match x with
        | Sum.inl i => ∑ c : Fin q, g i c b₀ * v c
        | Sum.inr j => ∑ c : Fin q, h j b₀ c * v c
      map_add' := fun u v => by
        ext x; cases x <;> simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun t v => by
        ext x; cases x <;> simp [mul_left_comm, Finset.mul_sum] }
  let R : (Fin r ⊕ Fin s → ℚ) →ₗ[ℚ] (Fin q → ℚ) :=
    { toFun := fun w a =>
        (∑ i : Fin r, f i a b₀ * w (Sum.inl i)) + (∑ j : Fin s, k j a b₀ * w (Sum.inr j))
      map_add' := fun u v => by
        ext a; simp [mul_add, Finset.sum_add_distrib]; ring
      map_smul' := fun t v => by
        ext a; simp [mul_left_comm, Finset.mul_sum, mul_add] }
  have hRL : ∀ v, R (L v) = v := by
    intro v
    ext a
    simp only [L, R, LinearMap.coe_mk, AddHom.coe_mk]
    have h1 : (∑ i : Fin r, f i a b₀ * ∑ c : Fin q, g i c b₀ * v c) =
        ∑ c : Fin q, (∑ i : Fin r, f i a b₀ * g i c b₀) * v c := by
      simp_rw [Finset.mul_sum, ← mul_assoc]
      rw [Finset.sum_comm]
      simp_rw [Finset.sum_mul]
    have h2 : (∑ j : Fin s, k j a b₀ * ∑ c : Fin q, h j b₀ c * v c) =
        ∑ c : Fin q, (∑ j : Fin s, h j b₀ c * k j a b₀) * v c := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      simp_rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun j _ => ?_
      ring
    rw [h1, h2, ← Finset.sum_add_distrib]
    have h3 : ∀ c : Fin q,
        (∑ i : Fin r, f i a b₀ * g i c b₀) * v c + (∑ j : Fin s, h j b₀ c * k j a b₀) * v c =
        (if a = c then 1 else 0) * v c := by
      intro c
      rw [← add_mul, hid a b₀ c b₀]
      simp
    simp_rw [h3]
    simp
  have hcard := card_le_of_left_inv_linear L R hRL
  simpa [Fintype.card_sum] using hcard

/-- Pure first split (`s = 0`): `I_{q²}` factors through `Fin r`, so `q^2 ≤ r`. -/
theorem q_sq_le_r_of_s_eq_zero {q r : ℕ}
    {f g : Fin r → Fin q → Fin q → ℚ} {h k : Fin 0 → Fin q → Fin q → ℚ}
    (hid : ∀ a b c d : Fin q,
      (∑ i, f i a b * g i c d) + (∑ j, h j b c * k j a d) =
        if a = c ∧ b = d then 1 else 0) :
    q ^ 2 ≤ r := by
  let L : (Fin q × Fin q → ℚ) →ₗ[ℚ] (Fin r → ℚ) :=
    { toFun := fun v i => ∑ p : Fin q × Fin q, g i p.1 p.2 * v p
      map_add' := fun u v => by ext i; simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun t v => by ext i; simp [mul_left_comm, Finset.mul_sum] }
  let R : (Fin r → ℚ) →ₗ[ℚ] (Fin q × Fin q → ℚ) :=
    { toFun := fun w p => ∑ i : Fin r, f i p.1 p.2 * w i
      map_add' := fun u v => by ext p; simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun t v => by ext p; simp [mul_left_comm, Finset.mul_sum] }
  have hRL : ∀ v, R (L v) = v := by
    intro v
    ext ⟨a, b⟩
    simp only [L, R, LinearMap.coe_mk, AddHom.coe_mk]
    simp_rw [Finset.mul_sum, ← mul_assoc]
    rw [Finset.sum_comm]
    have hstep : ∀ p : Fin q × Fin q,
        (∑ i : Fin r, f i a b * g i p.1 p.2 * v p) = (if (a, b) = p then 1 else 0) * v p := by
      rintro ⟨c, d⟩
      rw [← Finset.sum_mul]
      have hd := hid a b c d
      simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero] at hd
      rw [hd]
      simp [Prod.mk.injEq]
    simp_rw [hstep]
    simp
  have hcard := card_le_of_left_inv_linear L R hRL
  simpa [Fintype.card_prod, sq] using hcard

/-- Pure second split (`r = 0`): the swapped `q² × q²` identity factors through `Fin s`, so `q^2 ≤ s`. -/
theorem q_sq_le_s_of_r_eq_zero {q s : ℕ}
    {f g : Fin 0 → Fin q → Fin q → ℚ} {h k : Fin s → Fin q → Fin q → ℚ}
    (hid : ∀ a b c d : Fin q,
      (∑ i, f i a b * g i c d) + (∑ j, h j b c * k j a d) =
        if a = c ∧ b = d then 1 else 0) :
    q ^ 2 ≤ s := by
  let L : (Fin q × Fin q → ℚ) →ₗ[ℚ] (Fin s → ℚ) :=
    { toFun := fun v j => ∑ p : Fin q × Fin q, h j p.1 p.2 * v (p.2, p.1)
      map_add' := fun u v => by ext j; simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun t v => by ext j; simp [mul_left_comm, Finset.mul_sum] }
  let R : (Fin s → ℚ) →ₗ[ℚ] (Fin q × Fin q → ℚ) :=
    { toFun := fun w p => ∑ j : Fin s, k j p.1 p.2 * w j
      map_add' := fun u v => by ext p; simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun t v => by ext p; simp [mul_left_comm, Finset.mul_sum] }
  have hRL : ∀ v, R (L v) = v := by
    intro v
    ext ⟨a, d⟩
    simp only [L, R, LinearMap.coe_mk, AddHom.coe_mk]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    have hstep : ∀ p : Fin q × Fin q,
        (∑ j : Fin s, k j a d * (h j p.1 p.2 * v (p.2, p.1))) =
        (if (a, d) = (p.2, p.1) then 1 else 0) * v (p.2, p.1) := by
      rintro ⟨b, c⟩
      have hd := hid a b c d
      simp only [Finset.univ_eq_empty, Finset.sum_empty, zero_add] at hd
      have hcomm : (∑ j : Fin s, k j a d * (h j b c * v (c, b))) =
          (∑ j : Fin s, h j b c * k j a d) * v (c, b) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => ?_
        ring
      rw [hcomm, hd]
      simp [Prod.mk.injEq, eq_comm]
    simp_rw [hstep]
    have hsum : (∑ p : Fin q × Fin q, (if (a, d) = (p.2, p.1) then (1 : ℚ) else 0) * v (p.2, p.1)) =
        v (a, d) := by
      rw [Finset.sum_eq_single (d, a)]
      · simp
      · rintro ⟨b, c⟩ _ hne
        have : ¬ ((a, d) = (c, b)) := by
          intro heq
          apply hne
          cases heq
          rfl
        simp [this]
      · intro hmem
        exact absurd (Finset.mem_univ _) hmem
    exact hsum
  have hcard := card_le_of_left_inv_linear L R hRL
  simpa [Fintype.card_prod, sq] using hcard

private lemma one_le_t_of_pos {q r s t : ℕ}
    {f g : Fin r → Fin q → Fin q → ℚ} {h k : Fin s → Fin q → Fin q → ℚ}
    (hq : 0 < q)
    (hov : ∀ x y : Fin q,
      (Finset.univ.filter fun i : Fin r => f i x y ≠ 0 ∨ g i x y ≠ 0).card +
      (Finset.univ.filter fun j : Fin s => h j y x ≠ 0 ∨ k j x y ≠ 0).card ≤ t)
    (hid : ∀ a b c d : Fin q,
      (∑ i, f i a b * g i c d) + (∑ j, h j b c * k j a d) =
        if a = c ∧ b = d then 1 else 0) :
    1 ≤ t := by
  let a : Fin q := ⟨0, hq⟩
  have h1 : (∃ i : Fin r, f i a a ≠ 0 ∨ g i a a ≠ 0) ∨
      (∃ j : Fin s, h j a a ≠ 0 ∨ k j a a ≠ 0) := by
    by_contra hcon
    push Not at hcon
    have hd := hid a a a a
    simp only [and_self, ite_true] at hd
    have e1 : (∑ i : Fin r, f i a a * g i a a) = 0 :=
      Finset.sum_eq_zero fun i _ => by simp [(hcon.1 i).1]
    have e2 : (∑ j : Fin s, h j a a * k j a a) = 0 :=
      Finset.sum_eq_zero fun j _ => by simp [(hcon.2 j).1]
    rw [e1, e2, add_zero] at hd
    exact zero_ne_one hd
  have hc : 1 ≤ (Finset.univ.filter fun i : Fin r => f i a a ≠ 0 ∨ g i a a ≠ 0).card +
      (Finset.univ.filter fun j : Fin s => h j a a ≠ 0 ∨ k j a a ≠ 0).card := by
    rcases h1 with ⟨i, hi⟩ | ⟨j, hj⟩
    · have : 0 < (Finset.univ.filter fun i : Fin r => f i a a ≠ 0 ∨ g i a a ≠ 0).card :=
        Finset.card_pos.mpr ⟨i, by simp [hi]⟩
      omega
    · have : 0 < (Finset.univ.filter fun j : Fin s => h j a a ≠ 0 ∨ k j a a ≠ 0).card :=
        Finset.card_pos.mpr ⟨j, by simp [hj]⟩
      omega
  exact le_trans hc (hov a a)

/-- The `bfc7eefc74d0` bound holds for every `C ≥ 1` on the pure first-split boundary `s = 0`. -/
theorem overlapFloor_of_s_eq_zero {q r t C : ℕ} (hC : 1 ≤ C)
    {f g : Fin r → Fin q → Fin q → ℚ} {h k : Fin 0 → Fin q → Fin q → ℚ}
    (hov : ∀ x y : Fin q,
      (Finset.univ.filter fun i : Fin r => f i x y ≠ 0 ∨ g i x y ≠ 0).card +
      (Finset.univ.filter fun j : Fin 0 => h j y x ≠ 0 ∨ k j x y ≠ 0).card ≤ t)
    (hid : ∀ a b c d : Fin q,
      (∑ i, f i a b * g i c d) + (∑ j, h j b c * k j a d) =
        if a = c ∧ b = d then 1 else 0) :
    (q : ℤ) ^ 4 ≤ (C : ℤ) * (t : ℤ) ^ C * ((r : ℤ) + (0 : ℕ)) ^ 3 := by
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · positivity
  have ht : 1 ≤ t := one_le_t_of_pos hq hov hid
  have hr : q ^ 2 ≤ r := q_sq_le_r_of_s_eq_zero hid
  have hr1 : 1 ≤ r := le_trans (by nlinarith) hr
  have h1 : (q : ℤ) ^ 4 ≤ (r : ℤ) ^ 2 := by
    have hq2 : (q : ℤ) ^ 2 ≤ (r : ℤ) := by exact_mod_cast hr
    nlinarith
  have h2 : (r : ℤ) ^ 2 ≤ (r : ℤ) ^ 3 := by
    have : (1 : ℤ) ≤ (r : ℤ) := by exact_mod_cast hr1
    nlinarith
  have h3 : (1 : ℤ) ≤ (C : ℤ) * (t : ℤ) ^ C := by
    have hC1 : (1 : ℤ) ≤ (C : ℤ) := by exact_mod_cast hC
    have ht1 : (1 : ℤ) ≤ (t : ℤ) ^ C := one_le_pow₀ (by exact_mod_cast ht)
    nlinarith
  have hr3 : (0 : ℤ) ≤ (r : ℤ) ^ 3 := by positivity
  simp only [Nat.cast_zero, add_zero]
  nlinarith

/-- The `bfc7eefc74d0` bound holds for every `C ≥ 1` on the pure second-split boundary `r = 0`. -/
theorem overlapFloor_of_r_eq_zero {q s t C : ℕ} (hC : 1 ≤ C)
    {f g : Fin 0 → Fin q → Fin q → ℚ} {h k : Fin s → Fin q → Fin q → ℚ}
    (hov : ∀ x y : Fin q,
      (Finset.univ.filter fun i : Fin 0 => f i x y ≠ 0 ∨ g i x y ≠ 0).card +
      (Finset.univ.filter fun j : Fin s => h j y x ≠ 0 ∨ k j x y ≠ 0).card ≤ t)
    (hid : ∀ a b c d : Fin q,
      (∑ i, f i a b * g i c d) + (∑ j, h j b c * k j a d) =
        if a = c ∧ b = d then 1 else 0) :
    (q : ℤ) ^ 4 ≤ (C : ℤ) * (t : ℤ) ^ C * (((0 : ℕ) : ℤ) + s) ^ 3 := by
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · positivity
  have ht : 1 ≤ t := one_le_t_of_pos hq hov hid
  have hs : q ^ 2 ≤ s := q_sq_le_s_of_r_eq_zero hid
  have hs1 : 1 ≤ s := le_trans (by nlinarith) hs
  have h1 : (q : ℤ) ^ 4 ≤ (s : ℤ) ^ 2 := by
    have hq2 : (q : ℤ) ^ 2 ≤ (s : ℤ) := by exact_mod_cast hs
    nlinarith
  have h2 : (s : ℤ) ^ 2 ≤ (s : ℤ) ^ 3 := by
    have : (1 : ℤ) ≤ (s : ℤ) := by exact_mod_cast hs1
    nlinarith
  have h3 : (1 : ℤ) ≤ (C : ℤ) * (t : ℤ) ^ C := by
    have hC1 : (1 : ℤ) ≤ (C : ℤ) := by exact_mod_cast hC
    have ht1 : (1 : ℤ) ≤ (t : ℤ) ^ C := one_le_pow₀ (by exact_mod_cast ht)
    nlinarith
  have hs3 : (0 : ℤ) ≤ (s : ℤ) ^ 3 := by positivity
  simp only [Nat.cast_zero, zero_add]
  nlinarith

/-- Double-counting the per-cell overlap cap `t` over `Fin q × Fin q` bounds total support sizes by `t * q^2`. -/
theorem sum_support_le_t_mul_q_sq {q r s t : ℕ}
    {f g : Fin r → Fin q → Fin q → ℚ} {h k : Fin s → Fin q → Fin q → ℚ}
    (hov : ∀ x y : Fin q,
      (Finset.univ.filter fun i : Fin r => f i x y ≠ 0 ∨ g i x y ≠ 0).card +
      (Finset.univ.filter fun j : Fin s => h j y x ≠ 0 ∨ k j x y ≠ 0).card ≤ t) :
    (∑ i : Fin r, (Finset.univ.filter fun p : Fin q × Fin q => f i p.1 p.2 ≠ 0 ∨ g i p.1 p.2 ≠ 0).card) +
    (∑ j : Fin s, (Finset.univ.filter fun p : Fin q × Fin q => h j p.2 p.1 ≠ 0 ∨ k j p.1 p.2 ≠ 0).card) ≤
      t * q ^ 2 := by
  have h1 : (∑ i : Fin r, (Finset.univ.filter fun p : Fin q × Fin q => f i p.1 p.2 ≠ 0 ∨ g i p.1 p.2 ≠ 0).card) =
      ∑ p : Fin q × Fin q, (Finset.univ.filter fun i : Fin r => f i p.1 p.2 ≠ 0 ∨ g i p.1 p.2 ≠ 0).card := by
    simp_rw [Finset.card_filter]
    rw [Finset.sum_comm]
  have h2 : (∑ j : Fin s, (Finset.univ.filter fun p : Fin q × Fin q => h j p.2 p.1 ≠ 0 ∨ k j p.1 p.2 ≠ 0).card) =
      ∑ p : Fin q × Fin q, (Finset.univ.filter fun j : Fin s => h j p.2 p.1 ≠ 0 ∨ k j p.1 p.2 ≠ 0).card := by
    simp_rw [Finset.card_filter]
    rw [Finset.sum_comm]
  rw [h1, h2, ← Finset.sum_add_distrib]
  calc
    (∑ p : Fin q × Fin q,
        ((Finset.univ.filter fun i : Fin r => f i p.1 p.2 ≠ 0 ∨ g i p.1 p.2 ≠ 0).card +
         (Finset.univ.filter fun j : Fin s => h j p.2 p.1 ≠ 0 ∨ k j p.1 p.2 ≠ 0).card))
      ≤ ∑ _p : Fin q × Fin q, t := Finset.sum_le_sum fun p _ => hov p.1 p.2
    _ = (Finset.univ : Finset (Fin q × Fin q)).card * t := by simp
    _ = t * q ^ 2 := by simp [Fintype.card_prod, sq, mul_comm]

end OverlapFloorRank

#print axioms OverlapFloorRank.q_le_r_add_s
#print axioms OverlapFloorRank.q_sq_le_r_of_s_eq_zero
#print axioms OverlapFloorRank.q_sq_le_s_of_r_eq_zero
#print axioms OverlapFloorRank.overlapFloor_of_s_eq_zero
#print axioms OverlapFloorRank.overlapFloor_of_r_eq_zero
#print axioms OverlapFloorRank.sum_support_le_t_mul_q_sq
