import Mathlib

/-!
# Naor-Reingold (1997) PRF Security Reduction over Prime-Order Cyclic Groups

Offline proof of OpenGoat pnp task `149583758b52` (piece 3 of 3 of a certified cut, depth 1):
self-reduction and hybrid telescoping for the Naor-Reingold pseudorandom function over a
prime-order cyclic group `G` of order `q`.

DMP / PDL IM frame:
- COUNT: `n + 1` hybrids `H_0, ..., H_n` with `H_0 = pNR` and `H_n = pRF`;
  `Q^2` DDH triples `(a, b, a*b)` vs `Q^2(Q - 1)` non-DDH triples `(a, b, c)` with `c ≠ a*b`;
  `2 * 2^k = 2^(k+1)` exponent coordinates at step `k`.
- WHY-LINKS:
  1. `e x = g ^ x.val` is a bijection `ZMod q ≃ G` satisfying `e (x + y) = e x * e y` and
     `(e x) ^ y.val = e (x * y)` because `orderOf g = q = Fintype.card G`.
  2. For `c = a * b`, the affine shift `s ↦ a * r + s` eliminates `a, r` and turns `b` into
     coordinate `k` of `suf`, giving `pHR k = H k`.
  3. For `c ≠ a * b`, the 2×2 map `(x, y) ↦ (a * x + y, c * x + b * y)` has nonzero
     determinant `a * b - c` in the field `ZMod q`, hence bijects `((Fin k → Bool) → Z)^2`
     with `(Fin (k+1) → Bool) → Z`, giving `Q * pHN k = H k + (Q - 1) * H (k + 1)`.
  4. Summing `Q * (pHR k - pHN k) = (Q - 1) * (H k - H (k + 1))` over `k : Fin n` telescopes
     to `(Q - 1) * (H 0 - H n) = (Q - 1) * (pNR - pRF)`.
- TICKS: 4 (group exponentiation isomorphism, DDH hybrid `pHR k = H k`, non-DDH 2×2 bijection
  `Q * pHN k = H k + (Q - 1) * H (k + 1)`, finite telescoping).
- BREAK: checked `n = 0` (`pNR = pRF`, empty sum = 0), `q = 2` (`Q - 1 = 1`, `Q ≠ 0`), and
  `c = a * b` vs `c ≠ a * b` partition of `ZMod q`.
-/

open Finset

namespace NaorReingoldPRF

section Helpers

private lemma pow_mod_eq {G : Type} [CommGroup G] {q : ℕ} (g : G) (hord : orderOf g = q) (m : ℕ) :
    g ^ (m % q) = g ^ m := by
  have hgq : g ^ q = 1 := by rw [← hord]; exact pow_orderOf_eq_one g
  have hdiv : q * (m / q) + m % q = m := Nat.div_add_mod m q
  conv_rhs => rw [← hdiv, pow_add, pow_mul, hgq, one_pow, one_mul]

private lemma e_add {G : Type} [CommGroup G] {q : ℕ} [Fact (Nat.Prime q)]
    (g : G) (hord : orderOf g = q) (x y : ZMod q) :
    g ^ (x + y).val = g ^ x.val * g ^ y.val := by
  have : NeZero q := ⟨(Fact.out : Nat.Prime q).ne_zero⟩
  rw [ZMod.val_add, pow_mod_eq g hord, pow_add]

private lemma e_mul {G : Type} [CommGroup G] {q : ℕ} [Fact (Nat.Prime q)]
    (g : G) (hord : orderOf g = q) (x y : ZMod q) :
    (g ^ x.val) ^ y.val = g ^ (x * y).val := by
  have : NeZero q := ⟨(Fact.out : Nat.Prime q).ne_zero⟩
  rw [← pow_mul, ZMod.val_mul, pow_mod_eq g hord]

private noncomputable def eEquiv {G : Type} [CommGroup G] [Fintype G]
    {q : ℕ} [Fact (Nat.Prime q)]
    (g : G) (hord : orderOf g = q) (hcard : Fintype.card G = q) :
    ZMod q ≃ G := by
  have : NeZero q := ⟨(Fact.out : Nat.Prime q).ne_zero⟩
  refine Equiv.ofBijective (fun x : ZMod q => g ^ x.val) ?_
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨?_, by rw [ZMod.card, hcard]⟩
  intro x y hxy
  have hmod : x.val ≡ y.val [MOD orderOf g] := pow_eq_pow_iff_modEq.mp hxy
  rw [hord] at hmod
  have hEq : x.val = y.val := by
    rwa [Nat.ModEq, Nat.mod_eq_of_lt x.val_lt, Nat.mod_eq_of_lt y.val_lt] at hmod
  exact ZMod.val_injective q hEq

private lemma sum_update_eq {α : Type*} [Fintype α] [DecidableEq α]
    {β : Type*} [Fintype β] [DecidableEq β] (k : α) (F : (α → β) → ℚ) :
    ∑ b : β, ∑ suf : α → β, F (Function.update suf k b) =
      (Fintype.card β : ℚ) * ∑ suf : α → β, F suf := by
  let swap : β × (α → β) ≃ β × (α → β) :=
    { toFun := fun p => (p.2 k, Function.update p.2 k p.1)
      invFun := fun p => (p.2 k, Function.update p.2 k p.1)
      left_inv := fun ⟨b, suf⟩ => by
        ext1
        · simp
        · ext i
          by_cases hi : i = k <;> simp [hi]
      right_inv := fun ⟨b, suf⟩ => by
        ext1
        · simp
        · ext i
          by_cases hi : i = k <;> simp [hi] }
  have h1 : ∑ b : β, ∑ suf : α → β, F (Function.update suf k b) =
      ∑ p : β × (α → β), F (swap p).2 := by
    rw [Fintype.sum_prod_type]
    rfl
  rw [h1, Equiv.sum_comp swap (fun p : β × (α → β) => F p.2), Fintype.sum_prod_type]
  simp [Finset.sum_const, nsmul_eq_mul]

private def lin2x2 {K : Type*} [Field K] (a b c : K) (h : c ≠ a * b) :
    (K × K) ≃ (K × K) :=
  let det := a * b - c
  have hdet : det ≠ 0 := sub_ne_zero.mpr h.symm
  { toFun := fun p => (a * p.1 + p.2, c * p.1 + b * p.2)
    invFun := fun u => (det⁻¹ * (b * u.1 - u.2), det⁻¹ * (a * u.2 - c * u.1))
    left_inv := fun ⟨x, y⟩ => by
      ext <;> dsimp [det]
      · field_simp [hdet]; ring
      · field_simp [hdet]; ring
    right_inv := fun ⟨u, v⟩ => by
      ext <;> dsimp [det]
      · field_simp [hdet]; ring
      · field_simp [hdet]; ring }

private def splitBoolFun {k : ℕ} {α : Type*} :
    (((Fin k → Bool) → α) × ((Fin k → Bool) → α)) ≃ ((Fin (k + 1) → Bool) → α) where
  toFun p q :=
    if q (Fin.last k) then p.2 (fun j => q j.castSucc) else p.1 (fun j => q j.castSucc)
  invFun f :=
    (fun r => f (Fin.snoc r false), fun r => f (Fin.snoc r true))
  left_inv p := by
    ext1
    · ext r; simp [Fin.snoc_last, Fin.snoc_castSucc]
    · ext r; simp [Fin.snoc_last, Fin.snoc_castSucc]
  right_inv f := by
    ext q
    have hq : Fin.snoc (fun j : Fin k => q j.castSucc) (q (Fin.last k)) = q := by
      ext i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp [Fin.snoc_last]
      · simp [Fin.snoc_castSucc]
    cases h : q (Fin.last k) <;> simp [h] <;> simpa [h] using congrArg f hq

private lemma fin_telescope (n : ℕ) (f : ℕ → ℚ) :
    ∑ k : Fin n, (f k.val - f (k.val + 1)) = f 0 - f n := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih]
    ring

end Helpers

theorem naor_reingold_prf_reduction :
    open Finset in
    ∀ {G : Type} [CommGroup G] [Fintype G] [DecidableEq G]
      {q : ℕ} [Fact (Nat.Prime q)] (g : G) (hord : orderOf g = q) (hcard : Fintype.card G = q),
      let Z := ZMod q; let Q : ℚ := q; let e (x : Z) : G := g ^ x.val; let I (b : Bool) : ℚ := if b then 1 else 0
      (∀ (n : ℕ) (D : ((Fin n → Bool) → G) → Bool),
        let pNR := (Q ^ (n + 1))⁻¹ * ∑ a0, ∑ a : Fin n → Z, I (D fun w => e (a0 * ∏ i, if w i then a i else 1))
        let pRF := (Q ^ (2 ^ n))⁻¹ * ∑ F : (Fin n → Bool) → G, I (D F)
        let ha (k : Fin n) (x y z : G) (r s : (Fin k → Bool) → Z) (suf : Fin n → Z) :=
          D fun w => let p : Fin k → Bool := fun j => w ⟨j.val, Nat.lt_trans j.isLt k.isLt⟩; (if w k then z ^ (r p).val * y ^ (s p).val else x ^ (r p).val * e (s p)) ^ (∏ i, if k < i ∧ w i then suf i else 1).val
        let pHR (k : Fin n) := (Q ^ (2 * 2 ^ k.val + n + 2))⁻¹ * ∑ a, ∑ b, ∑ r, ∑ s, ∑ suf, I (ha k (e a) (e b) (e (a * b)) r s suf)
        let pHN (k : Fin n) := (Q ^ (2 * 2 ^ k.val + n + 3))⁻¹ * ∑ a, ∑ b, ∑ c, ∑ r, ∑ s, ∑ suf, I (ha k (e a) (e b) (e c) r s suf)
        (Q - 1) * (pNR - pRF) = Q * ∑ k, (pHR k - pHN k)) := by
  intro G _ _ _ q _ g hord hcard Z Q e I n D pNR pRF ha pHR pHN
  have : NeZero q := ⟨(Fact.out : Nat.Prime q).ne_zero⟩
  have hQ_ne : Q ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : Nat.Prime q).ne_zero
  have hcardZ : (Fintype.card Z : ℚ) = Q := by simp [Z, Q, ZMod.card]
  -- Intermediate hybrid H m (for m ≤ n; 0 outside)
  let H : ℕ → ℚ := fun m =>
    if hm : m ≤ n then
      (Q ^ (2 ^ m + n))⁻¹ *
        ∑ f : (Fin m → Bool) → Z, ∑ suf : Fin n → Z,
          I (D fun w => e (f (fun j => w ⟨j.val, Nat.lt_of_lt_of_le j.isLt hm⟩) *
            ∏ i : Fin n, if m ≤ i.val ∧ w i then suf i else 1))
    else 0
  -- 1. H 0 = pNR
  have hH0 : H 0 = pNR := by
    dsimp only [H, pNR]
    rw [dite_eq_left (Nat.zero_le n)]
    have hpow : (2 : ℕ) ^ 0 + n = n + 1 := by omega
    rw [hpow]
    congr 1
    let e0 : ((Fin 0 → Bool) → Z) ≃ Z := Equiv.funUnique (Fin 0 → Bool) Z
    rw [← Equiv.sum_comp e0.symm]
    refine Finset.sum_congr rfl fun a0 _ => ?_
    refine Finset.sum_congr rfl fun a _ => ?_
    congr 2; ext w; congr 1
    have h1 : e0.symm a0 (fun j : Fin 0 => w ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.zero_le n)⟩) = a0 := rfl
    rw [h1]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    simp
  -- 2. H n = pRF
  have hHn : H n = pRF := by
    dsimp only [H, pRF]
    rw [dite_eq_left le_rfl]
    have hinner : ∀ f : (Fin n → Bool) → Z,
        ∑ suf : Fin n → Z,
          I (D fun w => e (f (fun j => w ⟨j.val, Nat.lt_of_lt_of_le j.isLt le_rfl⟩) *
            ∏ i : Fin n, if n ≤ i.val ∧ w i then suf i else 1)) =
        Q ^ n * I (D fun w => e (f w)) := by
      intro f
      have hterm : ∀ suf : Fin n → Z,
          I (D fun w => e (f (fun j => w ⟨j.val, Nat.lt_of_lt_of_le j.isLt le_rfl⟩) *
            ∏ i : Fin n, if n ≤ i.val ∧ w i then suf i else 1)) =
          I (D fun w => e (f w)) := by
        intro suf
        congr 2; ext w; congr 1
        have hprod : (∏ i : Fin n, if n ≤ i.val ∧ w i then suf i else 1) = 1 := by
          refine Finset.prod_eq_one fun i _ => ?_
          rw [ite_eq_right (fun h => False.elim (Nat.not_le_of_gt i.isLt h.1))]
        rw [hprod, mul_one]
      simp_rw [hterm]
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_fun, Fintype.card_fin]
      simp [Z, Q, ZMod.card]
    simp_rw [hinner, ← Finset.mul_sum]
    have hbij : ∑ f : (Fin n → Bool) → Z, I (D fun w => e (f w)) =
        ∑ F : (Fin n → Bool) → G, I (D F) := by
      let eqF : ((Fin n → Bool) → Z) ≃ ((Fin n → Bool) → G) :=
        Equiv.arrowCongr (Equiv.refl _) (eEquiv g hord hcard)
      exact Equiv.sum_comp eqF (fun F => I (D F))
    rw [hbij, pow_add, mul_inv, ← mul_assoc]
    have hcancel : (Q ^ (2 ^ n))⁻¹ * (Q ^ n)⁻¹ * Q ^ n = (Q ^ (2 ^ n))⁻¹ := by
      have hQn : Q ^ n ≠ 0 := pow_ne_zero n hQ_ne
      field_simp [hQn]
    rw [hcancel]
  -- Helper: simplify ha k (e a) (e b) (e c) r s suf into exponent form
  have hha_exp : ∀ (k : Fin n) (a b c : Z) (r s : (Fin k → Bool) → Z) (suf : Fin n → Z),
      ha k (e a) (e b) (e c) r s suf =
      D fun w =>
        let p : Fin k → Bool := fun j => w ⟨j.val, Nat.lt_trans j.isLt k.isLt⟩
        e ((if w k then c * r p + b * s p else a * r p + s p) *
          ∏ i : Fin n, if k < i ∧ w i then suf i else 1) := by
    intro k a b c r s suf
    dsimp only [ha, e]
    congr 1; ext w
    set p : Fin k → Bool := fun j => w ⟨j.val, Nat.lt_trans j.isLt k.isLt⟩
    have hbase : (if w k then (g ^ c.val) ^ (r p).val * (g ^ b.val) ^ (s p).val
        else (g ^ a.val) ^ (r p).val * g ^ (s p).val) =
        g ^ (if w k then c * r p + b * s p else a * r p + s p).val := by
      split_ifs
      · rw [e_mul g hord, e_mul g hord, ← e_add g hord]
      · rw [e_mul g hord, ← e_add g hord]
    rw [hbase, e_mul g hord]
  -- 3. pHR k = H k.val
  have hpHR : ∀ k : Fin n, pHR k = H k.val := by
    intro k
    dsimp only [pHR, H]
    rw [dite_eq_left (Nat.le_of_lt k.isLt)]
    have hstep1 : ∀ (a b : Z) (r : (Fin k → Bool) → Z),
        ∑ s : (Fin k → Bool) → Z, ∑ suf : Fin n → Z,
          I (ha k (e a) (e b) (e (a * b)) r s suf) =
        ∑ f : (Fin k → Bool) → Z, ∑ suf : Fin n → Z,
          I (D fun w => e (f (fun j => w ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.le_of_lt k.isLt)⟩) *
            ∏ i : Fin n, if k.val ≤ i.val ∧ w i then Function.update suf k b i else 1)) := by
      intro a b r
      let shift : ((Fin k → Bool) → Z) ≃ ((Fin k → Bool) → Z) :=
        Equiv.addLeft (-(fun p => a * r p))
      rw [← Equiv.sum_comp shift]
      refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun suf _ => ?_
      rw [hha_exp]
      congr 2; ext w; congr 1
      dsimp only
      set p : Fin k → Bool := fun j => w ⟨j.val, Nat.lt_trans j.isLt k.isLt⟩
      have hshift : shift s p = -(a * r p) + s p := rfl
      rw [hshift]
      have hfactor : (if w k then a * b * r p + b * (-(a * r p) + s p) else a * r p + (-(a * r p) + s p)) =
          s p * (if w k then b else 1) := by
        split_ifs <;> ring
      rw [hfactor, mul_assoc]
      have hprod : (if w k then b else 1) * (∏ i : Fin n, if k < i ∧ w i then suf i else 1) =
          ∏ i : Fin n, if k.val ≤ i.val ∧ w i then Function.update suf k b i else 1 := by
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ k)]
        conv_rhs => rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ k)]
        simp only [lt_irrefl, false_and, ↓reduceIte, one_mul, le_refl, true_and, Function.update_self]
        congr 1
        refine Finset.prod_congr rfl fun i hi => ?_
        have hne : i ≠ k := (Finset.mem_erase.mp hi).1
        have hlt : (k < i) ↔ (k.val ≤ i.val) :=
          ⟨Nat.le_of_lt, fun h => lt_of_le_of_ne h (fun heq => hne heq.symm)⟩
        simp [hlt, Function.update_of_ne hne]
      rw [hprod]
    simp_rw [hstep1]
    have hpull_ar :
        ∑ _a : Z, ∑ b : Z, ∑ _r : (Fin k → Bool) → Z,
          ∑ f : (Fin k → Bool) → Z, ∑ suf : Fin n → Z,
            I (D fun w => e (f (fun j => w ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.le_of_lt k.isLt)⟩) *
              ∏ i : Fin n, if k.val ≤ i.val ∧ w i then Function.update suf k b i else 1)) =
        Q * Q ^ (2 ^ k.val) *
          ∑ f : (Fin k → Bool) → Z, ∑ b : Z, ∑ suf : Fin n → Z,
            I (D fun w => e (f (fun j => w ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.le_of_lt k.isLt)⟩) *
              ∏ i : Fin n, if k.val ≤ i.val ∧ w i then Function.update suf k b i else 1)) := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcardZ, mul_assoc]
      congr 1
      have hconst_r : ∀ b : Z,
          ∑ _r : (Fin k → Bool) → Z,
            ∑ f : (Fin k → Bool) → Z, ∑ suf : Fin n → Z,
              I (D fun w => e (f (fun j => w ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.le_of_lt k.isLt)⟩) *
                ∏ i : Fin n, if k.val ≤ i.val ∧ w i then Function.update suf k b i else 1)) =
          Q ^ (2 ^ k.val) *
            ∑ f : (Fin k → Bool) → Z, ∑ suf : Fin n → Z,
              I (D fun w => e (f (fun j => w ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.le_of_lt k.isLt)⟩) *
                ∏ i : Fin n, if k.val ≤ i.val ∧ w i then Function.update suf k b i else 1)) := by
        intro b
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_fun, Fintype.card_fun,
          Fintype.card_bool, Fintype.card_fin]
        simp [Z, Q, ZMod.card]
      simp_rw [hconst_r, ← Finset.mul_sum]
      congr 1
      exact Finset.sum_comm
    rw [hpull_ar]
    have hupd : ∀ f : (Fin k → Bool) → Z,
        ∑ b : Z, ∑ suf : Fin n → Z,
          I (D fun w => e (f (fun j => w ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.le_of_lt k.isLt)⟩) *
            ∏ i : Fin n, if k.val ≤ i.val ∧ w i then Function.update suf k b i else 1)) =
        Q * ∑ suf : Fin n → Z,
          I (D fun w => e (f (fun j => w ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.le_of_lt k.isLt)⟩) *
            ∏ i : Fin n, if k.val ≤ i.val ∧ w i then suf i else 1)) := by
      intro f
      have h := sum_update_eq k (fun suf : Fin n → Z =>
        I (D fun w => e (f (fun j => w ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.le_of_lt k.isLt)⟩) *
          ∏ i : Fin n, if k.val ≤ i.val ∧ w i then suf i else 1)))
      rw [hcardZ] at h
      exact h
    simp_rw [hupd, ← Finset.mul_sum]
    have hpow_eq : (Q ^ (2 * 2 ^ k.val + n + 2))⁻¹ * (Q * Q ^ (2 ^ k.val) * Q) =
        (Q ^ (2 ^ k.val + n))⁻¹ := by
      have hexp : 2 * 2 ^ k.val + n + 2 = (2 ^ k.val + n) + (2 ^ k.val + 2) := by omega
      rw [hexp, pow_add, mul_inv]
      have h1 : Q * Q ^ (2 ^ k.val) * Q = Q ^ (2 ^ k.val + 2) := by ring
      rw [h1]
      have hne : Q ^ (2 ^ k.val + 2) ≠ 0 := pow_ne_zero _ hQ_ne
      field_simp [hne]
    rw [← mul_assoc, ← mul_assoc, mul_assoc (Q ^ (2 * 2 ^ k.val + n + 2))⁻¹, hpow_eq]
  -- 4. Q * pHN k = H k.val + (Q - 1) * H (k.val + 1)
  have hpHN : ∀ k : Fin n, Q * pHN k = H k.val + (Q - 1) * H (k.val + 1) := by
    intro k
    have hk1 : k.val + 1 ≤ n := k.isLt
    have hnonDDH : ∀ (a b c : Z), c ≠ a * b →
        ∑ r : (Fin k → Bool) → Z, ∑ s : (Fin k → Bool) → Z, ∑ suf : Fin n → Z,
          I (ha k (e a) (e b) (e c) r s suf) =
        Q ^ (2 ^ (k.val + 1) + n) * H (k.val + 1) := by
      intro a b c hne
      let M : (((Fin k → Bool) → Z) × ((Fin k → Bool) → Z)) ≃
          (((Fin k → Bool) → Z) × ((Fin k → Bool) → Z)) :=
        { toFun := fun rs =>
            (fun p => a * rs.1 p + rs.2 p, fun p => c * rs.1 p + b * rs.2 p)
          invFun := fun uv =>
            (fun p => ((lin2x2 a b c hne).symm (uv.1 p, uv.2 p)).1,
             fun p => ((lin2x2 a b c hne).symm (uv.1 p, uv.2 p)).2)
          left_inv := fun ⟨r, s⟩ => by
            ext1 <;> ext p
            · exact congrArg Prod.fst ((lin2x2 a b c hne).left_inv (r p, s p))
            · exact congrArg Prod.snd ((lin2x2 a b c hne).left_inv (r p, s p))
          right_inv := fun ⟨u, v⟩ => by
            ext1 <;> ext p
            · exact congrArg Prod.fst ((lin2x2 a b c hne).right_inv (u p, v p))
            · exact congrArg Prod.snd ((lin2x2 a b c hne).right_inv (u p, v p)) }
      let eqAll : (((Fin k → Bool) → Z) × ((Fin k → Bool) → Z)) ≃
          ((Fin (k.val + 1) → Bool) → Z) :=
        M.trans splitBoolFun
      have hsum :
          ∑ r : (Fin k → Bool) → Z, ∑ s : (Fin k → Bool) → Z, ∑ suf : Fin n → Z,
            I (ha k (e a) (e b) (e c) r s suf) =
          ∑ f : (Fin (k.val + 1) → Bool) → Z, ∑ suf : Fin n → Z,
            I (D fun w => e (f (fun j => w ⟨j.val, Nat.lt_of_lt_of_le j.isLt hk1⟩) *
              ∏ i : Fin n, if k.val + 1 ≤ i.val ∧ w i then suf i else 1)) := by
        rw [← Fintype.sum_prod_type', ← Equiv.sum_comp eqAll]
        refine Finset.sum_congr rfl fun rs _ => Finset.sum_congr rfl fun suf _ => ?_
        rw [hha_exp]
        rfl
      rw [hsum]
      dsimp only [H]
      rw [dite_eq_left hk1, ← mul_assoc]
      have hQn : Q ^ (2 ^ (k.val + 1) + n) ≠ 0 := pow_ne_zero _ hQ_ne
      rw [mul_inv_cancel₀ hQn, one_mul]
    have hsplit : ∀ a b : Z,
        ∑ c : Z, ∑ r, ∑ s, ∑ suf, I (ha k (e a) (e b) (e c) r s suf) =
        (∑ r, ∑ s, ∑ suf, I (ha k (e a) (e b) (e (a * b)) r s suf)) +
        (Q - 1) * (Q ^ (2 ^ (k.val + 1) + n) * H (k.val + 1)) := by
      intro a b
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (a * b))]
      congr 1
      have hcongr : ∑ c ∈ Finset.univ.erase (a * b),
          ∑ r, ∑ s, ∑ suf, I (ha k (e a) (e b) (e c) r s suf) =
          ∑ _c ∈ Finset.univ.erase (a * b),
            (Q ^ (2 ^ (k.val + 1) + n) * H (k.val + 1)) := by
        refine Finset.sum_congr rfl fun c hc => hnonDDH a b c (Finset.mem_erase.mp hc).1
      rw [hcongr, Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ]
      have hcard_ge : 1 ≤ Fintype.card Z := by
        rw [ZMod.card]; exact (Fact.out : Nat.Prime q).one_le
      rw [Nat.cast_sub hcard_ge, Nat.cast_one, hcardZ]
    dsimp only [pHN]
    simp_rw [hsplit, Finset.sum_add_distrib]
    have hpart2 :
        ∑ _a : Z, ∑ _b : Z, (Q - 1) * (Q ^ (2 ^ (k.val + 1) + n) * H (k.val + 1)) =
        Q * Q * ((Q - 1) * (Q ^ (2 ^ (k.val + 1) + n) * H (k.val + 1))) := by
      simp [Finset.sum_const, nsmul_eq_mul, hcardZ, mul_assoc]
    rw [hpart2]
    have hpart1 :
        ∑ a : Z, ∑ b : Z, ∑ r, ∑ s, ∑ suf, I (ha k (e a) (e b) (e (a * b)) r s suf) =
        Q ^ (2 * 2 ^ k.val + n + 2) * H k.val := by
      have hp := hpHR k
      dsimp only [pHR] at hp
      have hne : Q ^ (2 * 2 ^ k.val + n + 2) ≠ 0 := pow_ne_zero _ hQ_ne
      calc ∑ a : Z, ∑ b : Z, ∑ r, ∑ s, ∑ suf, I (ha k (e a) (e b) (e (a * b)) r s suf)
          = Q ^ (2 * 2 ^ k.val + n + 2) *
              ((Q ^ (2 * 2 ^ k.val + n + 2))⁻¹ *
                ∑ a, ∑ b, ∑ r, ∑ s, ∑ suf, I (ha k (e a) (e b) (e (a * b)) r s suf)) := by
            rw [← mul_assoc, mul_inv_cancel₀ hne, one_mul]
        _ = Q ^ (2 * 2 ^ k.val + n + 2) * H k.val := by rw [hp]
    rw [hpart1]
    have h2pow : 2 ^ (k.val + 1) = 2 * 2 ^ k.val := by ring
    rw [h2pow]
    have hne3 : Q ^ (2 * 2 ^ k.val + n) ≠ 0 := pow_ne_zero _ hQ_ne
    have h3 : Q ^ (2 * 2 ^ k.val + n + 3) = Q * Q * Q * Q ^ (2 * 2 ^ k.val + n) := by ring
    have h2 : Q ^ (2 * 2 ^ k.val + n + 2) = Q * Q * Q ^ (2 * 2 ^ k.val + n) := by ring
    rw [h3, h2]
    field_simp [hQ_ne, hne3]
  -- 5. Telescope
  have hterm : ∀ k : Fin n, Q * (pHR k - pHN k) = (Q - 1) * (H k.val - H (k.val + 1)) := by
    intro k
    rw [mul_sub, hpHR k, hpHN k]
    ring
  rw [Finset.mul_sum]
  simp_rw [hterm]
  rw [← Finset.mul_sum, fin_telescope n H, hH0, hHn]

#print axioms naor_reingold_prf_reduction

end NaorReingoldPRF
