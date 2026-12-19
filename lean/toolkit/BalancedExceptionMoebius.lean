import Mathlib

/-!
# Balanced exception lemma: Möbius non-vanishing and `3 ≤ a` (toward row `3125e3b3ec2d`)

Toolkit brick `2jb` for pnp row `3125e3b3ec2d` (piece 1 of 2 of certified cut `2f0a337979f7`,
Balanced exception lemma, L2 t0 r1 63p, defs none).

## Main results (namespace `BalancedExceptionMoebius`)
- `IsException a d J T`: the exact hypotheses of row `3125e3b3ec2d`.
- `d_empty`, `d_proper_eq_card`, `d_T_lt_card`, `two_le_a`: immediate collapse on `T ⊆ J`.
- `moebius_G_T`, `moebius_G_T_ne_zero`, `moebius_G_T_odd`:
  `∑ U ∈ T.powerset, (-1 : ℤ)^U.card * 2^(U.card - d U) = (-1 : ℤ)^T.card * (2^(T.card - d T) - 1)`,
  which is nonzero and odd for every `a`.
- `moebius_F_T`, `moebius_F_T_ne_zero`:
  `∑ U ∈ T.powerset, (-1 : ℤ)^U.card * 2^(d U) = (-1 : ℤ)^T.card * (1 + 2^(d T) - 2^T.card)`,
  which is nonzero for every `a`.
- `triple_arith`, `outer_triples_unsat`: exact arithmetic characterization of the `a = 2` triples.
- `a_ne_two`, `three_le_a`: no exception exists at `a = 2`, so every exception satisfies `3 ≤ a`.

Break attempt: dropping `d T + 1 ≤ (T ∩ J).card` lets `d S = (S ∩ J).card` everywhere,
which satisfies `hF` and `hG` at `a = 2` (breaking `a_ne_two` and `three_le_a`).
Created with AI assistance.
-/

namespace BalancedExceptionMoebius

open Finset

/-- Exact hypotheses of pnp row `3125e3b3ec2d` (Balanced exception lemma, `T ⊆ J` piece). -/
structure IsException (a : ℕ) (d : Finset (Fin (2 * a)) → ℕ)
    (J T : Finset (Fin (2 * a))) : Prop where
  hJ : J.card = a
  hd : ∀ S : Finset (Fin (2 * a)), d S ≤ S.card
  hF : ∀ S : Finset (Fin (2 * a)), a + 1 ≤ S.card →
    ∑ U ∈ S.powerset, (-1 : ℤ) ^ U.card * (2 : ℤ) ^ (d U) = 0
  hG : ∀ S : Finset (Fin (2 * a)), a + 1 ≤ S.card →
    ∑ U ∈ S.powerset, (-1 : ℤ) ^ U.card * (2 : ℤ) ^ (U.card - d U) = 0
  hT2 : 2 ≤ T.card
  hTa : T.card ≤ a
  hprop : ∀ S : Finset (Fin (2 * a)), S ⊆ T → S ≠ T → d S = (S ∩ J).card
  hdrop : d T + 1 ≤ (T ∩ J).card
  hTJ : T ⊆ J

lemma d_empty {a : ℕ} {d : Finset (Fin (2 * a)) → ℕ} {J T : Finset (Fin (2 * a))}
    (h : IsException a d J T) : d ∅ = 0 := by
  have := h.hd ∅
  simpa using this

lemma d_proper_eq_card {a : ℕ} {d : Finset (Fin (2 * a)) → ℕ} {J T S : Finset (Fin (2 * a))}
    (h : IsException a d J T) (hST : S ⊆ T) (hne : S ≠ T) : d S = S.card := by
  rw [h.hprop S hST hne, Finset.inter_eq_left.mpr (hST.trans h.hTJ)]

lemma d_T_lt_card {a : ℕ} {d : Finset (Fin (2 * a)) → ℕ} {J T : Finset (Fin (2 * a))}
    (h : IsException a d J T) : d T < T.card := by
  have h1 := h.hdrop
  rw [Finset.inter_eq_left.mpr h.hTJ] at h1
  omega

lemma two_le_a {a : ℕ} {d : Finset (Fin (2 * a)) → ℕ} {J T : Finset (Fin (2 * a))}
    (h : IsException a d J T) : 2 ≤ a :=
  h.hT2.trans h.hTa

/-- Alternating sum of `1` over the powerset of a nonempty finset is `0`. -/
lemma sum_powerset_neg_one_pow {α : Type*} [DecidableEq α] (S : Finset α) (hS : S.Nonempty) :
    ∑ U ∈ S.powerset, (-1 : ℤ) ^ U.card = 0 := by
  rw [Finset.sum_powerset_apply_card (f := fun k => (-1 : ℤ) ^ k)]
  simp only [nsmul_eq_mul]
  have hbin : (∑ k ∈ Finset.range (S.card + 1), (S.card.choose k : ℤ) * (-1 : ℤ) ^ k) =
      ((-1 : ℤ) + 1) ^ S.card := by
    rw [add_pow]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  rw [hbin]
  simp [hS.card_ne_zero]

/-- Alternating sum of `2^|U|` over the powerset of `S` is `(-1)^|S|`. -/
lemma sum_powerset_neg_two_pow {α : Type*} [DecidableEq α] (S : Finset α) :
    ∑ U ∈ S.powerset, (-1 : ℤ) ^ U.card * (2 : ℤ) ^ U.card = (-1 : ℤ) ^ S.card := by
  have h0 : ∑ U ∈ S.powerset, (-1 : ℤ) ^ U.card * (2 : ℤ) ^ U.card =
      ∑ U ∈ S.powerset, (-2 : ℤ) ^ U.card := by
    refine Finset.sum_congr rfl fun U _ => ?_
    rw [← mul_pow]
    norm_num
  rw [h0, Finset.sum_powerset_apply_card (f := fun k => (-2 : ℤ) ^ k)]
  simp only [nsmul_eq_mul]
  have hbin : (∑ k ∈ Finset.range (S.card + 1), (S.card.choose k : ℤ) * (-2 : ℤ) ^ k) =
      ((-2 : ℤ) + 1) ^ S.card := by
    rw [add_pow]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  rw [hbin]
  norm_num

/-- Exact Möbius coefficient of `G(U) = 2^(|U| - d U)` at `T`. -/
theorem moebius_G_T {a : ℕ} {d : Finset (Fin (2 * a)) → ℕ} {J T : Finset (Fin (2 * a))}
    (h : IsException a d J T) :
    ∑ U ∈ T.powerset, (-1 : ℤ) ^ U.card * (2 : ℤ) ^ (U.card - d U) =
      (-1 : ℤ) ^ T.card * ((2 : ℤ) ^ (T.card - d T) - 1) := by
  have hmem : T ∈ T.powerset := Finset.mem_powerset.mpr (Subset.refl T)
  have hne : T.Nonempty := Finset.card_pos.mp (by have := h.hT2; omega)
  have hzero := sum_powerset_neg_one_pow T hne
  rw [← Finset.add_sum_erase _ _ hmem] at hzero ⊢
  have hrest : ∑ U ∈ T.powerset.erase T, (-1 : ℤ) ^ U.card * (2 : ℤ) ^ (U.card - d U) =
      ∑ U ∈ T.powerset.erase T, (-1 : ℤ) ^ U.card := by
    refine Finset.sum_congr rfl fun U hU => ?_
    have hUsub : U ⊆ T := Finset.mem_powerset.mp (Finset.mem_of_mem_erase hU)
    have hUne : U ≠ T := Finset.ne_of_mem_erase hU
    rw [d_proper_eq_card h hUsub hUne, Nat.sub_self, pow_zero, mul_one]
  rw [hrest]
  linarith

theorem moebius_G_T_ne_zero {a : ℕ} {d : Finset (Fin (2 * a)) → ℕ} {J T : Finset (Fin (2 * a))}
    (h : IsException a d J T) :
    ∑ U ∈ T.powerset, (-1 : ℤ) ^ U.card * (2 : ℤ) ^ (U.card - d U) ≠ 0 := by
  rw [moebius_G_T h]
  have hlt : 1 ≤ T.card - d T := by have := d_T_lt_card h; omega
  have hpow : (2 : ℤ) ≤ (2 : ℤ) ^ (T.card - d T) := by
    calc (2 : ℤ) = (2 : ℤ) ^ 1 := by norm_num
    _ ≤ (2 : ℤ) ^ (T.card - d T) := pow_le_pow_right₀ (by norm_num) hlt
  have h1 : (-1 : ℤ) ^ T.card ≠ 0 := pow_ne_zero _ (by norm_num)
  have h2 : (2 : ℤ) ^ (T.card - d T) - 1 ≠ 0 := by linarith
  exact mul_ne_zero h1 h2

theorem moebius_G_T_odd {a : ℕ} {d : Finset (Fin (2 * a)) → ℕ} {J T : Finset (Fin (2 * a))}
    (h : IsException a d J T) :
    Odd (∑ U ∈ T.powerset, (-1 : ℤ) ^ U.card * (2 : ℤ) ^ (U.card - d U)) := by
  rw [moebius_G_T h]
  have hlt : 1 ≤ T.card - d T := by have := d_T_lt_card h; omega
  have h1 : Odd ((-1 : ℤ) ^ T.card) := Odd.pow ⟨-1, by norm_num⟩
  have h2 : Even ((2 : ℤ) ^ (T.card - d T)) := by
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : T.card - d T ≠ 0)
    rw [hm, pow_succ']
    exact even_two_mul _
  have h3 : Odd ((2 : ℤ) ^ (T.card - d T) - 1) := by
    obtain ⟨k, hk⟩ := h2
    exact ⟨k - 1, by omega⟩
  exact h1.mul h3

/-- Exact Möbius coefficient of `F(U) = 2^(d U)` at `T`. -/
theorem moebius_F_T {a : ℕ} {d : Finset (Fin (2 * a)) → ℕ} {J T : Finset (Fin (2 * a))}
    (h : IsException a d J T) :
    ∑ U ∈ T.powerset, (-1 : ℤ) ^ U.card * (2 : ℤ) ^ (d U) =
      (-1 : ℤ) ^ T.card * (1 + (2 : ℤ) ^ (d T) - (2 : ℤ) ^ T.card) := by
  have hmem : T ∈ T.powerset := Finset.mem_powerset.mpr (Subset.refl T)
  have htot := sum_powerset_neg_two_pow T
  rw [← Finset.add_sum_erase _ _ hmem] at htot ⊢
  have hrest : ∑ U ∈ T.powerset.erase T, (-1 : ℤ) ^ U.card * (2 : ℤ) ^ (d U) =
      ∑ U ∈ T.powerset.erase T, (-1 : ℤ) ^ U.card * (2 : ℤ) ^ U.card := by
    refine Finset.sum_congr rfl fun U hU => ?_
    have hUsub : U ⊆ T := Finset.mem_powerset.mp (Finset.mem_of_mem_erase hU)
    have hUne : U ≠ T := Finset.ne_of_mem_erase hU
    rw [d_proper_eq_card h hUsub hUne]
  rw [hrest]
  linarith

theorem moebius_F_T_ne_zero {a : ℕ} {d : Finset (Fin (2 * a)) → ℕ} {J T : Finset (Fin (2 * a))}
    (h : IsException a d J T) :
    ∑ U ∈ T.powerset, (-1 : ℤ) ^ U.card * (2 : ℤ) ^ (d U) ≠ 0 := by
  rw [moebius_F_T h]
  have hlt : d T < T.card := d_T_lt_card h
  have h2 : 2 ≤ T.card := h.hT2
  have hpow : (2 : ℤ) ^ (d T) * 2 ≤ (2 : ℤ) ^ T.card := by
    rw [← pow_succ]
    exact pow_le_pow_right₀ (by norm_num) hlt
  have hpos : (2 : ℤ) ≤ (2 : ℤ) ^ T.card - (2 : ℤ) ^ (d T) := by
    have hp : (1 : ℤ) ≤ (2 : ℤ) ^ (d T) := one_le_pow₀ (by norm_num)
    have h4 : (4 : ℤ) ≤ (2 : ℤ) ^ T.card := by
      calc (4 : ℤ) = (2 : ℤ) ^ 2 := by norm_num
      _ ≤ (2 : ℤ) ^ T.card := pow_le_pow_right₀ (by norm_num) h2
    linarith
  have h1 : (-1 : ℤ) ^ T.card ≠ 0 := pow_ne_zero _ (by norm_num)
  exact mul_ne_zero h1 (by linarith)

/-- Purely arithmetic triple solver for `a = 2`: forces `d_xy = 1, d_z = 0, {d_xz, d_yz} = {1, 2}, d_xyz = 2`. -/
lemma triple_arith (dxy dz dxz dyz dxyz : ℕ)
    (hxy : dxy ≤ 1) (hz : dz ≤ 1) (hxz : dxz ≤ 2) (hyz : dyz ≤ 2) (hxyz : dxyz ≤ 3)
    (hF : (1 : ℤ) - 2 - 2 - 2 ^ dz + 2 ^ dxy + 2 ^ dxz + 2 ^ dyz - 2 ^ dxyz = 0)
    (hG : (1 : ℤ) - 1 - 1 - 2 ^ (1 - dz) + 2 ^ (2 - dxy) + 2 ^ (2 - dxz) + 2 ^ (2 - dyz) - 2 ^ (3 - dxyz) = 0) :
    dxy = 1 ∧ dz = 0 ∧ dxyz = 2 ∧ ((dxz = 1 ∧ dyz = 2) ∨ (dxz = 2 ∧ dyz = 1)) := by
  interval_cases dxy <;> interval_cases dz <;> interval_cases dxz <;> interval_cases dyz <;>
    interval_cases dxyz <;> first | (norm_num at hF; done) | (norm_num at hG; done) | norm_num

/-- Purely arithmetic contradiction for the two outer triples `{x, u, v}` and `{y, u, v}` at `a = 2`. -/
lemma outer_triples_unsat (dxu dyu dxv dyv duv dxuv dyuv : ℕ)
    (hu : (dxu = 1 ∧ dyu = 2) ∨ (dxu = 2 ∧ dyu = 1))
    (hv : (dxv = 1 ∧ dyv = 2) ∨ (dxv = 2 ∧ dyv = 1))
    (huv : duv ≤ 2) (hxuv : dxuv ≤ 3) (hyuv : dyuv ≤ 3)
    (hFx : (1 : ℤ) - 2 - 1 - 1 + 2 ^ dxu + 2 ^ dxv + 2 ^ duv - 2 ^ dxuv = 0)
    (hGx : (1 : ℤ) - 1 - 2 - 2 + 2 ^ (2 - dxu) + 2 ^ (2 - dxv) + 2 ^ (2 - duv) - 2 ^ (3 - dxuv) = 0)
    (hFy : (1 : ℤ) - 2 - 1 - 1 + 2 ^ dyu + 2 ^ dyv + 2 ^ duv - 2 ^ dyuv = 0) :
    False := by
  rcases hu with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    interval_cases duv <;> interval_cases dxuv <;> interval_cases dyuv <;>
    first | (norm_num at hFx; done) | (norm_num at hGx; done) | norm_num at hFy

/-- Splitting a powerset sum across an inserted fresh element. -/
lemma sum_powerset_insert_fresh {α : Type*} [DecidableEq α] (g : Finset α → ℤ)
    {x : α} {S : Finset α} (hx : x ∉ S) :
    ∑ U ∈ (insert x S).powerset, g U =
      (∑ U ∈ S.powerset, g U) + ∑ U ∈ S.powerset, g (insert x U) := by
  rw [Finset.powerset_insert, Finset.sum_union]
  · congr 1
    rw [Finset.sum_image]
    intro A hA B hB hab
    have hxA : x ∉ A := fun h => hx (Finset.mem_powerset.mp hA h)
    have hxB : x ∉ B := fun h => hx (Finset.mem_powerset.mp hB h)
    have := congrArg (fun T => T.erase x) hab
    simpa [Finset.erase_insert hxA, Finset.erase_insert hxB] using this
  · rw [Finset.disjoint_left]
    intro A hA hAim
    rcases Finset.mem_image.mp hAim with ⟨B, _, rfl⟩
    exact hx (Finset.mem_powerset.mp hA (Finset.mem_insert_self x B))

/-- Expanding the alternating powerset sum of a 3-element finset `{p, q, r}`. -/
lemma sum_powerset_triple {α : Type*} [DecidableEq α] (f : Finset α → ℤ)
    {p q r : α} (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) :
    ∑ U ∈ ({p, q, r} : Finset α).powerset, (-1 : ℤ) ^ U.card * f U =
      f ∅ - f {p} - f {q} - f {r} + f {p, q} + f {p, r} + f {q, r} - f {p, q, r} := by
  rw [sum_powerset_insert_fresh (g := fun U => (-1 : ℤ) ^ U.card * f U) (x := p) (S := {q, r}) (by simp [hpq, hpr])]
  rw [sum_powerset_insert_fresh (g := fun U => (-1 : ℤ) ^ U.card * f U) (x := q) (S := {r}) (by simp [hqr])]
  rw [sum_powerset_insert_fresh (g := fun U => (-1 : ℤ) ^ (insert p U).card * f (insert p U)) (x := q) (S := {r}) (by simp [hqr])]
  have hr : ({r} : Finset α) = insert r ∅ := rfl
  rw [hr]
  rw [sum_powerset_insert_fresh (g := fun U => (-1 : ℤ) ^ U.card * f U) (x := r) (S := ∅) (by simp)]
  rw [sum_powerset_insert_fresh (g := fun U => (-1 : ℤ) ^ (insert q U).card * f (insert q U)) (x := r) (S := ∅) (by simp)]
  rw [sum_powerset_insert_fresh (g := fun U => (-1 : ℤ) ^ (insert p U).card * f (insert p U)) (x := r) (S := ∅) (by simp)]
  rw [sum_powerset_insert_fresh (g := fun U => (-1 : ℤ) ^ (insert p (insert q U)).card * f (insert p (insert q U))) (x := r) (S := ∅) (by simp)]
  have hc_pq : ({p, q} : Finset α).card = 2 := Finset.card_pair hpq
  have hc_pr : ({p, r} : Finset α).card = 2 := Finset.card_pair hpr
  have hc_qr : ({q, r} : Finset α).card = 2 := Finset.card_pair hqr
  have hc_pqr : ({p, q, r} : Finset α).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hpq, hpr]), hc_qr]
  have hp0 : insert p (∅ : Finset α) = {p} := rfl
  have hq0 : insert q (∅ : Finset α) = {q} := rfl
  have hr0 : insert r (∅ : Finset α) = {r} := rfl
  simp only [Finset.powerset_empty, Finset.sum_singleton, hp0, hq0, hr0,
    Finset.card_empty, Finset.card_singleton, hc_pq, hc_pr, hc_qr, hc_pqr]
  ring

/-- No exception exists at `a = 2`. -/
theorem a_ne_two {d : Finset (Fin (2 * 2)) → ℕ} {J T : Finset (Fin (2 * 2))}
    (h : IsException 2 d J T) : False := by
  have hTJeq : T = J := Finset.eq_of_subset_of_card_le h.hTJ (by have := h.hJ; have := h.hT2; omega)
  subst hTJeq
  obtain ⟨x, y, hxy, hT⟩ := Finset.card_eq_two.mp h.hJ
  have hTc : Tᶜ.card = 2 := by
    rw [Finset.card_compl, Fintype.card_fin, h.hJ]
  obtain ⟨u, v, huv, hTc_eq⟩ := Finset.card_eq_two.mp hTc
  have huT : u ∉ T := Finset.mem_compl.mp (by rw [hTc_eq]; simp)
  have hvT : v ∉ T := Finset.mem_compl.mp (by rw [hTc_eq]; simp)
  have hxu : x ≠ u := fun e => huT (by rw [← e, hT]; simp)
  have hyu : y ≠ u := fun e => huT (by rw [← e, hT]; simp)
  have hxv : x ≠ v := fun e => hvT (by rw [← e, hT]; simp)
  have hyv : y ≠ v := fun e => hvT (by rw [← e, hT]; simp)
  have hd0 : d ∅ = 0 := d_empty h
  have hdx : d {x} = 1 := by
    have h1 := d_proper_eq_card h (S := {x}) (by rw [hT]; simp) (by
      intro e
      have hy_in : y ∈ ({x} : Finset (Fin 4)) := by rw [e, hT]; simp
      exact hxy (Finset.mem_singleton.mp hy_in).symm)
    simpa using h1
  have hdy : d {y} = 1 := by
    have h1 := d_proper_eq_card h (S := {y}) (by rw [hT]; simp) (by
      intro e
      have hx_in : x ∈ ({y} : Finset (Fin 4)) := by rw [e, hT]; simp
      exact hxy (Finset.mem_singleton.mp hx_in))
    simpa using h1
  have hdxy : d {x, y} ≤ 1 := by
    have := d_T_lt_card h
    rw [hT, Finset.card_pair hxy] at this
    omega
  have htriple : ∀ z : Fin 4, x ≠ z → y ≠ z →
      d {x, y} = 1 ∧ d {z} = 0 ∧ d {x, y, z} = 2 ∧
      ((d {x, z} = 1 ∧ d {y, z} = 2) ∨ (d {x, z} = 2 ∧ d {y, z} = 1)) := by
    intro z hxz hyz
    have hc3 : ({x, y, z} : Finset (Fin 4)).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hxy, hxz]), Finset.card_pair hyz]
    have hF3 := h.hF {x, y, z} (by omega)
    have hG3 := h.hG {x, y, z} (by omega)
    rw [sum_powerset_triple (f := fun U => (2 : ℤ) ^ d U) hxy hxz hyz] at hF3
    rw [sum_powerset_triple (f := fun U => (2 : ℤ) ^ (U.card - d U)) hxy hxz hyz] at hG3
    have hc_xy : ({x, y} : Finset (Fin 4)).card = 2 := Finset.card_pair hxy
    have hc_xz : ({x, z} : Finset (Fin 4)).card = 2 := Finset.card_pair hxz
    have hc_yz : ({y, z} : Finset (Fin 4)).card = 2 := Finset.card_pair hyz
    simp only [Finset.card_empty, Finset.card_singleton, hc_xy, hc_xz, hc_yz, hc3, hd0, hdx, hdy,
      Nat.sub_self, pow_zero, pow_one] at hF3 hG3
    exact triple_arith (d {x, y}) (d {z}) (d {x, z}) (d {y, z}) (d {x, y, z})
      hdxy (by simpa using h.hd {z}) (by simpa [hc_xz] using h.hd {x, z})
      (by simpa [hc_yz] using h.hd {y, z}) (by simpa [hc3] using h.hd {x, y, z}) hF3 hG3
  obtain ⟨_, hdu, _, hu_pair⟩ := htriple u hxu hyu
  obtain ⟨_, hdv, _, hv_pair⟩ := htriple v hxv hyv
  have hc_xuv : ({x, u, v} : Finset (Fin 4)).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hxu, hxv]), Finset.card_pair huv]
  have hc_yuv : ({y, u, v} : Finset (Fin 4)).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hyu, hyv]), Finset.card_pair huv]
  have hc_xu : ({x, u} : Finset (Fin 4)).card = 2 := Finset.card_pair hxu
  have hc_xv : ({x, v} : Finset (Fin 4)).card = 2 := Finset.card_pair hxv
  have hc_uv : ({u, v} : Finset (Fin 4)).card = 2 := Finset.card_pair huv
  have hFx := h.hF {x, u, v} (by omega)
  have hGx := h.hG {x, u, v} (by omega)
  have hFy := h.hF {y, u, v} (by omega)
  rw [sum_powerset_triple (f := fun U => (2 : ℤ) ^ d U) hxu hxv huv] at hFx
  rw [sum_powerset_triple (f := fun U => (2 : ℤ) ^ (U.card - d U)) hxu hxv huv] at hGx
  rw [sum_powerset_triple (f := fun U => (2 : ℤ) ^ d U) hyu hyv huv] at hFy
  simp only [Finset.card_empty, Finset.card_singleton, hc_xu, hc_xv, hc_uv,
    hc_xuv, hd0, hdx, hdy, hdu, hdv, Nat.sub_zero, Nat.sub_self, pow_zero, pow_one]
    at hFx hGx hFy
  exact outer_triples_unsat (d {x, u}) (d {y, u}) (d {x, v}) (d {y, v}) (d {u, v})
    (d {x, u, v}) (d {y, u, v}) hu_pair hv_pair
    (by simpa [hc_uv] using h.hd {u, v})
    (by simpa [hc_xuv] using h.hd {x, u, v})
    (by simpa [hc_yuv] using h.hd {y, u, v})
    hFx hGx hFy

/-- Every exception for row `3125e3b3ec2d` must have `3 ≤ a`. -/
theorem three_le_a {a : ℕ} {d : Finset (Fin (2 * a)) → ℕ} {J T : Finset (Fin (2 * a))}
    (h : IsException a d J T) : 3 ≤ a := by
  have h2 : 2 ≤ a := two_le_a h
  by_contra hlt
  have ha : a = 2 := by omega
  subst ha
  exact a_ne_two h

end BalancedExceptionMoebius
