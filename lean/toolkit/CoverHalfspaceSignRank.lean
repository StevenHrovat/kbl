import Mathlib

/-!
# CoverHalfspaceSignRank: Cover's no-shattering theorem and Sylvester Hadamard sign-rank lower bounds (KBL toolkit, brick 2mm)

Need evidence [R]: pnp hub rows under parent `fbaae72b092c` ("Exact sign-rank of small
inner-product matrices tests whether Forster's 2^(m/2) bound is tight"):
- `2a6c7ee3c0a8` (prove drafted L2 t0 r1 60p): Classical (Cover 1965): homogeneous
  half-spaces in `R^d` shatter no `d + 1` points.
- `0f691819cb56` (prove drafted L2 t0 r1 30p): The rows of `H_4` shatter the four columns
  `1, 2, 4, 8`.
- `68d2750a36c5` (prove drafted L2 t0 r1 60p): `H_4` has no real sign realization in
  dimension 3 (`¬ realR 4 3`).
- `e0524d6c4ba8` (prove drafted L2 t0 r1 60p): `H_5` has no real sign realization in
  dimension 4 (`¬ realR 5 4`).

DMP / PDL IM frame (verbose IM):
- SAY: Homogeneous half-spaces in `ℝ^d` cannot shatter any `d + 1` points (Cover 1965),
  and because the rows of the Sylvester Hadamard matrix `H_n` shatter the `n` power-of-two
  columns `2^0, ..., 2^{n-1}`, `H_{d+1}` admits no real sign realization in dimension `d`
  for every `d : ℕ`.
- COUNT:
  - Dimension vs points: `Fin (d + 1)` has `d + 1 > d = finrank ℝ (Fin d → ℝ)` vectors.
  - Power-of-two columns: `n` columns `2^i < 2^n`, shattered by `2^n` row indices via
    binary encoding `encodeBits`.
  - Specializations: `n = 4` gives `0f691819cb56` and `¬ realR 4 3` (`68d2750a36c5`);
    `n = 5` gives `¬ realR 5 4` (`e0524d6c4ba8`).
- WHY-LINKS:
  1. [phase 0, 1.0] `d + 1 > d` forces a nontrivial linear dependence `∑ i, c i • p i = 0`.
  2. [phase 0, 1.0] Flipping sign if needed gives `a` with `∃ i₀, 0 < a i₀` and
     `∑ i, a i • p i = 0`.
  3. [phase 0, 1.0] Labeling `s i := decide (0 < a i)` forces `a i * ⟨w, p i⟩ ≥ 0` for all
     `i` and `> 0` at `i₀`, contradicting `∑ i, a i * ⟨w, p i⟩ = ∑ k, w k * (∑ i, a i * p i k) = 0`.
  4. [phase 0, 1.0] `encodeBits n s` has bit `i` equal to `!s i`, so `ip n (encodeBits n s) (2^i)`
     is `1` iff `s i = true`, shattering the `n` power-of-two columns.
  5. [phase 0, 1.0] Combining (3) and (4) yields `∀ d : ℕ, ¬ realR (d + 1) d`.
- TICKS: `cover_no_shatter`, `hub_2a6c7ee3c0a8`, `encodeBits`, `sylvester_shatters_powers`,
  `not_realR_succ`, `hub_0f691819cb56`, `hub_68d2750a36c5`, `hub_e0524d6c4ba8`,
  `break_d_points_shattered`.
- BREAK: `d` points in `ℝ^d` CAN be shattered (standard basis `e_0, ..., e_{d-1}`), so
  `d + 1` in Cover's theorem is sharp.
- Source: Cover (1965), IEEE Trans. Electron. Comput. EC-14(3):326-334; classical Sylvester
  Hadamard construction. Mathlib only; no hub imports. Created with AI assistance.
-/

namespace KBL.CoverHalfspaceSignRank

open scoped BigOperators

/-- Inner-product character: `(-1)` to the popcount of the bitwise AND on the low `n` bits.
Matches the hub `ip` of `fbaae72b092c` children byte-for-byte in meaning. -/
def ip (n x y : ℕ) : ℤ :=
  (-1) ^ (Finset.univ.filter
    (fun i : Fin n => x.testBit i.val = true ∧ y.testBit i.val = true)).card

/-- Real sign realization of the `2^n × 2^n` Sylvester Hadamard matrix in dimension `d`. -/
def realR (n d : ℕ) : Prop :=
  ∃ u v : Fin (2 ^ n) → Fin d → ℝ,
    ∀ x y : Fin (2 ^ n), LT.lt 0 ((ip n x.val y.val : ℝ) * ∑ k, u x k * v y k)

/-- Cover (1965): homogeneous half-spaces in `ℝ^d` shatter no `d + 1` points. -/
theorem cover_no_shatter (d : ℕ) (p : Fin (d + 1) → Fin d → ℝ) :
    ¬ ∀ s : Fin (d + 1) → Bool,
      ∃ w : Fin d → ℝ, ∀ i, (s i = true ↔ LT.lt 0 (∑ k, w k * p i k)) := by
  intro hshatter
  have hnotlin : ¬ LinearIndependent ℝ p := by
    intro hlin
    have hle := hlin.fintype_card_le_finrank
    simp at hle
  obtain ⟨c, hsum, i₀, hi₀⟩ := Fintype.not_linearIndependent_iff.mp hnotlin
  let a : Fin (d + 1) → ℝ := if 0 < c i₀ then c else fun i => -c i
  have ha_pos : 0 < a i₀ := by
    dsimp [a]
    split_ifs with h
    · exact h
    · have : c i₀ < 0 := lt_of_le_of_ne (not_lt.mp h) hi₀
      linarith
  have ha_sum : ∀ k : Fin d, ∑ i : Fin (d + 1), a i * p i k = 0 := by
    intro k
    have hk : (∑ i : Fin (d + 1), c i • p i) k = 0 := by
      rw [hsum]
      rfl
    rw [Finset.sum_apply] at hk
    simp only [Pi.smul_apply, smul_eq_mul] at hk
    dsimp [a]
    split_ifs with h
    · exact hk
    · simp only [neg_mul, Finset.sum_neg_distrib, hk, neg_zero]
  let s : Fin (d + 1) → Bool := fun i => decide (0 < a i)
  obtain ⟨w, hw⟩ := hshatter s
  have hterm_nonneg : ∀ i : Fin (d + 1), 0 ≤ a i * ∑ k : Fin d, w k * p i k := by
    intro i
    by_cases hpos : 0 < a i
    · have hs : s i = true := by simp [s, hpos]
      have hdot : 0 < ∑ k : Fin d, w k * p i k := (hw i).mp hs
      exact le_of_lt (mul_pos hpos hdot)
    · have hs : s i ≠ true := by simp [s, hpos]
      have hdot : ¬ (0 < ∑ k : Fin d, w k * p i k) := fun h => hs ((hw i).mpr h)
      exact mul_nonneg_of_nonpos_of_nonpos (not_lt.mp hpos) (not_lt.mp hdot)
  have hterm_pos : 0 < a i₀ * ∑ k : Fin d, w k * p i₀ k := by
    have hs : s i₀ = true := by simp [s, ha_pos]
    have hdot : 0 < ∑ k : Fin d, w k * p i₀ k := (hw i₀).mp hs
    exact mul_pos ha_pos hdot
  have hsum_pos : 0 < ∑ i : Fin (d + 1), a i * ∑ k : Fin d, w k * p i k :=
    Finset.sum_pos' (fun i _ => hterm_nonneg i) ⟨i₀, Finset.mem_univ i₀, hterm_pos⟩
  have hsum_zero : (∑ i : Fin (d + 1), a i * ∑ k : Fin d, w k * p i k) = 0 := by
    calc
      ∑ i : Fin (d + 1), a i * ∑ k : Fin d, w k * p i k
          = ∑ i : Fin (d + 1), ∑ k : Fin d, w k * (a i * p i k) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ => by ring
      _ = ∑ k : Fin d, ∑ i : Fin (d + 1), w k * (a i * p i k) := Finset.sum_comm
      _ = ∑ k : Fin d, w k * ∑ i : Fin (d + 1), a i * p i k := by
            refine Finset.sum_congr rfl fun k _ => (Finset.mul_sum ..).symm
      _ = ∑ k : Fin d, w k * 0 := by
            refine Finset.sum_congr rfl fun k _ => by rw [ha_sum k]
      _ = 0 := by simp
  linarith

/-- Exact hub statement of row `2a6c7ee3c0a8` (Cover 1965). -/
theorem hub_2a6c7ee3c0a8 :
    let _ip : ℕ → ℕ → ℕ → ℤ := fun n x y =>
      (-1) ^ (Finset.univ.filter (fun i : Fin n => x.testBit i.val = true ∧ y.testBit i.val = true)).card
    let _realZ : ℕ → ℕ → Prop := fun n d =>
      ∃ u v : Fin (2 ^ n) → Fin d → ℤ, ∀ x y : Fin (2 ^ n), LT.lt 0 (_ip n x.val y.val * ∑ k, u x k * v y k)
    let _realR : ℕ → ℕ → Prop := fun n d =>
      ∃ u v : Fin (2 ^ n) → Fin d → ℝ, ∀ x y : Fin (2 ^ n), LT.lt 0 ((_ip n x.val y.val : ℝ) * ∑ k, u x k * v y k)
    ∀ (d : ℕ) (p : Fin (d + 1) → Fin d → ℝ),
      ¬ ∀ s : Fin (d + 1) → Bool, ∃ w : Fin d → ℝ, ∀ i, (s i = true ↔ LT.lt 0 (∑ k, w k * p i k)) :=
  cover_no_shatter

/-- Binary encoding of the complement of a bit vector `s : Fin n → Bool`. -/
def encodeBits : (n : ℕ) → (Fin n → Bool) → ℕ
  | 0, _ => 0
  | n + 1, s => (if s 0 = true then 0 else 1) + 2 * encodeBits n (fun i => s i.succ)

lemma encodeBits_lt : ∀ (n : ℕ) (s : Fin n → Bool), encodeBits n s < 2 ^ n
  | 0, _ => by simp [encodeBits]
  | n + 1, s => by
    have ih := encodeBits_lt n (fun i => s i.succ)
    dsimp [encodeBits]
    cases s 0 <;> simp [pow_succ'] <;> omega

lemma encodeBits_testBit :
    ∀ (n : ℕ) (s : Fin n → Bool) (i : Fin n), (encodeBits n s).testBit i.val = !(s i)
  | 0, _, i => Fin.elim0 i
  | n + 1, s, i => by
    refine Fin.cases ?_ ?_ i
    · dsimp [encodeBits]
      cases h0 : s 0 <;> simp [Nat.testBit_zero]
    · intro j
      dsimp [encodeBits]
      have ih := encodeBits_testBit n (fun k => s k.succ) j
      rw [Nat.testBit_succ]
      have hdiv : ((if s 0 = true then 0 else 1) + 2 * encodeBits n (fun k => s k.succ)) / 2 =
          encodeBits n (fun k => s k.succ) := by
        cases s 0 <;> simp; omega
      rw [hdiv]
      exact ih

lemma ip_two_pow (n x : ℕ) (i : Fin n) :
    ip n x (2 ^ i.val) = if x.testBit i.val = true then -1 else 1 := by
  unfold ip
  by_cases hx : x.testBit i.val = true
  · have hfilt : Finset.univ.filter (fun j : Fin n => x.testBit j.val = true ∧ (2 ^ i.val).testBit j.val = true) = {i} := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Nat.testBit_two_pow]
      constructor
      · rintro ⟨_, hij⟩
        exact Fin.ext (of_decide_eq_true hij).symm
      · rintro rfl
        exact ⟨hx, decide_eq_true rfl⟩
    rw [hfilt, Finset.card_singleton, pow_one]; simp [hx]
  · have hfilt : Finset.univ.filter (fun j : Fin n => x.testBit j.val = true ∧ (2 ^ i.val).testBit j.val = true) = ∅ := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false, Nat.testBit_two_pow]
      rintro ⟨hjx, hij⟩
      have hji : j = i := Fin.ext (of_decide_eq_true hij).symm
      subst hji
      exact hx hjx
    rw [hfilt, Finset.card_empty, pow_zero]; simp [hx]

/-- General shattering: for every `n`, the rows of `H_n` shatter the `n` power-of-two columns. -/
theorem sylvester_shatters_powers (n : ℕ) :
    ∀ s : Fin n → Bool, ∃ x : Fin (2 ^ n),
      ∀ i : Fin n, (s i = true ↔ ip n x.val (2 ^ i.val) = 1) := by
  intro s
  refine ⟨⟨encodeBits n s, encodeBits_lt n s⟩, ?_⟩
  intro i
  rw [ip_two_pow, encodeBits_testBit]
  cases s i <;> simp

/-- Exact hub statement of row `0f691819cb56` (`n = 4`). -/
theorem hub_0f691819cb56 :
    ∀ s : Fin 4 → Bool, ∃ x : Fin 16, ∀ i : Fin 4, (s i = true ↔ ip 4 x.val (2 ^ i.val) = 1) :=
  sylvester_shatters_powers 4

/-- General sign-rank lower bound: `H_{d+1}` has no real sign realization in dimension `d`. -/
theorem not_realR_succ (d : ℕ) : ¬ realR (d + 1) d := by
  rintro ⟨u, v, huv⟩
  let col : Fin (d + 1) → Fin (2 ^ (d + 1)) := fun i =>
    ⟨2 ^ i.val, Nat.pow_lt_pow_right (by norm_num) i.isLt⟩
  let p : Fin (d + 1) → Fin d → ℝ := fun i => v (col i)
  apply cover_no_shatter d p
  intro s
  obtain ⟨x, hx⟩ := sylvester_shatters_powers (d + 1) s
  refine ⟨u x, ?_⟩
  intro i
  have hpos := huv x (col i)
  have hip := ip_two_pow (d + 1) x.val i
  have hsi := hx i
  change s i = true ↔ LT.lt 0 (∑ k : Fin d, u x k * v (col i) k)
  constructor
  · intro hs
    have h1 : ip (d + 1) x.val (col i).val = 1 := hsi.mp hs
    rw [h1] at hpos
    simpa using hpos
  · intro hdot
    by_contra hs
    have hne : ip (d + 1) x.val (col i).val ≠ 1 := fun h => hs (hsi.mpr h)
    have hm1 : ip (d + 1) x.val (col i).val = -1 := by
      dsimp [col] at hip hne ⊢
      split_ifs at hip with h
      · exact hip
      · exact absurd hip hne
    rw [hm1] at hpos
    push_cast at hpos
    linarith

/-- Exact hub statement of row `68d2750a36c5`: `¬ realR 4 3`. -/
theorem hub_68d2750a36c5 : ¬ realR 4 3 := not_realR_succ 3

/-- Exact hub statement of row `e0524d6c4ba8`: `¬ realR 5 4`. -/
theorem hub_e0524d6c4ba8 : ¬ realR 5 4 := not_realR_succ 4

/-- Break test: `d` points (the standard basis) ARE shattered by homogeneous half-spaces in `ℝ^d`,
so `d + 1` in Cover's theorem is sharp. -/
theorem break_d_points_shattered (d : ℕ) :
    ∃ p : Fin d → Fin d → ℝ,
      ∀ s : Fin d → Bool, ∃ w : Fin d → ℝ,
        ∀ i : Fin d, (s i = true ↔ LT.lt 0 (∑ k : Fin d, w k * p i k)) := by
  refine ⟨fun i k => if i = k then (1 : ℝ) else 0, ?_⟩
  intro s
  refine ⟨fun k => if s k = true then (1 : ℝ) else -1, ?_⟩
  intro i
  have hsum : (∑ k : Fin d, (if s k = true then (1 : ℝ) else -1) * (if i = k then 1 else 0)) =
      if s i = true then 1 else -1 := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro k _ hki
      simp [hki.symm]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  rw [hsum]
  cases s i <;> norm_num

end KBL.CoverHalfspaceSignRank
