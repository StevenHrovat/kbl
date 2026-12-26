import Mathlib

/-!
# HadamardWalshGram: Sylvester / Walsh Hadamard Gram identity for every `n`
(KBL toolkit, brick 2mr)

Need evidence: pnp hub Forster / Hadamard family under parent `fbaae72b092c`:
- encoding check `b54b3fdc9d89` (`H₄ H₄ = 16 I` on `Fin 16`; brick 2mg closed it by `decide`);
- Forster 2002 child `51367c65271d` (`¬ realR 5 5`, prove drafted L3 t2 r1 180p): brick 2mp's
  margin step consumes the Walsh Gram identity at `n = 5`. Brick 2mp discharges that finite
  claim by `decide`; this file proves the **general** identity for every `n` by factoring
  the character across the least bit and inducting.

The hub statement `¬ realR 5 5` stays **[open]** (Forster's isotropic-position existence
`realR 5 5 → IsoRealR 5` is not proved here — same open step as brick 2mp).

DMP / PDL IM frame (verbose IM):
- SAY: On `{0,…,2ⁿ−1}`, the Sylvester character
  `H_{x y} = (-1)^{|{i < n : x.bit i ∧ y.bit i}|}` satisfies `H Hᵀ = 2ⁿ I`.
  Peeling the least bit gives
  `ip (n+1) x y = bitSign(x₀,y₀) · ip n ⌊x/2⌋ ⌊y/2⌋`,
  so the Gram sum factors as (1-bit sum) × (n-bit Gram).
- COUNT: each 1-bit factor is `2` or `0`; after `n` steps the product is `2ⁿ` or `0`.
- WHY-LINKS:
  1. `ip` matches the hub character (filter-card form).
  2. `ip_succ` peels the least bit (`Fin.sum_univ_succ` on indicator card).
  3. `bitSign_sum` evaluates the 1-bit Gram factor.
  4. `gramSum_eq` / `hadamard_gram` induct on `n` with `Finset.range` sums.
- BREAK: `break_diag_n5`, `break_offdiag_n5`, `break_bitSign_disagree`.
- WHERE each doubt sits: isotropic-position step for `¬ realR 5 5` stays open.
- Block check: Mathlib only; no hub imports. Created with AI assistance.
-/

namespace KBL.HadamardWalshGram

open scoped BigOperators

/-- Hub-matching character: `(-1)` to the popcount of the bitwise AND on the low `n` bits. -/
def ip (n x y : ℕ) : ℤ :=
  (-1) ^ (Finset.univ.filter
    (fun i : Fin n => x.testBit i.val = true ∧ y.testBit i.val = true)).card

/-- Indicator-sum form of the same character (convenient for `Fin.sum_univ_succ`). -/
def ipSum (n x y : ℕ) : ℤ :=
  (-1) ^ (∑ i : Fin n, if x.testBit i.val && y.testBit i.val then (1 : ℕ) else 0)

lemma ip_eq_ipSum (n x y : ℕ) : ip n x y = ipSum n x y := by
  classical
  unfold ip ipSum
  congr 1
  -- card(filter p) = ∑ if p then 1 else 0
  rw [Finset.card_filter]
  refine Finset.sum_congr rfl fun i _ => by
    cases x.testBit i.val <;> cases y.testBit i.val <;> rfl

/-- Least-bit sign on `Fin 2`: `-1` iff both are `1`, else `+1`. -/
def bitSign (xb yb : Fin 2) : ℤ := if xb = 1 ∧ yb = 1 then -1 else 1

lemma bitSign_sum (xb yb : Fin 2) :
    ∑ b : Fin 2, bitSign xb b * bitSign b yb = if xb = yb then (2 : ℤ) else 0 := by
  fin_cases xb <;> fin_cases yb <;> decide

theorem break_bitSign_disagree :
    ∑ b : Fin 2, bitSign 1 b * bitSign b 0 = 0 := by
  decide

lemma ipSum_zero (x y : ℕ) : ipSum 0 x y = 1 := by
  simp [ipSum]

lemma ip_zero (x y : ℕ) : ip 0 x y = 1 := by
  simpa [ip_eq_ipSum] using ipSum_zero x y

/-- Least bit of `x` as `Fin 2` via `x % 2`. -/
def bit0 (x : ℕ) : Fin 2 :=
  ⟨x % 2, Nat.mod_lt _ (by norm_num)⟩

lemma testBit_zero_iff (x : ℕ) : x.testBit 0 = true ↔ x % 2 = 1 := by
  simp [Nat.testBit_zero]

lemma bit0_eq_testBit (x : ℕ) :
    bit0 x = if x.testBit 0 then (1 : Fin 2) else 0 := by
  apply Fin.ext
  dsimp [bit0]
  by_cases h : x.testBit 0
  · have : x % 2 = 1 := (testBit_zero_iff x).mp h
    simp [h, this]
  · have : x % 2 ≠ 1 := fun h1 => h ((testBit_zero_iff x).mpr h1)
    have : x % 2 = 0 := by omega
    simp [h, this]

lemma bitSign_of_testBit (x y : ℕ) :
    bitSign (bit0 x) (bit0 y) = if x.testBit 0 && y.testBit 0 then (-1 : ℤ) else 1 := by
  rw [bit0_eq_testBit x, bit0_eq_testBit y]
  cases x.testBit 0 <;> cases y.testBit 0 <;> rfl

theorem ipSum_succ (n x y : ℕ) :
    ipSum (n + 1) x y = bitSign (bit0 x) (bit0 y) * ipSum n (x / 2) (y / 2) := by
  unfold ipSum
  -- Expand Fin (n+1) sum
  rw [Fin.sum_univ_succ]
  -- Align least-bit index notation: ↑(0:Fin (n+1)) = 0
  have hrest :
      ∑ j : Fin n,
          (if x.testBit (Fin.succ j).val && y.testBit (Fin.succ j).val then (1 : ℕ) else 0) =
        ∑ j : Fin n,
          (if (x / 2).testBit j.val && (y / 2).testBit j.val then (1 : ℕ) else 0) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [Nat.testBit_succ]
  rw [hrest, bitSign_of_testBit]
  -- Now: (-1)^(a + S) = (-1)^a * (-1)^S with a = if both bits then 1 else 0
  set a : ℕ := if x.testBit 0 && y.testBit 0 then 1 else 0
  set S : ℕ := ∑ j : Fin n,
    if (x / 2).testBit j.val && (y / 2).testBit j.val then 1 else 0
  -- least-bit if is definitionally a (↑0 = 0)
  have ha : (if x.testBit (0 : Fin (n + 1)).val && y.testBit (0 : Fin (n + 1)).val
      then (1 : ℕ) else 0) = a := rfl
  rw [ha, pow_add]
  have hsign : (if x.testBit 0 && y.testBit 0 then (-1 : ℤ) else 1) = (-1 : ℤ) ^ a := by
    dsimp [a]; split_ifs <;> norm_num
  rw [hsign]

theorem ip_succ (n x y : ℕ) :
    ip (n + 1) x y = bitSign (bit0 x) (bit0 y) * ip n (x / 2) (y / 2) := by
  simp only [ip_eq_ipSum, ipSum_succ]

/-- Nat-level Gram sum over `Finset.range (2^n)` in hub `ip`. -/
def gramSum (n x y : ℕ) : ℤ :=
  ∑ z ∈ Finset.range (2 ^ n), ip n x z * ip n z y

lemma gramSum_zero (x y : ℕ) : gramSum 0 x y = 1 := by
  simp [gramSum, ip_zero]

lemma range_succ_eq_union (n : ℕ) :
    Finset.range (2 ^ (n + 1)) =
      (Finset.range (2 ^ n)).image (fun z' => 2 * z') ∪
        (Finset.range (2 ^ n)).image (fun z' => 2 * z' + 1) := by
  ext z
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_range]
  constructor
  · intro hz
    have hmod : z % 2 = 0 ∨ z % 2 = 1 := by omega
    have hz' : z / 2 < 2 ^ n := by
      have : z < 2 * 2 ^ n := by simpa [pow_succ, mul_comm] using hz
      exact Nat.div_lt_of_lt_mul this
    rcases hmod with h0 | h1
    · exact Or.inl ⟨z / 2, hz', by omega⟩
    · exact Or.inr ⟨z / 2, hz', by omega⟩
  · rintro (⟨z', hz', rfl⟩ | ⟨z', hz', rfl⟩)
    · have : 2 * z' < 2 * 2 ^ n := Nat.mul_lt_mul_of_pos_left hz' (by norm_num)
      simpa [pow_succ, mul_comm] using this
    · have : 2 * z' + 1 < 2 * 2 ^ n := by
        have : z' + 1 ≤ 2 ^ n := Nat.succ_le_of_lt hz'
        have : 2 * (z' + 1) ≤ 2 * 2 ^ n := Nat.mul_le_mul_left _ this
        omega
      simpa [pow_succ, mul_comm] using this

lemma range_succ_disjoint (n : ℕ) :
    Disjoint
      ((Finset.range (2 ^ n)).image (fun z' => 2 * z'))
      ((Finset.range (2 ^ n)).image (fun z' => 2 * z' + 1)) := by
  refine Finset.disjoint_left.2 ?_
  intro z hz0 hz1
  simp only [Finset.mem_image, Finset.mem_range] at hz0 hz1
  obtain ⟨a, _, rfl⟩ := hz0
  obtain ⟨b, _, hb⟩ := hz1
  omega

lemma gramSum_succ (n x y : ℕ) :
    gramSum (n + 1) x y =
      (∑ b : Fin 2, bitSign (bit0 x) b * bitSign b (bit0 y)) *
        gramSum n (x / 2) (y / 2) := by
  classical
  unfold gramSum
  rw [range_succ_eq_union, Finset.sum_union (range_succ_disjoint n)]
  have hinj0 : Set.InjOn (fun z' : ℕ => 2 * z') ↑(Finset.range (2 ^ n)) :=
    fun a _ b _ h => Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) h
  have hinj1 : Set.InjOn (fun z' : ℕ => 2 * z' + 1) ↑(Finset.range (2 ^ n)) :=
    fun a _ b _ h => by
      have : 2 * a = 2 * b := Nat.add_right_cancel h
      exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) this
  have h0 :
      ∑ z ∈ (Finset.range (2 ^ n)).image (fun z' => 2 * z'),
          ip (n + 1) x z * ip (n + 1) z y =
        ∑ z' ∈ Finset.range (2 ^ n),
          bitSign (bit0 x) 0 * bitSign 0 (bit0 y) *
            (ip n (x / 2) z' * ip n z' (y / 2)) := by
    rw [Finset.sum_image hinj0]
    refine Finset.sum_congr rfl fun z' _ => ?_
    have hbit : bit0 (2 * z') = (0 : Fin 2) := by
      apply Fin.ext
      simp [bit0]
    have hdiv : (2 * z') / 2 = z' := Nat.mul_div_right _ (by decide : 0 < 2)
    rw [ip_succ, ip_succ, hbit, hdiv]
    ring
  have h1 :
      ∑ z ∈ (Finset.range (2 ^ n)).image (fun z' => 2 * z' + 1),
          ip (n + 1) x z * ip (n + 1) z y =
        ∑ z' ∈ Finset.range (2 ^ n),
          bitSign (bit0 x) 1 * bitSign 1 (bit0 y) *
            (ip n (x / 2) z' * ip n z' (y / 2)) := by
    rw [Finset.sum_image hinj1]
    refine Finset.sum_congr rfl fun z' _ => ?_
    have hbit : bit0 (2 * z' + 1) = (1 : Fin 2) := by
      apply Fin.ext
      simp [bit0]
    have hdiv : (2 * z' + 1) / 2 = z' := by omega
    rw [ip_succ, ip_succ, hbit, hdiv]
    ring
  rw [h0, h1, ← Finset.sum_add_distrib]
  have hcomb :
      ∑ z' ∈ Finset.range (2 ^ n),
          (bitSign (bit0 x) 0 * bitSign 0 (bit0 y) *
              (ip n (x / 2) z' * ip n z' (y / 2)) +
            bitSign (bit0 x) 1 * bitSign 1 (bit0 y) *
              (ip n (x / 2) z' * ip n z' (y / 2))) =
        ∑ z' ∈ Finset.range (2 ^ n), ∑ b : Fin 2,
          bitSign (bit0 x) b * bitSign b (bit0 y) *
            (ip n (x / 2) z' * ip n z' (y / 2)) := by
    refine Finset.sum_congr rfl fun z' _ => by
      simp [Fin.sum_univ_two]
  rw [hcomb]
  have hfac :
      ∑ z' ∈ Finset.range (2 ^ n), ∑ b : Fin 2,
          bitSign (bit0 x) b * bitSign b (bit0 y) *
            (ip n (x / 2) z' * ip n z' (y / 2)) =
        ∑ z' ∈ Finset.range (2 ^ n),
          (∑ b : Fin 2, bitSign (bit0 x) b * bitSign b (bit0 y)) *
            (ip n (x / 2) z' * ip n z' (y / 2)) := by
    refine Finset.sum_congr rfl fun z' _ => by
      rw [Finset.sum_mul]
  rw [hfac, Finset.mul_sum]

lemma eq_of_low_bits {x y : ℕ}
    (hbit : bit0 x = bit0 y) (hhi : x / 2 = y / 2) : x = y := by
  have hxmod : x % 2 = (bit0 x).val := by simp [bit0]
  have hymod : y % 2 = (bit0 y).val := by simp [bit0]
  omega

theorem gramSum_eq :
    ∀ (n x y : ℕ), x < 2 ^ n → y < 2 ^ n →
      gramSum n x y = if x = y then (2 ^ n : ℤ) else 0 := by
  intro n
  induction n with
  | zero =>
      intro x y hx hy
      have hx0 : x = 0 := Nat.lt_one_iff.mp (by simpa using hx)
      have hy0 : y = 0 := Nat.lt_one_iff.mp (by simpa using hy)
      subst hx0; subst hy0
      simp [gramSum_zero]
  | succ n ih =>
      intro x y hx hy
      rw [gramSum_succ, bitSign_sum]
      have hxdiv : x / 2 < 2 ^ n := by
        have : x < 2 * 2 ^ n := by simpa [pow_succ, mul_comm] using hx
        exact Nat.div_lt_of_lt_mul this
      have hydiv : y / 2 < 2 ^ n := by
        have : y < 2 * 2 ^ n := by simpa [pow_succ, mul_comm] using hy
        exact Nat.div_lt_of_lt_mul this
      rw [ih (x / 2) (y / 2) hxdiv hydiv]
      by_cases hbit : bit0 x = bit0 y
      · simp only [hbit, ↓reduceIte]
        by_cases hhi : x / 2 = y / 2
        · have hxy : x = y := eq_of_low_bits hbit hhi
          simp [hxy, pow_succ]
          ring
        · have hne : x ≠ y := fun h => hhi (by rw [h])
          simp [hhi, hne]
      · have hne : x ≠ y := fun h => hbit (by rw [h])
        simp [hbit, hne]

lemma sum_fin_eq_sum_range {n : ℕ} (f : ℕ → ℤ) :
    ∑ z : Fin n, f z.val = ∑ z ∈ Finset.range n, f z := by
  refine Finset.sum_bij (fun z _ => z.val)
    (fun z _ => Finset.mem_range.mpr z.isLt)
    (fun a _ b _ h => Fin.ext h)
    (fun b hb => ⟨⟨b, Finset.mem_range.mp hb⟩, Finset.mem_univ _, rfl⟩)
    (fun _ _ => rfl)

/-- Main theorem on `Fin (2^n)`. -/
theorem hadamard_gram (n : ℕ) (x y : Fin (2 ^ n)) :
    ∑ z : Fin (2 ^ n), ip n x.val z.val * ip n z.val y.val =
      if x = y then (2 ^ n : ℤ) else 0 := by
  have h := gramSum_eq n x.val y.val x.isLt y.isLt
  have hconv :
      ∑ z : Fin (2 ^ n), ip n x.val z.val * ip n z.val y.val =
        gramSum n x.val y.val :=
    sum_fin_eq_sum_range (fun z => ip n x.val z * ip n z y.val)
  rw [hconv, h]
  simp [Fin.ext_iff]

theorem hadamard_gram_n5 :
    ∀ x y : Fin 32,
      ∑ z : Fin 32, ip 5 x.val z.val * ip 5 z.val y.val =
        if x = y then (32 : ℤ) else 0 := by
  intro x y
  simpa using hadamard_gram 5 x y

/-- Exact hub statement of encoding check `b54b3fdc9d89`. -/
theorem hub_b54b3fdc9d89 :
    ∀ x y : Fin 16,
      ∑ z : Fin 16, ip 4 x.val z.val * ip 4 z.val y.val =
        if x = y then (16 : ℤ) else 0 := by
  intro x y
  simpa using hadamard_gram 4 x y

theorem break_diag_n5 :
    ∑ z : Fin 32, ip 5 (0 : Fin 32).val z.val * ip 5 z.val (0 : Fin 32).val = 32 := by
  simpa using hadamard_gram_n5 (0 : Fin 32) (0 : Fin 32)

theorem break_offdiag_n5 :
    ∑ z : Fin 32, ip 5 (0 : Fin 32).val z.val * ip 5 z.val (1 : Fin 32).val = 0 := by
  simpa using hadamard_gram_n5 (0 : Fin 32) (1 : Fin 32)

end KBL.HadamardWalshGram
