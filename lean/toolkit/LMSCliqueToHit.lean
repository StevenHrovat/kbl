/-
Brick 2ll: LMSCliqueToHit (hunt/2026-12-20-1938, Celestia). Created with AI assistance.

Targets hub pnp certified-cut row 87eb7a527d5a (piece 3 of 3 of a certified cut, depth 1,
blocked: DecidableWithin x3; Lokshtanov–Marx–Saurabh SODA 2011, "Slightly superexponential lower
bounds": ETH → NoAlg Closest).

Uses the exact KKClique and KKHit definitions from 87eb7a527d5a (Mathlib only, zero hub imports)
and proves:
1. A parameter-preserving, data-oblivious polynomial-size many-one reduction kkCliqueToHit :
   List Bool × ℕ → List Bool × ℕ with exact soundness & completeness
   (p ∈ KKClique ↔ kkCliqueToHit p ∈ KKHit) and output length k^6 ≤ |p.1|^2 on well-formed inputs.
2. Subexponential o(k log k) time-budget closure lemmas (SubexpKLK) and polynomial-overhead
   absorption for the NoAlg time bound 2^(g k) * (n^c + 1) (the DMP vETM time-budget bridge).
3. Explicit break tests at k = 2 (valid clique, empty graph non-clique, malformed length).
-/
import Mathlib

namespace LMSCliqueToHit

/-- The k × k Clique language (verbatim from hub pnp row 87eb7a527d5a). -/
def KKClique : Set (List Bool × ℕ) :=
  {p | p.1.length = (p.2 * p.2) * (p.2 * p.2) ∧
    ∃ s : Fin p.2 → Fin p.2, ∀ i j : Fin p.2, i ≠ j →
      p.1.getD (((i : ℕ) * p.2 + (s i : ℕ)) * (p.2 * p.2) + ((j : ℕ) * p.2 + (s j : ℕ))) false = true}

/-- The k × k Hitting Set language (verbatim from hub pnp row 87eb7a527d5a). -/
def KKHit : Set (List Bool × ℕ) :=
  {p | p.1.length % (p.2 * p.2) = 0 ∧
    ∃ s : Fin p.2 → Fin p.2, ∀ r : ℕ, r < p.1.length / (p.2 * p.2) →
      ∃ i : Fin p.2, p.1.getD (r * (p.2 * p.2) + (i : ℕ) * p.2 + (s i : ℕ)) false = true}

/-- Subexponential o(k log₂ k) exponent condition (verbatim from NoAlg in 87eb7a527d5a). -/
def SubexpKLK (g : ℕ → ℕ) : Prop :=
  ∀ m : ℕ, ∃ K : ℕ, ∀ k : ℕ, K ≤ k → m * g k ≤ k * Nat.log 2 k

/-- Bit entry of the k^6-bit hitting-set table for a well-formed k × k Clique instance. -/
def hitBit (G : List Bool) (k : ℕ) (idx : Fin (((k * k) * (k * k)) * (k * k))) : Bool :=
  let n2 := k * k
  let r := idx.val / n2
  let off := idx.val % n2
  let u := r / n2
  let v := r % n2
  let i := u / k
  let a := u % k
  let j := v / k
  let b := v % k
  let i' := off / k
  let c := off % k
  if i = j ∨ G.getD r false = true then
    true
  else
    decide ((i' = i ∧ c ≠ a) ∨ (i' = j ∧ c ≠ b))

/-- Parameter-preserving polynomial-size many-one reduction from KKClique to KKHit. -/
def kkCliqueToHit (p : List Bool × ℕ) : List Bool × ℕ :=
  let G := p.1
  let k := p.2
  if G.length = (k * k) * (k * k) then
    (List.ofFn (hitBit G k), k)
  else if k = 0 then
    ([false], 0)
  else
    (List.replicate (k * k) false, k)

theorem kkCliqueToHit_snd (p : List Bool × ℕ) : (kkCliqueToHit p).2 = p.2 := by
  unfold kkCliqueToHit
  dsimp only
  split_ifs with h1 h2
  · rfl
  · exact h2.symm
  · rfl

theorem kkCliqueToHit_length_wellformed {p : List Bool × ℕ}
    (hlen : p.1.length = (p.2 * p.2) * (p.2 * p.2)) :
    (kkCliqueToHit p).1.length = ((p.2 * p.2) * (p.2 * p.2)) * (p.2 * p.2) := by
  unfold kkCliqueToHit
  rw [if_pos hlen, List.length_ofFn]

theorem kkCliqueToHit_length_le_sq {p : List Bool × ℕ}
    (hlen : p.1.length = (p.2 * p.2) * (p.2 * p.2)) :
    (kkCliqueToHit p).1.length ≤ p.1.length ^ 2 := by
  rw [kkCliqueToHit_length_wellformed hlen, hlen, sq]
  have hle : p.2 * p.2 ≤ (p.2 * p.2) * (p.2 * p.2) := Nat.le_mul_self (p.2 * p.2)
  exact Nat.mul_le_mul_left _ hle

private lemma hitBit_eq_at {G : List Bool} {k : ℕ} {r : ℕ} (hr : r < (k * k) * (k * k))
    (i c : Fin k) :
    let n2 := k * k
    let pos := r * n2 + (i : ℕ) * k + (c : ℕ)
    ∃ hpos : pos < ((k * k) * (k * k)) * (k * k),
      hitBit G k ⟨pos, hpos⟩ =
        if (r / n2) / k = (r % n2) / k ∨ G.getD r false = true then true
        else decide (((i : ℕ) = (r / n2) / k ∧ (c : ℕ) ≠ (r / n2) % k) ∨
                     ((i : ℕ) = (r % n2) / k ∧ (c : ℕ) ≠ (r % n2) % k)) := by
  intro n2 pos
  have hk : 0 < k := Nat.pos_of_ne_zero (by rintro rfl; exact Fin.elim0 i)
  have hoff_lt : (i : ℕ) * k + (c : ℕ) < n2 := by
    have hi : (i : ℕ) + 1 ≤ k := i.isLt
    have hc : (c : ℕ) < k := c.isLt
    calc (i : ℕ) * k + (c : ℕ) < (i : ℕ) * k + k := Nat.add_lt_add_left hc _
      _ = ((i : ℕ) + 1) * k := by ring
      _ ≤ k * k := Nat.mul_le_mul_right k hi
  have hn2_pos : 0 < n2 := Nat.mul_pos hk hk
  have hpos : pos < ((k * k) * (k * k)) * (k * k) := by
    have h1 : r + 1 ≤ n2 * n2 := hr
    calc pos = r * n2 + ((i : ℕ) * k + (c : ℕ)) := by ring
      _ < r * n2 + n2 := Nat.add_lt_add_left hoff_lt _
      _ = (r + 1) * n2 := by ring
      _ ≤ (n2 * n2) * n2 := Nat.mul_le_mul_right n2 h1
  refine ⟨hpos, ?_⟩
  have hdiv : pos / n2 = r := by
    have hpos_eq : pos = ((i : ℕ) * k + (c : ℕ)) + n2 * r := by ring
    rw [hpos_eq, Nat.add_mul_div_left _ _ hn2_pos, Nat.div_eq_of_lt hoff_lt, zero_add]
  have hmod : pos % n2 = (i : ℕ) * k + (c : ℕ) := by
    have hpos_eq : pos = ((i : ℕ) * k + (c : ℕ)) + n2 * r := by ring
    rw [hpos_eq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hoff_lt]
  have hi' : ((i : ℕ) * k + (c : ℕ)) / k = (i : ℕ) := by
    have heq : (i : ℕ) * k + (c : ℕ) = (c : ℕ) + k * (i : ℕ) := by ring
    rw [heq, Nat.add_mul_div_left _ _ hk, Nat.div_eq_of_lt c.isLt, zero_add]
  have hc' : ((i : ℕ) * k + (c : ℕ)) % k = (c : ℕ) := by
    have heq : (i : ℕ) * k + (c : ℕ) = (c : ℕ) + k * (i : ℕ) := by ring
    rw [heq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt c.isLt]
  unfold hitBit
  dsimp only
  rw [hdiv, hmod, hi', hc']

/-- Exact soundness and completeness of the KKClique → KKHit reduction. -/
theorem kkCliqueToHit_iff (p : List Bool × ℕ) :
    p ∈ KKClique ↔ kkCliqueToHit p ∈ KKHit := by
  rcases p with ⟨G, k⟩
  by_cases hlen : G.length = (k * k) * (k * k)
  · -- Well-formed input
    have hhit_eq : kkCliqueToHit (G, k) = (List.ofFn (hitBit G k), k) := by
      unfold kkCliqueToHit; rw [if_pos hlen]
    rw [hhit_eq]
    by_cases hk0 : k = 0
    · subst hk0
      constructor
      · intro _
        refine ⟨by simp, Fin.elim0, ?_⟩
        intro r hr; simp at hr
      · intro _
        refine ⟨hlen, Fin.elim0, ?_⟩
        intro i; exact Fin.elim0 i
    · have hk : 0 < k := Nat.pos_of_ne_zero hk0
      have hn2_pos : 0 < k * k := Nat.mul_pos hk hk
      constructor
      · -- Forward: KKClique → KKHit
        rintro ⟨_, s, hs⟩
        refine ⟨?_, s, ?_⟩
        · simp [List.length_ofFn]
        · intro r hr
          rw [List.length_ofFn, Nat.mul_div_cancel _ hn2_pos] at hr
          set n2 := k * k
          set u := r / n2
          set v := r % n2
          set i0 := u / k
          set a0 := u % k
          set j0 := v / k
          set b0 := v % k
          have hu_lt : u < n2 := Nat.div_lt_of_lt_mul hr
          have hv_lt : v < n2 := Nat.mod_lt r hn2_pos
          have hi0_lt : i0 < k := Nat.div_lt_of_lt_mul hu_lt
          have ha0_lt : a0 < k := Nat.mod_lt u hk
          have hj0_lt : j0 < k := Nat.div_lt_of_lt_mul hv_lt
          have hb0_lt : b0 < k := Nat.mod_lt v hk
          by_cases htriv : i0 = j0 ∨ G.getD r false = true
          · refine ⟨⟨0, hk⟩, ?_⟩
            obtain ⟨hpos, hbit⟩ := hitBit_eq_at (G := G) hr ⟨0, hk⟩ (s ⟨0, hk⟩)
            rw [List.getD_eq_getElem _ _ (by simpa [List.length_ofFn] using hpos),
              List.getElem_ofFn, hbit, if_pos htriv]
          · push_neg at htriv
            rcases htriv with ⟨hij_ne, hG_false⟩
            have hne_pair : ¬ ((s ⟨i0, hi0_lt⟩ : ℕ) = a0 ∧ (s ⟨j0, hj0_lt⟩ : ℕ) = b0) := by
              rintro ⟨hsa, hsb⟩
              have hfin_ne : (⟨i0, hi0_lt⟩ : Fin k) ≠ ⟨j0, hj0_lt⟩ := by
                intro heq; exact hij_ne (congrArg Fin.val heq)
              have htrue := hs ⟨i0, hi0_lt⟩ ⟨j0, hj0_lt⟩ hfin_ne
              have hr_eq : ((i0 * k + (s ⟨i0, hi0_lt⟩ : ℕ)) * n2 + (j0 * k + (s ⟨j0, hj0_lt⟩ : ℕ))) = r := by
                rw [hsa, hsb]
                have hu_eq : i0 * k + a0 = u := by
                  rw [Nat.mul_comm]; exact Nat.div_add_mod u k
                have hv_eq : j0 * k + b0 = v := by
                  rw [Nat.mul_comm]; exact Nat.div_add_mod v k
                rw [hu_eq, hv_eq, Nat.mul_comm]
                exact Nat.div_add_mod r n2
              rw [hr_eq] at htrue
              exact hG_false htrue
            have hdisj : (s ⟨i0, hi0_lt⟩ : ℕ) ≠ a0 ∨ (s ⟨j0, hj0_lt⟩ : ℕ) ≠ b0 := by
              by_contra hcon; push_neg at hcon; exact hne_pair hcon
            rcases hdisj with hne_a | hne_b
            · refine ⟨⟨i0, hi0_lt⟩, ?_⟩
              obtain ⟨hpos, hbit⟩ := hitBit_eq_at (G := G) hr ⟨i0, hi0_lt⟩ (s ⟨i0, hi0_lt⟩)
              rw [List.getD_eq_getElem _ _ (by simpa [List.length_ofFn] using hpos),
                List.getElem_ofFn, hbit]
              rw [if_neg (by push_neg; exact ⟨hij_ne, hG_false⟩)]
              exact decide_eq_true (Or.inl ⟨rfl, hne_a⟩)
            · refine ⟨⟨j0, hj0_lt⟩, ?_⟩
              obtain ⟨hpos, hbit⟩ := hitBit_eq_at (G := G) hr ⟨j0, hj0_lt⟩ (s ⟨j0, hj0_lt⟩)
              rw [List.getD_eq_getElem _ _ (by simpa [List.length_ofFn] using hpos),
                List.getElem_ofFn, hbit]
              rw [if_neg (by push_neg; exact ⟨hij_ne, hG_false⟩)]
              exact decide_eq_true (Or.inr ⟨rfl, hne_b⟩)
      · -- Backward: KKHit → KKClique
        rintro ⟨_, s, hs⟩
        refine ⟨hlen, s, ?_⟩
        intro i j hij
        set n2 := k * k
        set u := (i : ℕ) * k + (s i : ℕ)
        set v := (j : ℕ) * k + (s j : ℕ)
        set r := u * n2 + v
        have hu_lt : u < n2 := by
          have hi : (i : ℕ) + 1 ≤ k := i.isLt
          calc u < (i : ℕ) * k + k := Nat.add_lt_add_left (s i).isLt _
            _ = ((i : ℕ) + 1) * k := by ring
            _ ≤ k * k := Nat.mul_le_mul_right k hi
        have hv_lt : v < n2 := by
          have hj : (j : ℕ) + 1 ≤ k := j.isLt
          calc v < (j : ℕ) * k + k := Nat.add_lt_add_left (s j).isLt _
            _ = ((j : ℕ) + 1) * k := by ring
            _ ≤ k * k := Nat.mul_le_mul_right k hj
        have hr_lt : r < n2 * n2 := by
          have hu1 : u + 1 ≤ n2 := hu_lt
          calc r < u * n2 + n2 := Nat.add_lt_add_left hv_lt _
            _ = (u + 1) * n2 := by ring
            _ ≤ n2 * n2 := Nat.mul_le_mul_right n2 hu1
        have hr_bound : r < (List.ofFn (hitBit G k)).length / n2 := by
          rw [List.length_ofFn, Nat.mul_div_cancel _ hn2_pos]; exact hr_lt
        obtain ⟨i', hi'⟩ := hs r hr_bound
        obtain ⟨hpos, hbit⟩ := hitBit_eq_at (G := G) hr_lt i' (s i')
        rw [List.getD_eq_getElem _ _ (by simpa [List.length_ofFn] using hpos),
          List.getElem_ofFn, hbit] at hi'
        have hr_div : r / n2 = u := by
          have heq : r = v + n2 * u := by ring
          rw [heq, Nat.add_mul_div_left _ _ hn2_pos, Nat.div_eq_of_lt hv_lt, zero_add]
        have hr_mod : r % n2 = v := by
          have heq : r = v + n2 * u := by ring
          rw [heq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hv_lt]
        have hu_div : u / k = (i : ℕ) := by
          have heq : u = (s i : ℕ) + k * (i : ℕ) := by ring
          rw [heq, Nat.add_mul_div_left _ _ hk, Nat.div_eq_of_lt (s i).isLt, zero_add]
        have hu_mod : u % k = (s i : ℕ) := by
          have heq : u = (s i : ℕ) + k * (i : ℕ) := by ring
          rw [heq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (s i).isLt]
        have hv_div : v / k = (j : ℕ) := by
          have heq : v = (s j : ℕ) + k * (j : ℕ) := by ring
          rw [heq, Nat.add_mul_div_left _ _ hk, Nat.div_eq_of_lt (s j).isLt, zero_add]
        have hv_mod : v % k = (s j : ℕ) := by
          have heq : v = (s j : ℕ) + k * (j : ℕ) := by ring
          rw [heq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (s j).isLt]
        rw [hr_div, hr_mod, hu_div, hu_mod, hv_div, hv_mod] at hi'
        by_contra hfalse
        have hij_val : (i : ℕ) ≠ (j : ℕ) := fun h => hij (Fin.ext h)
        rw [if_neg (by push_neg; exact ⟨hij_val, hfalse⟩)] at hi'
        simp only [decide_eq_true_eq] at hi'
        rcases hi' with ⟨heq, hne⟩ | ⟨heq, hne⟩
        · have : i' = i := Fin.ext heq; subst this; exact hne rfl
        · have : i' = j := Fin.ext heq; subst this; exact hne rfl
  · -- Malformed input: neither in KKClique nor in KKHit
    constructor
    · rintro ⟨h, _⟩; exact absurd h hlen
    · unfold kkCliqueToHit
      rw [if_neg hlen]
      split_ifs with hk0
      · subst hk0
        rintro ⟨hmod, _⟩
        simp at hmod
      · rintro ⟨_, s, hs⟩
        have hk : 0 < k := Nat.pos_of_ne_zero hk0
        have hn2_pos : 0 < k * k := Nat.mul_pos hk hk
        have h0 : 0 < (List.replicate (k * k) false).length / (k * k) := by
          rw [List.length_replicate, Nat.div_self hn2_pos]; exact Nat.one_pos
        obtain ⟨i, hi⟩ := hs 0 h0
        have hget : (List.replicate (k * k) false).getD (0 * (k * k) + (i : ℕ) * k + (s i : ℕ)) false = false := by
          rw [List.getD_eq_getElem?_getD]
          cases h : (List.replicate (k * k) false)[0 * (k * k) + (i : ℕ) * k + (s i : ℕ)]? with
          | none => rfl
          | some b =>
            have hmem : b ∈ List.replicate (k * k) false := List.mem_of_getElem? h
            exact List.eq_of_mem_replicate hmem
        simp [hget] at hi

/-! ### DMP vETM Time-Budget Bridge: SubexpKLK Closure & Polynomial-Overhead Absorption -/

/-- Constant functions are o(k log₂ k). -/
theorem subexpKLK_const (C : ℕ) : SubexpKLK (fun _ => C) := by
  intro m
  refine ⟨max 2 (m * C), ?_⟩
  intro k hk
  have h2 : 2 ≤ k := le_trans (le_max_left _ _) hk
  have hmc : m * C ≤ k := le_trans (le_max_right _ _) hk
  have hlog : 1 ≤ Nat.log 2 k := by
    have h22 : Nat.log 2 2 = 1 := by decide
    have := Nat.log_mono_right (b := 2) h2
    omega
  calc m * C ≤ k := hmc
    _ = k * 1 := (Nat.mul_one k).symm
    _ ≤ k * Nat.log 2 k := Nat.mul_le_mul_left k hlog

/-- Sum of two o(k log₂ k) functions is o(k log₂ k). -/
theorem subexpKLK_add {g₁ g₂ : ℕ → ℕ} (h₁ : SubexpKLK g₁) (h₂ : SubexpKLK g₂) :
    SubexpKLK (fun k => g₁ k + g₂ k) := by
  intro m
  obtain ⟨K₁, hK₁⟩ := h₁ (2 * m)
  obtain ⟨K₂, hK₂⟩ := h₂ (2 * m)
  refine ⟨max K₁ K₂, ?_⟩
  intro k hk
  have h1 := hK₁ k (le_trans (le_max_left _ _) hk)
  have h2 := hK₂ k (le_trans (le_max_right _ _) hk)
  have hsum : 2 * (m * (g₁ k + g₂ k)) ≤ 2 * (k * Nat.log 2 k) := by
    calc 2 * (m * (g₁ k + g₂ k)) = (2 * m) * g₁ k + (2 * m) * g₂ k := by ring
      _ ≤ k * Nat.log 2 k + k * Nat.log 2 k := Nat.add_le_add h1 h2
      _ = 2 * (k * Nat.log 2 k) := by ring
  exact Nat.le_of_mul_le_mul_left hsum (by omega)

/-- Polynomial-overhead absorption into the 2^(g k) * (n^c + 1) budget. -/
theorem poly_budget_absorb (g : ℕ → ℕ) (c d k n : ℕ) :
    2 ^ g k * (((n + 1) ^ d) ^ c + 1) ≤ 2 ^ (g k + d * c) * (n ^ (d * c) + 1) := by
  have hpow : ((n + 1) ^ d) ^ c = (n + 1) ^ (d * c) := (Nat.pow_mul (n + 1) d c).symm
  rw [hpow, pow_add]
  have hbase : (n + 1) ^ (d * c) + 1 ≤ 2 ^ (d * c) * (n ^ (d * c) + 1) := by
    rcases n with _ | n'
    · simp only [zero_add, one_pow]
      cases hdc : d * c with
      | zero => simp
      | succ m =>
        have : 2 ≤ 2 ^ (m + 1) := by
          calc 2 = 2 ^ 1 := by simp
            _ ≤ 2 ^ (m + 1) := Nat.pow_le_pow_right (by omega) (by omega)
        calc 1 + 1 = 2 := rfl
          _ ≤ 2 ^ (m + 1) := this
          _ ≤ 2 ^ (m + 1) * (0 ^ (m + 1) + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    · have hle : n' + 1 + 1 ≤ 2 * (n' + 1) := by omega
      have h1 : (n' + 1 + 1) ^ (d * c) ≤ (2 * (n' + 1)) ^ (d * c) := Nat.pow_le_pow_left hle _
      rw [Nat.mul_pow] at h1
      have h2 : 1 ≤ 2 ^ (d * c) := Nat.one_le_pow _ _ (by omega)
      nlinarith
  calc 2 ^ g k * ((n + 1) ^ (d * c) + 1)
      ≤ 2 ^ g k * (2 ^ (d * c) * (n ^ (d * c) + 1)) := Nat.mul_le_mul_left _ hbase
    _ = 2 ^ g k * 2 ^ (d * c) * (n ^ (d * c) + 1) := by ring

/-! ### Break tests (k = 2) -/

/-- Break test 1: complete 2×2 graph (16 trues) is in KKClique and its image is in KKHit. -/
theorem break_k2_clique :
    (List.replicate 16 true, 2) ∈ KKClique ∧ kkCliqueToHit (List.replicate 16 true, 2) ∈ KKHit := by
  have hmem : (List.replicate 16 true, 2) ∈ KKClique := by
    refine ⟨by decide, fun _ => 0, ?_⟩
    intro i j _; fin_cases i <;> fin_cases j <;> decide
  exact ⟨hmem, (kkCliqueToHit_iff _).mp hmem⟩

/-- Break test 2: empty 2×2 graph (16 falses) is not in KKClique and its image is not in KKHit. -/
theorem break_k2_nonclique :
    (List.replicate 16 false, 2) ∉ KKClique ∧ kkCliqueToHit (List.replicate 16 false, 2) ∉ KKHit := by
  have hnot : (List.replicate 16 false, 2) ∉ KKClique := by
    rintro ⟨_, s, hs⟩
    have h := hs 0 1 (by decide)
    have hlt : (((0 : Fin 2) : ℕ) * 2 + (s 0 : ℕ)) * (2 * 2) + (((1 : Fin 2) : ℕ) * 2 + (s 1 : ℕ)) < 16 := by
      omega
    rw [List.getD_eq_getElem _ _ (by simpa using hlt), List.getElem_replicate] at h
    exact Bool.false_ne_true h
  exact ⟨hnot, fun h => hnot ((kkCliqueToHit_iff _).mpr h)⟩

/-- Break test 3: malformed input ([true], 2) is rejected by both KKClique and KKHit. -/
theorem break_malformed :
    ([true], 2) ∉ KKClique ∧ kkCliqueToHit ([true], 2) ∉ KKHit := by
  have hnot : ([true], 2) ∉ KKClique := by rintro ⟨h, _⟩; simp at h
  exact ⟨hnot, fun h => hnot ((kkCliqueToHit_iff _).mpr h)⟩

end LMSCliqueToHit


