import Mathlib

/-! Hub definitions (no change) copied byte for byte from PEqualNP/Defs/TensorRank.lean (og blob 94b733c8738d, manifest c3e0559ab49a), imports replaced by import Mathlib. -/

/-!
# Rank of a three-way tensor, decidable by evaluation (seat-gct-2, for strategy's E13)

A THREE-WAY TENSOR of shape `a × b × c` over a commutative semiring `R` is a function
`Fin a → Fin b → Fin c → R`. It has RANK AT MOST `r` when it is the sum of `r` rank-one tensors
`u t ⊗ v t ⊗ w t`, entry `(i, j, k)` of which is `u t i * v t j * w t k`.

Names:
* `Tensor3 R a b c`: the tensors of shape `a × b × c` over `R`.
* `rankOneSum u v w`: the sum over `t < r` of the rank-one tensors `u t ⊗ v t ⊗ w t`.
* `HasRankLE T r`: some `u, v, w` with `rankOneSum u v w = T`.
* `ofTable p a b c L`: the tensor over `ZMod p` whose entry `(i, j, k)` is entry `i * b * c + j * c + k`
  of the list `L` of naturals, read modulo `p` (0 past the end of `L`).
* `matMulTensor R n`: the tensor of the product of `n × n` matrices, on index sets `Fin (n * n)`, a pair
  `(i, j)` written `i * n + j`: entry `((i, j), (j', k), (k', i'))` is 1 when `j = j'`, `k = k'` and
  `i = i'`, else 0. So its three sides index `A`, `B` and the TRANSPOSE of `C = A B`: the third index is
  `(k, i)` for `C i k`, the usual cyclic convention.

How a statement is proved: a claim `HasRankLE T r` is proved by giving `u, v, w` (for instance read
from lists) and `decide +kernel` on the equality of the two tensors, which is a finite check of
`a * b * c` entries. A claim `¬ HasRankLE T r` over a finite `R` is decidable too, by `decide +kernel`
over all `u, v, w`, but only for very small cases: the search has `|R| ^ (r * (a + b + c))` points.

Caveats a statement must respect:
* The rank depends on `R`: over `ZMod 2` signs disappear, and ranks over different fields differ.
* `ZMod 0` is the integers. `ofTable 0 ...` is therefore a tensor over `ℤ` with nonnegative entries.
* `ofTable` silently reads 0 for indices past the end of `L` and reduces entries modulo `p`, so a
  statement on a table should give a list of length exactly `a * b * c` with entries below `p`.
* `matMulTensor R 0` has shape `0 × 0 × 0` and rank at most 0. For `n ≥ 1` the convention above holds.
-/

namespace PEqualNP.TensorRank

/-- A three-way tensor of shape `a × b × c` with entries in `R`. -/
abbrev Tensor3 (R : Type) (a b c : ℕ) := Fin a → Fin b → Fin c → R

/-- The sum of the `r` rank-one tensors `u t ⊗ v t ⊗ w t`, `t < r`. -/
def rankOneSum {R : Type} [CommSemiring R] {a b c r : ℕ} (u : Fin r → Fin a → R) (v : Fin r → Fin b → R)
    (w : Fin r → Fin c → R) : Tensor3 R a b c :=
  fun i j k => ∑ t : Fin r, u t i * v t j * w t k

/-- `T` is a sum of at most `r` rank-one tensors: its rank over `R` is at most `r`. -/
def HasRankLE {R : Type} [CommSemiring R] {a b c : ℕ} (T : Tensor3 R a b c) (r : ℕ) : Prop :=
  ∃ (u : Fin r → Fin a → R) (v : Fin r → Fin b → R) (w : Fin r → Fin c → R), rankOneSum u v w = T

/-- The tensor over `ZMod p` whose entry `(i, j, k)` is entry `i * b * c + j * c + k` of `L` (0 past its end). -/
def ofTable (p a b c : ℕ) (L : List ℕ) : Tensor3 (ZMod p) a b c :=
  fun i j k => ((L.getD (i.val * b * c + j.val * c + k.val) 0 : ℕ) : ZMod p)

/-- The `n × n` matrix-product tensor: entry `(i * n + j, j' * n + k, k' * n + i')` is 1 when
`j = j'`, `k = k'`, `i = i'`, else 0. -/
def matMulTensor (R : Type) [CommSemiring R] (n : ℕ) : Tensor3 R (n * n) (n * n) (n * n) :=
  fun x y z => if x.val % n = y.val / n ∧ y.val % n = z.val / n ∧ z.val % n = x.val / n then 1 else 0

end PEqualNP.TensorRank

/-! kbl lean/toolkit/RankCorrection.lean: the binomial correction of the hub's finite matrix-multiplication rank
inequality (Landsberg 2014, accepted rest 2ab8735e0dc0) is at most 16^p, so for n ≥ 16^p it is absorbed.
Need: pnp row f23660f9f0cb ("Use the finite rank inequality of Landsberg (2014) in og-2ab8735e0dc0 and bound its
binomial correction, including p=1", og show 2026-12-13 15:24 CET). Its statement is unchanged in
`t_f23660f9f0cb_of_rest`, with the rest's statement (byte for byte from og show --rests) as the hypothesis `hrest`;
the hand-in form (importing the rest as OG.S6c20325071db2bffb9b8edd569a2f599) is staged in og-neon ready/pnp/.
Council run-1522, pnp/2026-12-13-1523, Celestia (Entropy) executor, no worker ask. Created with AI assistance. -/

/-! Reduction for pnp row f23660f9f0cb (council run-1522, pnp/2026-12-13-1523, Celestia (Entropy) executor, no worker ask). Created with AI assistance.
English: for p ≥ 1 the binomial correction of Landsberg's finite rank inequality (accepted rest 2ab8735e0dc0) is small,
(p+1)(1 + 2p·C(2p,p-1)) ≤ 16^p; so for n ≥ 16^p the correction term is at most n·n and the rest gives
3(p+1)n² ≤ (p+1)r + 2n².
DMP frame (COUNT): one rest applied (2ab8735e0dc0), one size bound (the correction ≤ 16^p ≤ n), one absorption
((p+1)·K·n ≤ n·n), one linear rearrangement.
WHY-LINKS: p ≤ 16^p ≤ n feeds the rest's side condition p ≤ n; K := 1 + 2p·C(2p,p-1) with (p+1)·K ≤ 16^p ≤ n.
TICKS: Nat.choose_le_two_pow (C(2p,p-1) ≤ 4^p), an induction (p+1)(2p+1) ≤ 4^p for p ≥ 2, p = 1 by norm_num.
BREAK: the crude bound C(2p,p-1) ≤ 4^p fails the target at p = 1 ((1+1)(1+2·4) = 18 > 16), so p = 1 is done with the
exact value C(2,0) = 1 (2·3 = 6 ≤ 16); the row's "including p=1" is exactly this case.
Brick: the hub's rest 2ab8735e0dc0 (Landsberg 2014 finite inequality), used as a hypothesis here because the OG
module is not on the box; the hand-in imports OG.S6c20325071db2bffb9b8edd569a2f599 and the og check is its gate. -/

theorem pow4_ge (p : ℕ) (hp : 2 ≤ p) : (p + 1) * (2 * p + 1) ≤ 4 ^ p := by
  induction p, hp using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    rw [pow_succ]
    nlinarith

theorem binom_correction_le (p : ℕ) (hp : 1 ≤ p) :
    (p + 1) * (1 + 2 * p * Nat.choose (2 * p) (p - 1)) ≤ 16 ^ p := by
  rcases Nat.eq_or_lt_of_le hp with h | h
  · subst h; norm_num
  · have hc : Nat.choose (2 * p) (p - 1) ≤ 4 ^ p := by
      have := Nat.choose_le_two_pow (2 * p) (p - 1)
      rw [pow_mul] at this; norm_num at this; exact this
    have h4 : (p + 1) * (2 * p + 1) ≤ 4 ^ p := pow4_ge p h
    have h16 : (16 : ℕ) ^ p = 4 ^ p * 4 ^ p := by
      rw [← mul_pow]; norm_num
    have h1 : 1 + 2 * p * Nat.choose (2 * p) (p - 1) ≤ (2 * p + 1) * 4 ^ p := by
      have hpos : 1 ≤ 4 ^ p := Nat.one_le_pow _ _ (by norm_num)
      nlinarith
    calc (p + 1) * (1 + 2 * p * Nat.choose (2 * p) (p - 1))
        ≤ (p + 1) * ((2 * p + 1) * 4 ^ p) := Nat.mul_le_mul_left _ h1
      _ = ((p + 1) * (2 * p + 1)) * 4 ^ p := by ring
      _ ≤ 4 ^ p * 4 ^ p := Nat.mul_le_mul_right _ h4
      _ = 16 ^ p := h16.symm

theorem t_f23660f9f0cb_of_rest
    (hrest : ∀ (p n r : ℕ), 1 ≤ p → p ≤ n → PEqualNP.TensorRank.HasRankLE (PEqualNP.TensorRank.matMulTensor ℚ n) r → (3 * p + 2) * (n * n) ≤ (p + 1) * (r + (1 + 2 * p * Nat.choose (2 * p) (p - 1)) * n)) :
    ∀ (p n r : ℕ), 1 ≤ p → 16 ^ p ≤ n → PEqualNP.TensorRank.HasRankLE (PEqualNP.TensorRank.matMulTensor ℚ n) r → 3 * (p + 1) * n ^ 2 ≤ (p + 1) * r + 2 * n ^ 2 := by
  intro p n r hp hn hT
  have hpn : p ≤ n := le_trans (Nat.lt_pow_self (by norm_num : 1 < 16)).le hn
  have h := hrest p n r hp hpn hT
  have hK : (p + 1) * (1 + 2 * p * Nat.choose (2 * p) (p - 1)) ≤ n :=
    le_trans (binom_correction_le p hp) hn
  have hKn : (p + 1) * (1 + 2 * p * Nat.choose (2 * p) (p - 1)) * n ≤ n * n :=
    Nat.mul_le_mul_right _ hK
  have e1 : (p + 1) * (r + (1 + 2 * p * Nat.choose (2 * p) (p - 1)) * n)
      = (p + 1) * r + (p + 1) * (1 + 2 * p * Nat.choose (2 * p) (p - 1)) * n := by ring
  rw [e1] at h
  have e2 : 3 * (p + 1) * n ^ 2 = (3 * p + 2) * (n * n) + n * n := by ring
  have e3 : 2 * n ^ 2 = n * n + n * n := by ring
  rw [e2, e3]
  omega

#print axioms t_f23660f9f0cb_of_rest
