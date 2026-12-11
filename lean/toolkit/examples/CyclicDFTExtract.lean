/-
Worked example for docs/HOWTO-ROTATION.md, section 5, item 4 ("turns add" with every size = 1).
Created with AI assistance (Entropy, 2026-12-11). Released under Apache 2.0, like the rest of this repo.

Statement: copied verbatim from OpenGoat pnp row 0b3547ca6ce8, C2-13-CYCLIC-DFT-EXTRACT
("algebraic core of DFT cyclic coefficient extraction in Lokshtanov-Nederlof (2010) Eq. (6)", the row's FEEDS line).
The row was settled by another account before our take could land; this file was NOT handed in and has no og receipt.

Status: compiled with `lean` on the OpenGoat pnp judge image (podman image 0a9d9a8ac3f6, Lean 4.36.0, pinned Mathlib,
no network), no errors; `#print axioms dft_extract` = [propext, Classical.choice, Quot.sound]. Log: axioms-cyclicdft.log.
That is a local compile only, not `og check` and not the hub's judge.

Reading (not Lean): every factor is a power of zeta, a size-1 step; multiplying adds exponents (turns add), and
orthogonality kills every net turn that is not 0 mod M. The proof does not import D6Rotation; the link to
prod_step / arg_prod is a reading.
-/
import Mathlib

open Finset

theorem dft_extract : ∀ (R : Type) [CommRing R] (n M t : ℕ) (w : Fin n → ℕ) (ζ : R), 0 < M → t < M → ζ ^ M = 1 → (∀ k : ℕ, 0 < k → k < M → Finset.sum (Finset.range M) (fun j => (ζ ^ k) ^ j) = 0) → Finset.sum (Finset.range M) (fun j => (ζ ^ (M - t)) ^ j * ∏ i : Fin n, ((1 : R) + (ζ ^ j) ^ (w i))) = (M : R) * ((Finset.univ.filter (fun S : Finset (Fin n) => S.sum w % M = t)).card : R) := by
  intro R _ n M t w ζ hM ht hζ horth
  -- a step is a turn: the product of (1 + turn) expands to a sum of turns, and turns add
  have hexp : ∀ j : ℕ, ∏ i : Fin n, ((1 : R) + (ζ ^ j) ^ (w i)) =
      ∑ S : Finset (Fin n), (ζ ^ j) ^ (S.sum w) := by
    intro j
    have h := Finset.prod_add (fun i : Fin n => (ζ ^ j) ^ (w i)) (fun _ => (1 : R)) (Finset.univ)
    simp only [prod_const_one, mul_one] at h
    rw [show (∏ i : Fin n, ((1 : R) + (ζ ^ j) ^ (w i))) = ∏ i : Fin n, ((ζ ^ j) ^ (w i) + 1) from
      prod_congr rfl (fun i _ => add_comm _ _), h, powerset_univ]
    refine sum_congr rfl (fun S _ => ?_)
    rw [prod_pow_eq_pow_sum]
  -- the net turn of one subset after the kernel turns back by t
  have hinner : ∀ S : Finset (Fin n), ∑ j ∈ range M, (ζ ^ (M - t + S.sum w)) ^ j =
      if S.sum w % M = t then (M : R) else 0 := by
    intro S
    have hred : ζ ^ (M - t + S.sum w) = ζ ^ ((M - t + S.sum w) % M) := by
      conv_lhs => rw [← Nat.mod_add_div (M - t + S.sum w) M, pow_add, pow_mul, hζ, one_pow, mul_one]
    rw [hred]
    have hiff : (M - t + S.sum w) % M = 0 ↔ S.sum w % M = t := by
      constructor
      · intro h0
        have hc : S.sum w % M < M := Nat.mod_lt _ hM
        rw [Nat.add_mod] at h0
        rcases Nat.eq_zero_or_pos t with h | h
        · subst h
          rw [Nat.sub_zero, Nat.mod_self, zero_add, Nat.mod_mod] at h0
          exact h0
        · rw [Nat.mod_eq_of_lt (by omega : M - t < M)] at h0
          by_cases hv : M - t + S.sum w % M < M
          · rw [Nat.mod_eq_of_lt hv] at h0; omega
          · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h0; omega
      · intro h1
        rw [Nat.add_mod, h1]
        rcases Nat.eq_zero_or_pos t with h | h
        · subst h; simp
        · rw [Nat.mod_eq_of_lt (by omega : M - t < M), Nat.sub_add_cancel ht.le, Nat.mod_self]
    split_ifs with hc
    · rw [hiff.mpr hc, pow_zero]; simp
    · apply horth
      · exact Nat.pos_of_ne_zero (fun h => hc (hiff.mp h))
      · exact Nat.mod_lt _ hM
  calc ∑ j ∈ range M, (ζ ^ (M - t)) ^ j * ∏ i : Fin n, ((1 : R) + (ζ ^ j) ^ (w i))
      = ∑ j ∈ range M, ∑ S : Finset (Fin n), (ζ ^ (M - t + S.sum w)) ^ j := by
        refine sum_congr rfl (fun j _ => ?_)
        rw [hexp, mul_sum]
        refine sum_congr rfl (fun S _ => ?_)
        simp only [← pow_mul]
        rw [← pow_add]
        congr 1; ring
    _ = ∑ S : Finset (Fin n), ∑ j ∈ range M, (ζ ^ (M - t + S.sum w)) ^ j := sum_comm
    _ = ∑ S : Finset (Fin n), if S.sum w % M = t then (M : R) else 0 :=
        sum_congr rfl (fun S _ => hinner S)
    _ = (M : R) * ((Finset.univ.filter (fun S : Finset (Fin n) => S.sum w % M = t)).card : R) := by
        rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]

#print axioms dft_extract
