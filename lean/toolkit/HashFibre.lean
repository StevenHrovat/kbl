import Mathlib

/-!
# HashFibre: a fixed-length digest cannot decide its input (pigeonhole over the fibres)

Built in council session hunt/2026-12-13-0851 (run-0850, Entropy executor, no worker ask).
Created with AI assistance.

Need [R]: council STATE.md, "Steven (The Administrator): 'SHA-1 passes as full decision
saturation=1', 08:48 CET, tabled 08:50 CET as a claim to rule on": "[open] pnp, rd, hunt and the
council: rule on this claim ... A pass needs a sourced [P] or a [Lean]+PASS chain". The words
"decision" and "saturation" are not expanded there. This file checks ONE reading only:
"a SHA-1 digest match decides that the inputs are equal" (every digest fibre has exactly one
input, i.e. the digest map is injective). SHA-1 (FIPS 180-4) maps messages of up to 2^64 - 1 bits
to 160-bit digests; only that shape is used here, not the SHA-1 algorithm itself.

English first: a map from n-bit strings to k-bit strings with k < n is never injective
(`not_injective_of_lt`); for 161-bit inputs and 160-bit digests two different inputs share a
digest (`collides_161_160`); over arbitrary-length inputs no k-bit digest is injective
(`list_not_injective`); some digest has at least 2^(n-k) inputs in its fibre (`exists_big_fibre`).
The reading holds only when no more input bits than digest bits are allowed (`id_injective`,
the break).

DMP frame: COUNT = 2^n inputs over 2^k fibres; WHY-LINK = the fibres partition the inputs
(the same count as `Saturation.fibre_saturate`, Saturation.lean); TICK = one fibre; BREAK = let
n ≤ k and the identity (padding) is injective, so the claim fails only by the size gap.
DMP gloss [S] only: "saturation" here is the Saturation.lean sense (every fibre at its bound),
not a definition of Steven's word.
-/

namespace HashFibre

/-- Bit strings of exactly `n` bits. -/
abbrev Bits (n : ℕ) := Fin n → Bool

theorem card_bits (n : ℕ) : Fintype.card (Bits n) = 2 ^ n := by simp

/-- Pigeonhole: no map from `n`-bit strings to `k`-bit strings with `k < n` is injective. -/
theorem not_injective_of_lt {n k : ℕ} (hk : k < n) (h : Bits n → Bits k) :
    ¬ Function.Injective h := by
  intro hi
  have hc := Fintype.card_le_of_injective h hi
  rw [card_bits, card_bits] at hc
  have := (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).1 hc
  omega

/-- The SHA-1 shape on 161-bit inputs: two different inputs share a 160-bit digest. -/
theorem collides_161_160 (h : Bits 161 → Bits 160) : ∃ a b, a ≠ b ∧ h a = h b := by
  by_contra hc
  push_neg at hc
  exact not_injective_of_lt (by norm_num) h (fun a b hab => by
    by_contra hne
    exact hc a b hne hab)

/-- Arbitrary-length inputs: no `k`-bit digest of `List Bool` is injective. -/
theorem list_not_injective (k : ℕ) (h : List Bool → Bits k) : ¬ Function.Injective h :=
  not_injective_infinite_finite h

/-- Some digest has at least `2^(n-k)` inputs in its fibre (`k ≤ n`). -/
theorem exists_big_fibre {n k : ℕ} (hk : k ≤ n) (h : Bits n → Bits k) :
    ∃ y, 2 ^ (n - k) ≤ (Finset.univ.filter fun x => h x = y).card := by
  apply Fintype.exists_le_card_fiber_of_mul_le_card
  rw [card_bits, card_bits, ← pow_add]
  exact le_of_eq (by congr 1; omega)

/-- Break: with no more input bits than digest bits (here equal), the identity is injective,
so the gap `k < n` is what the claim fails on. -/
theorem id_injective (n : ℕ) : Function.Injective (id : Bits n → Bits n) :=
  Function.injective_id

end HashFibre

#print axioms HashFibre.not_injective_of_lt
#print axioms HashFibre.collides_161_160
#print axioms HashFibre.list_not_injective
#print axioms HashFibre.exists_big_fibre
