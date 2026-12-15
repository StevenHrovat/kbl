import Mathlib

/-! # OrConvZeta: the OR-convolution clause of a cubic-support row is the product clause `F S * G S = 2^|S|`
(kbl lean/toolkit)

Created with AI assistance. Council hunt/2026-12-15-0648 (run-0646-1215, Celestia executor, no worker ask).
Need evidence [P]: pnp row 2f769d93ec42 (piece 6 of 6 of a certified cut, depth 2, owner lead-equal, parent
868bc7a6c8b8; og show 06:49 CET 2026-12-15: `prove open L2 t0 r1 30p`, parked, seat open). Its statement carries the
clause `∀ s, (∑ a ∈ s.powerset, ∑ b ∈ s.powerset, if a ∪ b = s then f a * g b else 0) = 1` (OR-convolution of `f`
and `g` is the constant 1) and the clause `∀ s ⊆ U, F s = 1` with `F s = ∑ t ∈ s.powerset, f t`, `f ∅ = 1`.

English: summing an OR-convolution over the subsets of `s` gives the product of the two zeta sums (`zeta_or_conv`);
so "the OR-convolution is 1 everywhere" says exactly `F s * G s = 2^|s|` for every `s`, `G` the zeta sum of `g`
(`prod_of_conv`, `conv_of_prod`, `conv_iff_prod`). That is the hypothesis `hfg` of the toolkit's ModThreeMoments
(2di), so that file's mod-3 route applies to this row's `f` and `G`. Second brick (`vanish_of_one`): `F s = 1` on every
subset of `U` with `f ∅ = 1` forces `f t = 0` for every nonempty `t ⊆ U` (strong induction).
BREAK: `a ∪ b = s` is the OR (not disjoint) convolution; with a disjoint-union clause the product would be the
subset-convolution identity instead and `2^|s|` would not appear. The row itself stays open: neither brick refutes
its hypotheses. -/

namespace KBL.OrConvZeta

open Finset

variable {α : Type} [DecidableEq α]

/-- Summing the OR-convolution of `f` and `g` over the subsets of `s` gives the product of their zeta sums. -/
theorem zeta_or_conv (f g : Finset α → ℤ) (s : Finset α) :
    ∑ t ∈ s.powerset, (∑ a ∈ t.powerset, ∑ b ∈ t.powerset, if a ∪ b = t then f a * g b else 0)
      = (∑ a ∈ s.powerset, f a) * (∑ b ∈ s.powerset, g b) := by
  have h1 : ∀ t ∈ s.powerset,
      (∑ a ∈ t.powerset, ∑ b ∈ t.powerset, if a ∪ b = t then f a * g b else 0)
        = ∑ a ∈ s.powerset, ∑ b ∈ s.powerset, if a ∪ b = t then f a * g b else 0 := by
    intro t ht
    rw [mem_powerset] at ht
    have inner : ∀ a, (∑ b ∈ t.powerset, if a ∪ b = t then f a * g b else 0)
        = ∑ b ∈ s.powerset, if a ∪ b = t then f a * g b else 0 := by
      intro a
      apply sum_subset (powerset_mono.mpr ht)
      intro b _ hb
      rw [mem_powerset] at hb
      rw [if_neg]
      intro h; apply hb; rw [← h]; exact subset_union_right
    rw [sum_congr rfl (fun a _ => inner a)]
    apply sum_subset (powerset_mono.mpr ht)
    intro a _ ha
    rw [mem_powerset] at ha
    apply sum_eq_zero
    intro b _
    rw [if_neg]
    intro h; apply ha; rw [← h]; exact subset_union_left
  rw [sum_congr rfl h1, sum_comm, sum_mul_sum]
  apply sum_congr rfl
  intro a ha
  rw [sum_comm]
  apply sum_congr rfl
  intro b hb
  rw [sum_ite_eq, if_pos]
  rw [mem_powerset] at ha hb ⊢
  exact union_subset ha hb

/-- If the OR-convolution of `f` and `g` is `1` on every set, then `F s * G s = 2^|s|` for every `s`. -/
theorem prod_of_conv (f g : Finset α → ℤ)
    (h : ∀ s : Finset α, (∑ a ∈ s.powerset, ∑ b ∈ s.powerset, if a ∪ b = s then f a * g b else 0) = 1)
    (s : Finset α) :
    (∑ a ∈ s.powerset, f a) * (∑ b ∈ s.powerset, g b) = 2 ^ s.card := by
  rw [← zeta_or_conv, sum_congr rfl (fun t _ => h t)]
  simp [card_powerset]

/-- Converse: if `F s * G s = 2^|s|` for every `s`, the OR-convolution of `f` and `g` is `1` on every set
(strong induction: the sum over the proper subsets is `2^|s| - 1`). -/
theorem conv_of_prod (f g : Finset α → ℤ)
    (h : ∀ s : Finset α, (∑ a ∈ s.powerset, f a) * (∑ b ∈ s.powerset, g b) = 2 ^ s.card) :
    ∀ s : Finset α, (∑ a ∈ s.powerset, ∑ b ∈ s.powerset, if a ∪ b = s then f a * g b else 0) = 1 := by
  intro s
  induction s using Finset.strongInduction with
  | H s ih =>
    have hz := zeta_or_conv f g s
    rw [h s, ← sum_erase_add _ _ (mem_powerset_self s)] at hz
    have hrest : ∑ t ∈ s.powerset.erase s,
        (∑ a ∈ t.powerset, ∑ b ∈ t.powerset, if a ∪ b = t then f a * g b else 0)
          = ∑ t ∈ s.powerset.erase s, (1 : ℤ) := by
      apply sum_congr rfl
      intro t ht
      rw [mem_erase, mem_powerset] at ht
      exact ih t (ssubset_of_subset_of_ne ht.2 ht.1)
    rw [hrest, sum_const, card_erase_of_mem (mem_powerset_self s), card_powerset] at hz
    have h2 : (1 : ℕ) ≤ 2 ^ s.card := Nat.one_le_two_pow
    have hc : (((2 ^ s.card - 1 : ℕ) • (1 : ℤ)) : ℤ) = (2 : ℤ) ^ s.card - 1 := by
      rw [nsmul_eq_mul, mul_one, Nat.cast_sub h2]
      push_cast; ring
    rw [hc] at hz
    linarith

/-- The two clauses say the same thing. -/
theorem conv_iff_prod (f g : Finset α → ℤ) :
    (∀ s : Finset α, (∑ a ∈ s.powerset, ∑ b ∈ s.powerset, if a ∪ b = s then f a * g b else 0) = 1) ↔
      ∀ s : Finset α, (∑ a ∈ s.powerset, f a) * (∑ b ∈ s.powerset, g b) = 2 ^ s.card :=
  ⟨fun h => prod_of_conv f g h, fun h => conv_of_prod f g h⟩

/-- Moebius vanishing: `F s = 1` on every subset of `U` and `f ∅ = 1` force `f t = 0` for nonempty `t ⊆ U`. -/
theorem vanish_of_one (f : Finset α → ℤ) (U : Finset α) (h0 : f ∅ = 1)
    (hU : ∀ s ⊆ U, ∑ t ∈ s.powerset, f t = 1) :
    ∀ t : Finset α, t ⊆ U → t.Nonempty → f t = 0 := by
  intro t
  induction t using Finset.strongInduction with
  | H t ih =>
    intro htU hne
    have hs := hU t htU
    rw [← sum_erase_add _ _ (mem_powerset_self t)] at hs
    have hrest : ∑ x ∈ t.powerset.erase t, f x = 1 := by
      rw [sum_eq_single (∅ : Finset α)]
      · exact h0
      · intro b hb hbne
        rw [mem_erase, mem_powerset] at hb
        exact ih b (ssubset_of_subset_of_ne hb.2 hb.1) (hb.2.trans htU) (nonempty_iff_ne_empty.mpr hbne)
      · intro h
        exfalso
        apply h
        rw [mem_erase, mem_powerset]
        exact ⟨hne.ne_empty.symm, empty_subset _⟩
    linarith

/-- Row 2f769d93ec42 in product form: its convolution clause gives `F s * G s = 2^|s|` for every `s`, in particular
`F univ * G univ = 2^m`; its `U`-clause with `f ∅ = 1` gives `f t = 0` on every nonempty `t ⊆ U`. -/
theorem row_2f769d93ec42_product (m : ℕ) (f g : Finset (Fin m) → ℤ) (U : Finset (Fin m))
    (hU : ∀ s ⊆ U, ∑ t ∈ s.powerset, f t = 1) (h0 : f ∅ = 1)
    (hconv : ∀ s : Finset (Fin m),
      (∑ a ∈ s.powerset, ∑ b ∈ s.powerset, if a ∪ b = s then f a * g b else 0) = 1) :
    (∀ s : Finset (Fin m), (∑ a ∈ s.powerset, f a) * (∑ b ∈ s.powerset, g b) = 2 ^ s.card) ∧
      (∀ t : Finset (Fin m), t ⊆ U → t.Nonempty → f t = 0) :=
  ⟨prod_of_conv f g hconv, vanish_of_one f U h0 hU⟩

end KBL.OrConvZeta

#print axioms KBL.OrConvZeta.conv_iff_prod
#print axioms KBL.OrConvZeta.row_2f769d93ec42_product
