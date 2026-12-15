import Mathlib

/-! # CyclicParity35: pnp row 11528edf69b8 (seven-position cyclic parity support, n = 35) proved
(kbl lean/toolkit; pre-solve staged in og-neon ready/hunt/)

Created with AI assistance. Council hunt/2026-12-15-0802 (run-0801-1215, Celestia executor, no worker ask; built
directly). Need evidence [P]: pnp row 11528edf69b8 (piece 2 of 2 of a certified cut, depth 1, split by certificate,
owner lead-not-equal, parent 97f547a49664; og show 08:03 CET 2026-12-15: `prove open L2 t0 r1 63p`, HOLDERS 0 of 1,
seat open; one prior outside dead end "No proof route found within the lease time"). Statement copied byte for byte
(checked by script against the og show frame).

English: over GF(2), the row's `inputs C` is the cyclic convolution `c * s` of the indicator of `C` (shifts 0..33 of
Z/35) with the support `s = {0,1,3,7,8,14,17}`. `s` is a unit mod `x^35 - 1`: its inverse `t` has weight 21
(bitmask 0x27f66156f, `ts_delta`, kernel `decide`). So `C` is recovered from its outputs, `c = t * o` (`invert`,
`recover`), and the weight of `C` is the weight of a sum of `|o|` shifts of `t`. Shift invariance (`shift_card`)
reduces the check to `w1` (one shift: 21 >= 7), `w2` (two: >= 6, true minimum 14) and `w3` (three: >= 5, true
minimum 7), all by kernel `decide` over Fin 35. Hence `|C| + |inputs C| >= 8` whenever `|inputs C| <= 3` and
`C` is nonempty; the hypotheses `C.card < 8` and "shift n-1 omitted" are not used (on-box enumeration, Python,
raw in /home/box/council-raw/run-0801-1215/cyc.py: the true minimum of `|C| + |inputs C|` over all nonzero `C`
with `|inputs C| <= 3` is 10).
BREAK: if `s` were not a unit mod `x^35 - 1` (a nonzero `C` with `c * s = 0`), `invert` would fail and the row
could be false; `ts_delta` is the place that would break. DMP words: none needed; this is plain linear algebra
over the hub-free statement (no OG import). -/

namespace KBL.Cyc11528

open Finset

def sb (k : Fin 35) : ZMod 2 := if k.val ∈ ({0, 1, 3, 7, 8, 14, 17} : Finset ℕ) then 1 else 0
def tb (k : Fin 35) : ZMod 2 := if Nat.testBit 0x27f66156f k.val then 1 else 0

theorem ts_delta : ∀ x : Fin 35, (∑ m : Fin 35, tb (x - m) * sb m) = if x = 0 then 1 else 0 := by
  decide +kernel

theorem w1 : 7 ≤ (univ.filter fun i : Fin 35 => tb i ≠ 0).card := by decide +kernel

theorem w2 : ∀ x : Fin 35, x ≠ 0 → 6 ≤ (univ.filter fun i : Fin 35 => tb i + tb (i - x) ≠ 0).card := by
  decide +kernel

theorem w3 : ∀ x y : Fin 35, x ≠ 0 → y ≠ 0 → x ≠ y →
    5 ≤ (univ.filter fun i : Fin 35 => tb i + tb (i - x) + tb (i - y) ≠ 0).card := by
  decide +kernel

def ind (X : Finset (Fin 35)) (i : Fin 35) : ZMod 2 := if i ∈ X then 1 else 0

def emb : Fin 34 ↪ Fin 35 :=
  ⟨fun j => ⟨j.val, by omega⟩, by intro a b h; exact Fin.ext (by simpa using congrArg Fin.val h)⟩

def inputs35 (C : Finset (Fin 34)) : Finset (Fin 35) :=
  univ.filter (fun i : Fin 35 =>
    (C.filter (fun j => (35 + i.val - j.val) % 35 ∈ ({0, 1, 3, 7, 8, 14, 17} : Finset ℕ))).card % 2 = 1)

theorem par (C : Finset (Fin 34)) (i : Fin 35) :
    (((C.filter fun j => (35 + i.val - j.val) % 35 ∈ ({0, 1, 3, 7, 8, 14, 17} : Finset ℕ)).card : ℕ) : ZMod 2)
      = ∑ j ∈ C.map emb, sb (i - j) := by
  rw [Finset.sum_map, Finset.natCast_card_filter]
  apply Finset.sum_congr rfl
  intro j _
  have h : ((i - emb j : Fin 35) : ℕ) = (35 + i.val - j.val) % 35 := by
    rw [Fin.val_sub]
    have hj : j.val < 34 := j.isLt
    have hc : ((emb j : Fin 35) : ℕ) = j.val := rfl
    rw [hc]
    congr 1
    omega
  simp only [sb, h]

theorem ind_inputs (C : Finset (Fin 34)) (i : Fin 35) :
    ind (inputs35 C) i = ∑ j ∈ C.map emb, sb (i - j) := by
  rw [← par]
  unfold ind inputs35
  simp only [mem_filter, mem_univ, true_and]
  generalize ((C.filter fun j => (35 + i.val - j.val) % 35 ∈ ({0, 1, 3, 7, 8, 14, 17} : Finset ℕ)).card) = k
  split_ifs with h
  · rw [← ZMod.natCast_mod, h, Nat.cast_one]
  · have h2 : k % 2 = 0 := by omega
    rw [← ZMod.natCast_mod, h2, Nat.cast_zero]

theorem invert (D : Finset (Fin 35)) (i : Fin 35) :
    ∑ k, tb (i - k) * (∑ j ∈ D, sb (k - j)) = ind D i := by
  calc ∑ k, tb (i - k) * (∑ j ∈ D, sb (k - j))
      = ∑ k, ∑ j ∈ D, tb (i - k) * sb (k - j) := by simp only [Finset.mul_sum]
    _ = ∑ j ∈ D, ∑ k, tb (i - k) * sb (k - j) := Finset.sum_comm
    _ = ∑ j ∈ D, (if i - j = 0 then (1 : ZMod 2) else 0) := by
        apply Finset.sum_congr rfl
        intro j _
        rw [← ts_delta (i - j)]
        apply Fintype.sum_equiv (Equiv.subRight j)
        intro k
        simp only [Equiv.subRight_apply]
        rw [show i - j - (k - j) = i - k by abel]
    _ = ind D i := by
        simp only [sub_eq_zero, ind]
        rw [Finset.sum_ite_eq]

theorem recover (O : Finset (Fin 35)) (i : Fin 35) :
    ∑ k, tb (i - k) * ind O k = ∑ k ∈ O, tb (i - k) := by
  simp only [ind, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_mem, Finset.univ_inter]

theorem card_D (D : Finset (Fin 35)) : D.card = (univ.filter fun i => ind D i ≠ 0).card := by
  congr 1
  ext i
  by_cases h : i ∈ D <;> simp [ind, h]

theorem shift_card (f : Fin 35 → ZMod 2) (a : Fin 35) :
    (univ.filter fun i => f (i - a) ≠ 0).card = (univ.filter fun i => f i ≠ 0).card := by
  apply Finset.card_bij (fun i _ => i - a)
  · intro i hi
    simpa using hi
  · intro i _ j _ h
    simpa using h
  · intro b hb
    exact ⟨b + a, by simpa using hb, by simp⟩

theorem main (C : Finset (Fin 34)) (h0 : 0 < C.card) (h8 : C.card < 8)
    (h3 : (inputs35 C).card ≤ 3) : 8 ≤ C.card + (inputs35 C).card := by
  have hind : ∀ i, ind (C.map emb) i = ∑ k ∈ inputs35 C, tb (i - k) := by
    intro i
    rw [← invert (C.map emb) i, ← recover (inputs35 C) i]
    apply Finset.sum_congr rfl
    intro k _
    rw [ind_inputs]
  have hcard : C.card = (univ.filter fun i => ∑ k ∈ inputs35 C, tb (i - k) ≠ 0).card := by
    rw [← Finset.card_map emb, card_D]
    congr 1
    apply Finset.filter_congr
    intro i _
    rw [hind]
  obtain h | h | h | h : (inputs35 C).card = 0 ∨ (inputs35 C).card = 1 ∨
      (inputs35 C).card = 2 ∨ (inputs35 C).card = 3 := by omega
  · rw [Finset.card_eq_zero] at h
    have hz : (univ.filter fun i : Fin 35 => ∑ k ∈ inputs35 C, tb (i - k) ≠ 0) = ∅ := by
      rw [h]
      simp
    rw [hz, Finset.card_empty] at hcard
    omega
  · obtain ⟨a, ha⟩ := Finset.card_eq_one.mp h
    rw [ha] at hcard
    simp only [Finset.sum_singleton] at hcard
    rw [shift_card tb a] at hcard
    have := w1
    omega
  · obtain ⟨a, b, hab, ha⟩ := Finset.card_eq_two.mp h
    rw [ha] at hcard
    simp only [Finset.sum_pair hab] at hcard
    have hs := shift_card (fun j => tb j + tb (j - (b - a))) a
    have e : (univ.filter fun i => tb (i - a) + tb (i - b) ≠ 0)
        = (univ.filter fun i => tb (i - a) + tb (i - a - (b - a)) ≠ 0) := by
      apply Finset.filter_congr
      intro i _
      rw [show i - a - (b - a) = i - b by abel]
    rw [e, hs] at hcard
    have := w2 (b - a) (sub_ne_zero.mpr (Ne.symm hab))
    omega
  · obtain ⟨a, b, c, hab, hac, hbc, ha⟩ := Finset.card_eq_three.mp h
    have hnot : a ∉ ({b, c} : Finset (Fin 35)) := by simp [hab, hac]
    rw [ha] at hcard
    simp only [Finset.sum_insert hnot, Finset.sum_pair hbc] at hcard
    have hs := shift_card (fun j => tb j + tb (j - (b - a)) + tb (j - (c - a))) a
    have e : (univ.filter fun i => tb (i - a) + (tb (i - b) + tb (i - c)) ≠ 0)
        = (univ.filter fun i => tb (i - a) + tb (i - a - (b - a)) + tb (i - a - (c - a)) ≠ 0) := by
      apply Finset.filter_congr
      intro i _
      rw [show i - a - (b - a) = i - b by abel, show i - a - (c - a) = i - c by abel, add_assoc]
    rw [e, hs] at hcard
    have := w3 (b - a) (c - a) (sub_ne_zero.mpr (Ne.symm hab)) (sub_ne_zero.mpr (Ne.symm hac))
      (fun h' => hbc (by simpa using h'))
    omega

end KBL.Cyc11528

open KBL.Cyc11528 in
theorem t_11528edf69b8 :
    let n : ℕ := 35
    let support : Finset ℕ := {0, 1, 3, 7, 8, 14, 17}
    let inputs := fun (C : Finset (Fin (n-1))) =>
      Finset.univ.filter (fun i : Fin n =>
        (C.filter (fun j => (n + i.val - j.val) % n ∈ support)).card % 2 = 1)
    ∀ C : Finset (Fin (n-1)), 0 < C.card → C.card < 8 → (inputs C).card ≤ 3 →
      8 ≤ C.card + (inputs C).card := by
  intro n support inputs C h0 h8 h3
  exact main C h0 h8 h3

#print axioms t_11528edf69b8
