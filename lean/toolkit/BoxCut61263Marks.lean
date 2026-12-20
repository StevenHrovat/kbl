import Mathlib

/-!
# BoxCut61263Marks: forced slot-membership and H-cardinality bounds for certified cut 8afc86b894be

Companion brick to `BoxCut61263Index.lean` for the two open Tier-2 pieces of the unforced branch
of `og-61263ad7efcd` (`a18e66d20cea` and `a25c638edb9a`).

For any 14-box cover `R : Fin 14 → Finset (Fin 25)` satisfying the common opening, mark, and
unforced-branch hypotheses of both pieces (with `i = 12`, `j = 4`, `H = {t | 12 ∈ R t}`):
* `slot4_mem_H`: slot `4` is forced into `H` (via `marks 2 = (12, 12)`).
* `slot0_not_mem_H`, `slot1_not_mem_H`, `slot5_not_mem_H`, `slot6_not_mem_H`: slots `0, 1, 5, 6`
  are excluded from `H` (`12 ∉ R 0`, `12 ∉ R 1`, `free 12 24 = false`, `free 12 27 = false`).
* `slot5_not_col_j`: slot `5` cannot contain column `j = 4` (`free 14 4 = false`).
* `H_card_le_9`: together with the unforced-branch hypothesis `∃ t, 8 ≤ t.val ∧ 12 ∉ R t`,
  at least 5 slots miss row `12`, so `H.card ≤ 9`.
* `H_lower_card_le_4`: at most 4 of the 8 lower slots `{0..7}` lie in `H` (all within `{2,3,4,7}`).
* `H_upper_card_ge_1` and `H_upper_card_ge_2`: when `5 ≤ H.card` (resp. `6 ≤ H.card`), at least
  1 (resp. 2) upper slots `t ≥ 8` must lie in `H`.

Built in council session pnp/2026-12-20-0835; compiled first-hand with `leancheck` on Lean 4.36.0
(PASS sidecar `BoxCut61263Marks.lean.check`). Created with AI assistance.
-/

namespace BoxCut61263Marks

def table : List ℕ :=
  [34636833,35719234,37884036,42213640,50872848,69345793,71581730,76022852,83921032,68227344,
   138938625,142643714,151068708,135413832,136578192,276906113,285345026,269748740,271061032,
   272670800,553914433,538452098,539017476,541132296,545392688]

def free (x : Fin 25) (y : Fin 30) : Bool := (table.getD x.val 0).testBit y.val = false

def cols (S : Finset (Fin 25)) : Finset (Fin 30) :=
  Finset.univ.filter fun y => ∀ x ∈ S, free x y = true

def B : Finset (Fin 25) := {1, 5, 10, 21}

def R0 : Finset (Fin 25) := {0, 1, 5, 6, 13, 23}

def marks : Fin 6 → Fin 25 × Fin 30 :=
  ![(2, 18), (11, 7), (12, 12), (14, 24), (17, 27), (20, 9)]

theorem marks_all_free : ∀ k : Fin 6, free (marks k).1 (marks k).2 = true := by decide

theorem free_12_24_false : free 12 24 = false := by decide

theorem free_12_27_false : free 12 27 = false := by decide

theorem free_14_4_false : free 14 4 = false := by decide

theorem not_mem_R0_12 : (12 : Fin 25) ∉ R0 := by decide

theorem not_mem_B_12 : (12 : Fin 25) ∉ B := by decide

section Hypotheses

variable (R : Fin 14 → Finset (Fin 25))
variable (hR0 : R 0 = R0)
variable (hR1 : R 1 = B)
variable (hMarks : ∀ k : Fin 6,
  let t := Fin.ofNat 14 (k.val + 2)
  (marks k).1 ∈ R t ∧ (marks k).2 ∈ cols (R t))

def H (R : Fin 14 → Finset (Fin 25)) : Finset (Fin 14) :=
  Finset.univ.filter fun t => (12 : Fin 25) ∈ R t

include hR0 in
theorem slot0_not_mem_H : (0 : Fin 14) ∉ H R := by
  simp [H, hR0, not_mem_R0_12]

include hR1 in
theorem slot1_not_mem_H : (1 : Fin 14) ∉ H R := by
  simp [H, hR1, not_mem_B_12]

include hMarks in
theorem slot4_mem_H : (4 : Fin 14) ∈ H R := by
  have h := (hMarks 2).1
  simpa [H, marks] using h

include hMarks in
theorem slot5_not_mem_H : (5 : Fin 14) ∉ H R := by
  intro hmem
  have h12 : (12 : Fin 25) ∈ R 5 := (Finset.mem_filter.mp hmem).2
  have h24 : (24 : Fin 30) ∈ cols (R 5) := by simpa [marks] using (hMarks 3).2
  have hfree : free 12 24 = true := (Finset.mem_filter.mp h24).2 12 h12
  rw [free_12_24_false] at hfree
  exact Bool.false_ne_true hfree

include hMarks in
theorem slot6_not_mem_H : (6 : Fin 14) ∉ H R := by
  intro hmem
  have h12 : (12 : Fin 25) ∈ R 6 := (Finset.mem_filter.mp hmem).2
  have h27 : (27 : Fin 30) ∈ cols (R 6) := by simpa [marks] using (hMarks 4).2
  have hfree : free 12 27 = true := (Finset.mem_filter.mp h27).2 12 h12
  rw [free_12_27_false] at hfree
  exact Bool.false_ne_true hfree

include hMarks in
theorem slot5_not_col_j : (4 : Fin 30) ∉ cols (R 5) := by
  intro h4
  have h14 : (14 : Fin 25) ∈ R 5 := by simpa [marks] using (hMarks 3).1
  have hfree : free 14 4 = true := (Finset.mem_filter.mp h4).2 14 h14
  rw [free_14_4_false] at hfree
  exact Bool.false_ne_true hfree

include hR0 hR1 hMarks in
theorem H_card_le_9 (hUnforced : ∃ t : Fin 14, 8 ≤ t.val ∧ (12 : Fin 25) ∉ R t) :
    (H R).card ≤ 9 := by
  rcases hUnforced with ⟨t, ht8, htnot⟩
  have h0 : (0 : Fin 14) ∉ H R := slot0_not_mem_H R hR0
  have h1 : (1 : Fin 14) ∉ H R := slot1_not_mem_H R hR1
  have h5 : (5 : Fin 14) ∉ H R := slot5_not_mem_H R hMarks
  have h6 : (6 : Fin 14) ∉ H R := slot6_not_mem_H R hMarks
  have ht : t ∉ H R := by simp [H, htnot]
  let miss : Finset (Fin 14) := {0, 1, 5, 6, t}
  have hmiss_card : miss.card = 5 := by
    have ht0 : t ≠ 0 := by intro heq; subst heq; omega
    have ht1 : t ≠ 1 := by intro heq; subst heq; omega
    have ht5 : t ≠ 5 := by intro heq; subst heq; omega
    have ht6 : t ≠ 6 := by intro heq; subst heq; omega
    have h01 : (0 : Fin 14) ≠ 1 := by decide
    have h05 : (0 : Fin 14) ≠ 5 := by decide
    have h06 : (0 : Fin 14) ≠ 6 := by decide
    have h15 : (1 : Fin 14) ≠ 5 := by decide
    have h16 : (1 : Fin 14) ≠ 6 := by decide
    have h56 : (5 : Fin 14) ≠ 6 := by decide
    simp [miss, ht0.symm, ht1.symm, ht5.symm, ht6.symm, h01, h05, h06, h15, h16, h56]
  have hdisj : Disjoint (H R) miss := by
    rw [Finset.disjoint_right]
    intro x hx
    simp only [miss, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl <;> assumption
  have hsum : (H R).card + miss.card ≤ Fintype.card (Fin 14) := by
    rw [← Finset.card_union_of_disjoint hdisj]
    exact Finset.card_le_univ _
  simp only [Fintype.card_fin] at hsum
  omega

include hR0 hR1 hMarks in
theorem H_lower_subset :
    (H R).filter (fun t : Fin 14 => t.val < 8) ⊆ ({2, 3, 4, 7} : Finset (Fin 14)) := by
  intro t ht
  rw [Finset.mem_filter] at ht
  rcases ht with ⟨htH, ht8⟩
  have h0 : (0 : Fin 14) ∉ H R := slot0_not_mem_H R hR0
  have h1 : (1 : Fin 14) ∉ H R := slot1_not_mem_H R hR1
  have h5 : (5 : Fin 14) ∉ H R := slot5_not_mem_H R hMarks
  have h6 : (6 : Fin 14) ∉ H R := slot6_not_mem_H R hMarks
  fin_cases t <;> simp_all

include hR0 hR1 hMarks in
theorem H_lower_card_le_4 :
    ((H R).filter (fun t : Fin 14 => t.val < 8)).card ≤ 4 := by
  have hsub := H_lower_subset R hR0 hR1 hMarks
  calc ((H R).filter (fun t : Fin 14 => t.val < 8)).card
      ≤ ({2, 3, 4, 7} : Finset (Fin 14)).card := Finset.card_le_card hsub
    _ = 4 := by decide

include hR0 hR1 hMarks in
theorem H_upper_card_ge_of_card (k : ℕ) (hk : k ≤ (H R).card) :
    k - 4 ≤ ((H R).filter (fun t : Fin 14 => 8 ≤ t.val)).card := by
  have hlow := H_lower_card_le_4 R hR0 hR1 hMarks
  have hdisj : Disjoint ((H R).filter (fun t : Fin 14 => t.val < 8))
      ((H R).filter (fun t : Fin 14 => 8 ≤ t.val)) := by
    rw [Finset.disjoint_left]
    intro t h1 h2
    simp only [Finset.mem_filter] at h1 h2
    omega
  have hunion : ((H R).filter (fun t : Fin 14 => t.val < 8)) ∪
      ((H R).filter (fun t : Fin 14 => 8 ≤ t.val)) = H R := by
    ext t
    simp only [Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro h
      by_cases hlt : t.val < 8
      · exact Or.inl ⟨h, hlt⟩
      · exact Or.inr ⟨h, by omega⟩
  have hpart : ((H R).filter (fun t : Fin 14 => t.val < 8)).card +
      ((H R).filter (fun t : Fin 14 => 8 ≤ t.val)).card = (H R).card := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  omega

end Hypotheses

end BoxCut61263Marks
