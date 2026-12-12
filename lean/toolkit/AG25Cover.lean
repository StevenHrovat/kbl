import Mathlib

/-!
# AG25Cover: three rows of the order-five affine plane's non-incidence table (KBL toolkit)

Read from the live pnp row de3a3fd2d33d (30p, L2, owner lead-not-equal, "piece 1 of 4 of a certified
cut (depth 6)" of AG25-COVER-AREA54; og show 12:47 CET, council hunt/2026-12-12-1245, run-1244).
Need: the row asks that every three rows of the 25 by 30 table share exactly 14 or 15 all-zero
columns. The row statement is proved unchanged as `row_de3a3fd2d33d`. Created with AI assistance.

* `card_union3_pairwise_one`: three finite sets of size `r` that meet pairwise in exactly one point
  have a union of size `3 r - 3 + t` with `t = |X ∩ Y ∩ Z| ≤ 1` (inclusion-exclusion, no division).
* `cols3_eq_compl`: the common zero columns of rows `a, b, c` are the complement of the union of
  their one-bit sets (any row encoding `N : ι → ℕ`). `cols3_fin` is the same fact on `Fin 25`,
  `Fin 30` with `univ \ _`; the row proof uses `cols3_fin`, because unifying the general form
  against the row's `let`-bound table timed out at `whnf` (hunt/2026-12-12-1245 compile log).
* `ag25_row_card`, `ag25_pair_card`: on the table, each row has six one-bits and two distinct rows
  share exactly one (`decide +kernel`, standard axioms): a point lies on six lines, and two points
  lie on one common line.

DMP reading [I]: none needed; plainly this is the point-line count of AG(2,5) plus
inclusion-exclusion (collinear triple: 14 zero columns, otherwise 15).
-/

namespace KBL.AG25

/-- Three sets of size `r`, pairwise meeting in one point: `|X ∪ Y ∪ Z| + 3 = 3 r + |X ∩ Y ∩ Z|`,
and the triple meet has at most one point. -/
theorem card_union3_pairwise_one {α : Type*} [DecidableEq α] (X Y Z : Finset α) (r : ℕ)
    (hX : X.card = r) (hY : Y.card = r) (hZ : Z.card = r)
    (hXY : (X ∩ Y).card = 1) (hXZ : (X ∩ Z).card = 1) (hYZ : (Y ∩ Z).card = 1) :
    (X ∪ Y ∪ Z).card + 3 = 3 * r + (X ∩ Y ∩ Z).card ∧ (X ∩ Y ∩ Z).card ≤ 1 := by
  have u1 := Finset.card_union_add_card_inter X Y
  have u2 := Finset.card_union_add_card_inter (X ∪ Y) Z
  rw [Finset.union_inter_distrib_right] at u2
  have u3 := Finset.card_union_add_card_inter (X ∩ Z) (Y ∩ Z)
  have e : (X ∩ Z) ∩ (Y ∩ Z) = X ∩ Y ∩ Z := by
    ext j; simp only [Finset.mem_inter]; tauto
  rw [e] at u3
  have ht : (X ∩ Y ∩ Z).card ≤ (X ∩ Y).card := Finset.card_le_card Finset.inter_subset_left
  omega

/-- Common zero columns of three rows = complement of the union of their one-bit sets. -/
theorem cols3_eq_compl {ι : Type*} [DecidableEq ι] (m : ℕ) (N : ι → ℕ) (a b c : ι) :
    Finset.univ.filter (fun j : Fin m => ∀ i ∈ ({a, b, c} : Finset ι), (N i).testBit j.val = false)
      = (Finset.univ.filter (fun j : Fin m => (N a).testBit j.val = true) ∪
          Finset.univ.filter (fun j : Fin m => (N b).testBit j.val = true) ∪
          Finset.univ.filter (fun j : Fin m => (N c).testBit j.val = true))ᶜ := by
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl, Finset.mem_union,
    Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
  cases (N a).testBit j.val <;> cases (N b).testBit j.val <;> cases (N c).testBit j.val <;> simp

/-- Zero columns of three rows are the complement of the union of their one-bit sets.
Created with AI assistance. -/
theorem cols3_fin (N : Fin 25 → ℕ) (a b c : Fin 25) :
    Finset.univ.filter (fun j : Fin 30 => ∀ i ∈ ({a, b, c} : Finset (Fin 25)), (N i).testBit j.val = false)
      = Finset.univ \ (Finset.univ.filter (fun j : Fin 30 => (N a).testBit j.val = true) ∪
          Finset.univ.filter (fun j : Fin 30 => (N b).testBit j.val = true) ∪
          Finset.univ.filter (fun j : Fin 30 => (N c).testBit j.val = true)) := by
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff, Finset.mem_union,
    Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
  cases (N a).testBit j.val <;> cases (N b).testBit j.val <;> cases (N c).testBit j.val <;> simp

/-- The table's rows, as in the row statement. -/
def table : List ℕ := [34636833, 35719234, 37884036, 42213640, 50872848, 69345793, 71581730, 76022852, 83921032, 68227344, 138938625, 142643714, 151068708, 135413832, 136578192, 276906113, 285345026, 269748740, 271061032, 272670800, 553914433, 538452098, 539017476, 541132296, 545392688]

/-- One-bit set (incident lines) of row `i`. -/
def S (i : Fin 25) : Finset (Fin 30) :=
  Finset.univ.filter (fun j : Fin 30 => (table.getD i.val 0).testBit j.val = true)

/-- Each row has six one-bits (a point of AG(2,5) lies on six lines). -/
theorem ag25_row_card : ∀ i : Fin 25, (S i).card = 6 := by decide +kernel

/-- Two distinct rows share exactly one one-bit (two points lie on one common line). -/
theorem ag25_pair_card : ∀ i k : Fin 25, i ≠ k → (S i ∩ S k).card = 1 := by decide +kernel

/-- The row de3a3fd2d33d, statement copied unchanged. -/
theorem row_de3a3fd2d33d :
    let M : List ℕ := [34636833, 35719234, 37884036, 42213640, 50872848, 69345793, 71581730, 76022852, 83921032, 68227344, 138938625, 142643714, 151068708, 135413832, 136578192, 276906113, 285345026, 269748740, 271061032, 272670800, 553914433, 538452098, 539017476, 541132296, 545392688]
    let z : Fin 25 → Fin 30 → Prop := fun i j => (M.getD i.val 0).testBit j.val = false
    let cols := fun B : Finset (Fin 25) => Finset.univ.filter (fun j : Fin 30 => ∀ i ∈ B, z i j)
    ∀ (B : Finset (Fin 25)) (D : Finset (Fin 30)), B.card = 3 →
      (∀ i ∈ B, ∀ j ∈ D, z i j) → (∀ j, (∀ i ∈ B, z i j) → j ∈ D) →
      D = cols B ∧ (D.card = 14 ∨ D.card = 15) := by
  intro M' z cols B D hB h1 h2
  have hD : D = cols B := by
    ext j
    simp only [cols, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun hj i hi => h1 i hi j hj, h2 j⟩
  refine ⟨hD, ?_⟩
  subst hD
  let S' : Fin 25 → Finset (Fin 30) := fun i =>
    Finset.univ.filter (fun j : Fin 30 => (M'.getD i.val 0).testBit j.val = true)
  have f1 : ∀ i : Fin 25, (S' i).card = 6 := by decide +kernel
  have f2 : ∀ i k : Fin 25, i ≠ k → (S' i ∩ S' k).card = 1 := by decide +kernel
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hB
  have hcols : cols {a, b, c} = Finset.univ \ (S' a ∪ S' b ∪ S' c) :=
    cols3_fin (fun i => M'.getD i.val 0) a b c
  rw [hcols, ← Finset.compl_eq_univ_sdiff, Finset.card_compl, Fintype.card_fin]
  have h := card_union3_pairwise_one (S' a) (S' b) (S' c) 6 (f1 a) (f1 b) (f1 c)
    (f2 a b hab) (f2 a c hac) (f2 b c hbc)
  omega

end KBL.AG25

#print axioms KBL.AG25.row_de3a3fd2d33d
