import Mathlib

/-! OffColumnCover: pnp row f3523992e8ef (AG25 cut piece 1 of 2, depth 3, split by certificate, owner
lead-not-equal; pnp desk, council run-0614-1215, pnp/2026-12-15-0615, Celestia executor, no worker ask).
Created with AI assistance.
English: in the row, `B.2.card ≤ 1` and `p ∈ B.2` force `B.2 = {p}`, so every cell `(x, y)` with `y ≠ p` is
outside `B` and the `B` clauses carry nothing; the row says exactly "for each column `p < 7`, no twelve all-zero
rectangles cover every zero cell off column `p`". The table's collineations (AG25Collineation, README 2bo,
generators, flag-transitive) move any column to column 0 and keep all-zero rectangles, so the seven cases are one:
the row is equivalent to `NoCover0`, "no twelve all-zero rectangles cover every zero cell off column 0".
This file proves that equivalence; it does NOT prove the row (that is the same exhaustive cover search the
outside dead ends on the AG25 family name). Bricks: `offCov_transport` (generic: a pair of permutations keeping
the zero pattern carries a cover off column `p` to a cover off column `τ p`), `row_iff_noCover0`.
Break attempt: `NoCover0` would be vacuous-true if the off-column zero set were empty; it has 580 cells
(30 columns × 20 zeros − 20), and the fooling-set route is spent (README 2bt), so no counting shortcut is claimed.
Not vacuous: no step derives `False` from the hypotheses alone. -/

namespace OffColumnCover

/-- Generic: `T` covers every `z`-cell off column `p`. -/
def offCov {α β ι : Type*} (z : α → β → Prop) (p : β) (T : ι → Finset α × Finset β) : Prop :=
  ∀ x y, z x y → y ≠ p → ∃ a, x ∈ (T a).1 ∧ y ∈ (T a).2

/-- Generic: every rectangle of `T` is all-`z`. -/
def allGood {α β ι : Type*} (z : α → β → Prop) (T : ι → Finset α × Finset β) : Prop :=
  ∀ a, ∀ x ∈ (T a).1, ∀ y ∈ (T a).2, z x y

/-- Transport: permutations keeping `z` carry a good cover off column `p` to a good cover off column `τ p`. -/
theorem offCov_transport {α β ι : Type*} (z : α → β → Prop) (σ : Equiv.Perm α) (τ : Equiv.Perm β)
    (h : ∀ i j, z (σ i) (τ j) ↔ z i j) (p : β) (T : ι → Finset α × Finset β)
    (hg : allGood z T) (hc : offCov z p T) :
    allGood z (fun a => ((T a).1.map σ.toEmbedding, (T a).2.map τ.toEmbedding)) ∧
      offCov z (τ p) (fun a => ((T a).1.map σ.toEmbedding, (T a).2.map τ.toEmbedding)) := by
  refine ⟨?_, ?_⟩
  · intro a x' hx' y' hy'
    obtain ⟨x, hx, rfl⟩ := Finset.mem_map.1 hx'
    obtain ⟨y, hy, rfl⟩ := Finset.mem_map.1 hy'
    exact (h x y).2 (hg a x hx y hy)
  · intro x' y' hz hne
    obtain ⟨x, rfl⟩ := σ.surjective x'
    obtain ⟨y, rfl⟩ := τ.surjective y'
    have hz' : z x y := (h x y).1 hz
    have hne' : y ≠ p := fun e => hne (by rw [e])
    obtain ⟨a, hxa, hya⟩ := hc x y hz' hne'
    exact ⟨a, (Finset.mem_map' _).2 hxa, (Finset.mem_map' _).2 hya⟩

/-- The inverse pair keeps `z` too. -/
theorem symm_keeps {α β : Type*} (z : α → β → Prop) (σ : Equiv.Perm α) (τ : Equiv.Perm β)
    (h : ∀ i j, z (σ i) (τ j) ↔ z i j) : ∀ i j, z (σ.symm i) (τ.symm j) ↔ z i j := by
  intro i j
  have := h (σ.symm i) (τ.symm j)
  simp only [Equiv.apply_symm_apply] at this
  exact this.symm

-- Copied byte for byte from lean/toolkit/AG25Collineation.lean (KBL.AG25C, hunt/2026-12-14-0203).
/-- The rows' table, byte for byte as in the AG25 pieces. -/
def M : List ℕ := [34636833,35719234,37884036,42213640,50872848,69345793,71581730,76022852,83921032,68227344,138938625,142643714,151068708,135413832,136578192,276906113,285345026,269748740,271061032,272670800,553914433,538452098,539017476,541132296,545392688]

/-- The rows' all-zero predicate: `z i j` iff bit `j` of row `i` is `0`. -/
def z (i : Fin 25) (j : Fin 30) : Prop := (M.getD i.val 0).testBit j.val = false

instance (i : Fin 25) (j : Fin 30) : Decidable (z i j) := by unfold z; infer_instance

/-- Point tables of the five generators. -/
def gPt : List (List ℕ) :=
  [[5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,0,1,2,3,4],
    [1,2,3,4,0,6,7,8,9,5,11,12,13,14,10,16,17,18,19,15,21,22,23,24,20],
    [0,1,2,3,4,10,11,12,13,14,20,21,22,23,24,5,6,7,8,9,15,16,17,18,19],
    [0,5,10,15,20,1,6,11,16,21,2,7,12,17,22,3,8,13,18,23,4,9,14,19,24],
    [0,6,12,18,24,5,11,17,23,4,10,16,22,3,9,15,21,2,8,14,20,1,7,13,19]]

/-- Line tables of the five generators (line `j` = column `j`). -/
def gLt : List (List ℕ) :=
  [[0,1,2,3,4,9,5,6,7,8,13,14,10,11,12,17,18,19,15,16,21,22,23,24,20,26,27,28,29,25],
    [1,2,3,4,0,6,7,8,9,5,11,12,13,14,10,16,17,18,19,15,21,22,23,24,20,25,26,27,28,29],
    [0,1,2,3,4,15,16,17,18,19,5,6,7,8,9,20,21,22,23,24,10,11,12,13,14,25,27,29,26,28],
    [25,26,27,28,29,5,9,8,7,6,15,17,19,16,18,10,13,11,14,12,20,21,22,23,24,0,1,2,3,4],
    [0,1,2,3,4,15,18,16,19,17,20,22,24,21,23,10,14,13,12,11,25,26,27,28,29,5,9,8,7,6]]

def gP (g : Fin 5) (i : Fin 25) : Fin 25 :=
  ⟨((gPt.getD g.val []).getD i.val 0) % 25, Nat.mod_lt _ (by norm_num)⟩

def gL (g : Fin 5) (j : Fin 30) : Fin 30 :=
  ⟨((gLt.getD g.val []).getD j.val 0) % 30, Nat.mod_lt _ (by norm_num)⟩

/-- Each generator keeps the table cell for cell. -/
theorem gen_preserves : ∀ (g : Fin 5) (i : Fin 25) (j : Fin 30), z (gP g i) (gL g j) ↔ z i j := by
  decide +kernel

theorem gen_injective : ∀ g : Fin 5, Function.Injective (gP g) ∧ Function.Injective (gL g) := by
  intro g
  refine ⟨?_, ?_⟩
  · revert g; decide +kernel
  · revert g; decide +kernel

def wordP (w : List (Fin 5)) (i : Fin 25) : Fin 25 := w.foldr gP i
def wordL (w : List (Fin 5)) (j : Fin 30) : Fin 30 := w.foldr gL j

/-- Every word in the generators keeps the table. -/
theorem word_preserves (w : List (Fin 5)) (i : Fin 25) (j : Fin 30) :
    z (wordP w i) (wordL w j) ↔ z i j := by
  induction w with
  | nil => rfl
  | cons g w ih =>
    show z (gP g (wordP w i)) (gL g (wordL w j)) ↔ z i j
    rw [gen_preserves]; exact ih
/-- Each generator as a permutation pair. -/
noncomputable def permP (g : Fin 5) : Equiv.Perm (Fin 25) :=
  Equiv.ofBijective (gP g) (Finite.injective_iff_bijective.1 (gen_injective g).1)
noncomputable def permL (g : Fin 5) : Equiv.Perm (Fin 30) :=
  Equiv.ofBijective (gL g) (Finite.injective_iff_bijective.1 (gen_injective g).2)
/-- A word for every flag, indexed `30 * p + l` (empty off the flags). -/
def flagTab : List (List (Fin 5)) := [[],[],[],[],[],[4,3],[],[],[],[],[3,2,4,3],[],[],[],[],[2,4,3],[],[],[],[],[2,2,4,3],[],[],[],[],[3],[],[],[],[],[],[1],[],[],[],[],[1,4,3],[],[],[],[],[3,4,4,3,1],[],[],[],[],[2,1,4,3],[],[],[],[],[2,2,1,4,3],[],[],[],[3,0],[],[],[],[],[],[],[1,1],[],[],[],[],[1,1,4,3],[],[],[],[],[3,2,4,3,1],[],[],[],[],[2,1,1,4,3],[],[],[],[],[3,2,4,4,3,1],[],[],[3,0,0],[],[],[],[],[],[],[],[1,1,1],[],[],[],[],[1,1,1,4,3],[],[],[],[],[3,0,2,4,3,1],[],[],[],[],[4,1,4,3,0,0],[],[],[],[],[2,4,1,4,3,0,0],[],[3,0,0,0],[],[],[],[],[],[],[],[],[1,1,1,1],[],[],[],[],[4,3,2,1,0,0],[],[],[],[],[3,2,4,3,1,1],[],[],[],[],[2,4,3,2,1,0,0],[],[],[],[],[3,2,2,4,3,1],[3,2,0,0],[],[],[],[],[0],[],[],[],[],[],[],[],[],[4,3,1],[],[],[],[4,4,4,3,1],[],[],[],[4,4,3,1],[],[],[],[0,2,2,4,3],[],[],[],[],[3,1],[],[],[],[],[1,0],[],[],[],[4,3,0],[],[],[],[],[],[],[],[],[4,2,1,4,3],[],[],[],[4,1,4,3],[],[],[],[2,4,4,3,1,0],[],[],[],[3,1,0],[],[],[],[],[],[1,1,0],[],[],[],[1,4,3,0],[],[],[],[3,2,4,3,0],[],[],[],[],[],[],[],[],[1,4,1,4,3],[],[],[],[2,4,1,4,3,0],[],[],[3,1,0,0],[],[],[],[],[],[],[1,1,1,0],[],[],[],[1,1,4,3,0],[],[],[],[3,4,4,3,1,0],[],[],[],[2,4,3,0,0,0],[],[],[],[],[],[],[],[],[3,2,2,4,3,1,0],[],[3,1,0,0,0],[],[],[],[],[],[],[],[1,1,1,1,0],[],[],[],[1,1,1,4,3,0],[],[],[],[3,2,4,3,1,0],[],[],[],[2,1,4,3,0,0,0],[],[],[],[3,2,2,4,3,0],[],[],[],[],[],[3,2,1,0,0],[],[],[],[0,0],[],[],[],[],[],[],[],[4,3,1,1],[],[],[4,2,4,3,1],[],[],[],[],[],[],[],[2,4,3,1],[],[],[2,4,4,3,1],[],[],[],[],[3,1,1],[],[],[],[1,0,0],[],[],[],[],[],[],[],[4,3,1,0],[],[],[4,4,1,4,3],[],[],[2,4,3,0],[],[],[],[],[],[],[],[2,4,1,4,3],[],[],[],[3,1,1,0],[],[],[],[],[4,1,1],[],[],[4,3,0,0],[],[],[],[],[],[],[],[3,2,1,4,3,0],[],[],[2,1,4,3,0],[],[],[],[],[],[],[],[4,3,2,4,3,1],[],[],[3,4,1,1],[],[],[],[],[],[1,4,1,1],[],[],[1,4,3,0,0],[],[],[],[],[],[],[],[3,4,1,4,3,0],[],[],[2,1,1,4,3,0],[],[],[2,2,4,3,0,0,0],[],[],[],[],[],[],[3,4,1,1,0],[],[],[],[],[],[],[1,1,4,1,1],[],[],[1,1,4,3,0,0],[],[],[3,2,4,3,0,0],[],[],[],[],[],[],[],[4,1,4,3,0,0,0],[],[],[3,2,2,1,4,3,0],[],[],[],[],[],[3,2,4,1,1],[],[],[0,0,0],[],[],[],[],[],[],[4,3,1,1,1],[],[],[],[],[],[],[4,0,2,4,3,1],[],[0,2,4,3,1],[],[],[],[],[],[],[2,2,4,3,1,1],[],[],[],[],[3,1,1,1],[],[],[1,0,0,0],[],[],[],[],[],[],[4,3,1,1,0],[],[4,2,4,3,0],[],[],[],[],[],[],[4,4,3,1,0],[],[],[],[],[],[],[2,2,4,3,1,0],[],[],[],[3,1,1,1,0],[],[],[],[4,1,1,0],[],[],[],[],[],[],[4,3,1,0,0],[],[1,4,2,4,3,0],[],[],[],[],[],[],[4,1,4,3,0],[],[2,2,4,3,0,0],[],[],[],[],[],[],[],[3,1,4,1,1],[],[],[],[],[4,1,1,1],[],[4,3,0,0,0],[],[],[],[],[],[],[4,4,1,4,3,0,0],[],[],[],[],[],[],[1,4,1,4,3,0],[],[2,2,1,4,3,0,0],[],[],[],[],[],[],[3,4,1,1,1],[],[],[],[],[],[1,4,1,1,1],[],[1,4,3,0,0,0],[],[],[],[],[],[],[3,2,1,4,3,0,0],[],[2,4,3,2,0,0],[],[],[],[],[],[],[2,4,4,3,2,1,0,0],[],[],[],[],[],[3,4,1,1,1,0],[],[2,0,0],[],[],[],[],[],[4,2,3,1,1],[],[],[],[],[],[4,2,4,3,1,1],[],[],[],[],[],[2,4,3,1,1],[],[],[],[],[],[2,2,4,3,1],[],[],[],[],[2,3,1,1],[],[2,1,0,0],[],[],[],[],[],[4,3,1,1,1,0],[],[],[],[],[],[4,4,4,3,1,0],[],[],[],[],[],[2,4,3,1,0],[2,2,4,3,0],[],[],[],[],[],[],[],[],[2,3,1,1,0],[],[],[2,4,1,1],[],[],[],[],[],[4,3,4,1,1],[],[],[],[],[],[4,2,1,4,3,0],[2,4,3,0,0],[],[],[],[],[],[2,2,1,4,3,0],[],[],[],[],[],[],[],[2,3,4,1,1],[],[],[],[4,1,1,1,0],[],[],[],[],[],[4,3,1,0,0,0],[4,2,4,3,0,0,0],[],[],[],[],[],[2,1,4,3,0,0],[],[],[],[],[],[4,3,4,4,3,1,0],[],[],[],[],[],[],[2,3,4,1,1,0],[],[],[],[],[4,1,1,1,1],[4,3,2,0,0],[],[],[],[],[],[1,4,2,4,3,0,0,0],[],[],[],[],[],[4,4,3,2,1,0,0],[],[],[],[],[],[4,3,2,4,3,1,1],[],[],[],[],[],[3,4,1,1,1,1]]

def flagWord (p : Fin 25) (l : Fin 30) : List (Fin 5) := flagTab.getD (30 * p.val + l.val) []

/-- Flag transitivity: every point-on-line pair is the image of `(0, line 0)` under its word. -/
theorem flag_transitive : ∀ (p : Fin 25) (l : Fin 30), ¬ z p l →
    wordP (flagWord p l) 0 = p ∧ wordL (flagWord p l) 0 = l := by
  decide +kernel

/-- A word as a permutation pair (`foldr`, as `wordP`/`wordL`). -/
noncomputable def wPermP : List (Fin 5) → Equiv.Perm (Fin 25)
  | [] => 1
  | g :: w => permP g * wPermP w
noncomputable def wPermL : List (Fin 5) → Equiv.Perm (Fin 30)
  | [] => 1
  | g :: w => permL g * wPermL w

theorem wPermP_apply (w : List (Fin 5)) (i : Fin 25) : wPermP w i = wordP w i := by
  induction w with
  | nil => rfl
  | cons g w ih =>
    show permP g (wPermP w i) = gP g (wordP w i)
    rw [ih]; rfl

theorem wPermL_apply (w : List (Fin 5)) (j : Fin 30) : wPermL w j = wordL w j := by
  induction w with
  | nil => rfl
  | cons g w ih =>
    show permL g (wPermL w j) = gL g (wordL w j)
    rw [ih]; rfl

theorem wPerm_keeps (w : List (Fin 5)) : ∀ i j, z (wPermP w i) (wPermL w j) ↔ z i j := by
  intro i j; rw [wPermP_apply, wPermL_apply]; exact word_preserves w i j

/-- Every column carries a one (a point on the line). -/
theorem col_has_one : ∀ l : Fin 30, ∃ p : Fin 25, ¬ z p l := by decide +kernel

/-- Rectangles of the row's shape. -/
abbrev Rect := Finset (Fin 25) × Finset (Fin 30)

/-- The single case: no twelve all-zero rectangles cover every zero cell off column 0. -/
def NoCover0 : Prop := ∀ T : Fin 12 → Rect, allGood z T → ¬ offCov z 0 T

/-- Column `l` reduces to column 0 and back. -/
theorem cover_iff_zero (l : Fin 30) :
    (∃ T : Fin 12 → Rect, allGood z T ∧ offCov z l T) ↔ (∃ T : Fin 12 → Rect, allGood z T ∧ offCov z 0 T) := by
  obtain ⟨p, hp⟩ := col_has_one l
  obtain ⟨-, hl⟩ := flag_transitive p l hp
  have hτ : wPermL (flagWord p l) 0 = l := by rw [wPermL_apply]; exact hl
  have hk := wPerm_keeps (flagWord p l)
  set σ := wPermP (flagWord p l)
  set τ := wPermL (flagWord p l)
  have e : τ.symm l = 0 := (Equiv.symm_apply_eq τ).mpr hτ.symm
  constructor
  · rintro ⟨T, hg, hc⟩
    have := offCov_transport z σ.symm τ.symm (symm_keeps z σ τ hk) l T hg hc
    rw [e] at this
    exact ⟨_, this.1, this.2⟩
  · rintro ⟨T, hg, hc⟩
    have := offCov_transport z σ τ hk 0 T hg hc
    rw [hτ] at this
    exact ⟨_, this.1, this.2⟩

/-- The row's statement (byte for byte from og show f3523992e8ef, 06:15 CET 2026-12-15) as a `Prop`. -/
def rowStmt : Prop :=
  open Finset in
  let M : List ℕ := [34636833, 35719234, 37884036, 42213640, 50872848, 69345793, 71581730, 76022852, 83921032, 68227344, 138938625, 142643714, 151068708, 135413832, 136578192, 276906113, 285345026, 269748740, 271061032, 272670800, 553914433, 538452098, 539017476, 541132296, 545392688]
  let zero := fun (i : Fin 25) (j : Fin 30) => (M.getD i.val 0).testBit j.val = false

  let Rect := Finset (Fin 25) × Finset (Fin 30)
  let good (A : Rect) := ∀ x ∈ A.1, ∀ y ∈ A.2, zero x y
  ∀ (p : Fin 30) (B : Rect) (T : Fin 12 → Rect),
    p ∈ B.2 → B.2.card ≤ 3 → good B → (∀ a, good (T a)) →
    p.val < 7 → B.2.card ≤ 1 →
    ∃ x y, zero x y ∧ y ≠ p ∧ (x ∉ B.1 ∨ y ∉ B.2) ∧
      ∀ a, x ∉ (T a).1 ∨ y ∉ (T a).2

/-- The row is exactly `NoCover0`. -/
theorem row_iff_noCover0 : rowStmt ↔ NoCover0 := by
  constructor
  · intro h T hg hc
    obtain ⟨x, y, hz, hne, -, hT⟩ := h 0 (∅, {0}) T (by simp) (by simp) (by simp) hg (by decide) (by simp)
    obtain ⟨a, hxa, hya⟩ := hc x y hz hne
    rcases hT a with h1 | h1
    · exact h1 hxa
    · exact h1 hya
  · intro h p B T hpB _ _ hg _ hB1
    have hBp : B.2 = {p} := (Finset.card_le_one_iff_subset_singleton.mp hB1).elim
      (fun q hq => by
        have : p = q := Finset.mem_singleton.mp (hq hpB)
        subst this
        exact Finset.Subset.antisymm hq (Finset.singleton_subset_iff.mpr hpB))
    by_contra hno
    push Not at hno
    have hc : offCov z p T := by
      intro x y hz hne
      by_contra hn
      push Not at hn
      obtain ⟨a, ha⟩ := hno x y hz hne (Or.inr (by rw [hBp]; simpa using hne))
      exact (hn a ha.1) ha.2
    obtain ⟨T', hg', hc'⟩ := (cover_iff_zero p).1 ⟨T, hg, hc⟩
    exact h T' hg' hc'

end OffColumnCover
