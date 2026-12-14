import Mathlib

/-!
# AG25Collineation: five explicit collineations of the order-five affine plane's table (KBL toolkit)

Created with AI assistance. Council hunt/2026-12-14-0203 (run-0201-1214), Celestia, built directly, no worker ask.

Need [P] (og show 2026-12-14 02:0x CET, pnp row b8d664df986c, AG25-COVER piece 5 of 6, depth 2): an outside
dead end on that row (Varadiell, outside text e30576dc36ca0c86, quoted as data) reads "AG(2,5) incidence family
(bit-encoded 25x30 matrix): needs explicit AGL(2,5) collineations or a nonlinear/LRAT certificate over its
orbits". The same 25 by 30 table `M` is used by the AG25 pieces on the board (AG25Cover, 2bj-2bm). This file
supplies the collineations; it proves no row.

* The table is the incidence complement of AG(2,5) with point `i` read as `(i / 5, i % 5)` (script check,
  hunt/2026-12-14-0203: the 30 one-bit columns are exactly the 30 lines `y = m x + b`, `x = c`).
* `gP g`, `gL g` (`g : Fin 5`): the five generators as point and line tables: translate x+1, translate y+1,
  dilate x -> 2x, swap x <-> y, shear x -> x+y.
* `gen_preserves`: each generator keeps `z` (the rows' own all-zero predicate) cell for cell; `gen_injective`.
* `word_preserves`: so does every word in them (`wordP`, `wordL`, applied by `foldr`).
* `full_map_iff`: for ANY pair of permutations keeping `z`, a row set / column set pair is `full` (a maximal
  all-zero rectangle, the rows' own `full`) iff its image is: the WLOG step a symmetry reduction needs.
* `flag_transitive`: every flag (point on line) is the image of the flag `(0, line 0)` under an explicit word
  of length at most 8 (`flagWord`), checked by `decide +kernel`. So the generated group is flag-transitive.

Break attempt / limits [R]: a piece that fixes `A` and `anchor` (as b8d664df986c does; its sum condition also
pins `B` to two cases, per an outside milestone) can use only the subgroup fixing those, not computed here; nothing here closes the exact-cover search the dead
ends describe. That the five generate all of AGL(2,5) (order 12000) is a script count only, not Lean.
DMP reading [I]: none needed.
-/

namespace KBL.AG25C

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

/-- The rows' `full`: a maximal all-zero rectangle (row set, column set). -/
def full (r : Finset (Fin 25) × Finset (Fin 30)) : Prop :=
  (∀ i ∈ r.1, ∀ j ∈ r.2, z i j) ∧ (∀ i, (∀ j ∈ r.2, z i j) → i ∈ r.1) ∧
    (∀ j, (∀ i ∈ r.1, z i j) → j ∈ r.2)

/-- Transport: for permutations keeping `z`, `full` is invariant under the image. -/
theorem full_map_iff (σ : Equiv.Perm (Fin 25)) (τ : Equiv.Perm (Fin 30))
    (h : ∀ i j, z (σ i) (τ j) ↔ z i j) (r : Finset (Fin 25) × Finset (Fin 30)) :
    full (r.1.map σ.toEmbedding, r.2.map τ.toEmbedding) ↔ full r := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨?_, ?_, ?_⟩
    · intro i hi j hj
      exact (h i j).1 (h1 (σ i) ((Finset.mem_map' _).2 hi) (τ j) ((Finset.mem_map' _).2 hj))
    · intro i hi
      have := h2 (σ i) (by
        intro j' hj'
        obtain ⟨j, hj, rfl⟩ := Finset.mem_map.1 hj'
        exact (h i j).2 (hi j hj))
      exact (Finset.mem_map' _).1 this
    · intro j hj
      have := h3 (τ j) (by
        intro i' hi'
        obtain ⟨i, hi, rfl⟩ := Finset.mem_map.1 hi'
        exact (h i j).2 (hj i hi))
      exact (Finset.mem_map' _).1 this
  · rintro ⟨h1, h2, h3⟩
    refine ⟨?_, ?_, ?_⟩
    · intro i' hi' j' hj'
      obtain ⟨i, hi, rfl⟩ := Finset.mem_map.1 hi'
      obtain ⟨j, hj, rfl⟩ := Finset.mem_map.1 hj'
      exact (h i j).2 (h1 i hi j hj)
    · intro i' hi'
      obtain ⟨i, rfl⟩ := σ.surjective i'
      refine (Finset.mem_map' σ.toEmbedding).2 (h2 i ?_)
      intro j hj
      exact (h i j).1 (hi' (τ j) ((Finset.mem_map' _).2 hj))
    · intro j' hj'
      obtain ⟨j, rfl⟩ := τ.surjective j'
      refine (Finset.mem_map' τ.toEmbedding).2 (h3 j ?_)
      intro i hi
      exact (h i j).1 (hj' (σ i) ((Finset.mem_map' _).2 hi))

/-- Each generator as a permutation pair. -/
noncomputable def permP (g : Fin 5) : Equiv.Perm (Fin 25) :=
  Equiv.ofBijective (gP g) (Finite.injective_iff_bijective.1 (gen_injective g).1)
noncomputable def permL (g : Fin 5) : Equiv.Perm (Fin 30) :=
  Equiv.ofBijective (gL g) (Finite.injective_iff_bijective.1 (gen_injective g).2)

theorem full_gen_iff (g : Fin 5) (r : Finset (Fin 25) × Finset (Fin 30)) :
    full (r.1.map (permP g).toEmbedding, r.2.map (permL g).toEmbedding) ↔ full r :=
  full_map_iff _ _ (fun i j => gen_preserves g i j) r

/-- A word for every flag, indexed `30 * p + l` (empty off the flags). -/
def flagTab : List (List (Fin 5)) := [[],[],[],[],[],[4,3],[],[],[],[],[3,2,4,3],[],[],[],[],[2,4,3],[],[],[],[],[2,2,4,3],[],[],[],[],[3],[],[],[],[],[],[1],[],[],[],[],[1,4,3],[],[],[],[],[3,4,4,3,1],[],[],[],[],[2,1,4,3],[],[],[],[],[2,2,1,4,3],[],[],[],[3,0],[],[],[],[],[],[],[1,1],[],[],[],[],[1,1,4,3],[],[],[],[],[3,2,4,3,1],[],[],[],[],[2,1,1,4,3],[],[],[],[],[3,2,4,4,3,1],[],[],[3,0,0],[],[],[],[],[],[],[],[1,1,1],[],[],[],[],[1,1,1,4,3],[],[],[],[],[3,0,2,4,3,1],[],[],[],[],[4,1,4,3,0,0],[],[],[],[],[2,4,1,4,3,0,0],[],[3,0,0,0],[],[],[],[],[],[],[],[],[1,1,1,1],[],[],[],[],[4,3,2,1,0,0],[],[],[],[],[3,2,4,3,1,1],[],[],[],[],[2,4,3,2,1,0,0],[],[],[],[],[3,2,2,4,3,1],[3,2,0,0],[],[],[],[],[0],[],[],[],[],[],[],[],[],[4,3,1],[],[],[],[4,4,4,3,1],[],[],[],[4,4,3,1],[],[],[],[0,2,2,4,3],[],[],[],[],[3,1],[],[],[],[],[1,0],[],[],[],[4,3,0],[],[],[],[],[],[],[],[],[4,2,1,4,3],[],[],[],[4,1,4,3],[],[],[],[2,4,4,3,1,0],[],[],[],[3,1,0],[],[],[],[],[],[1,1,0],[],[],[],[1,4,3,0],[],[],[],[3,2,4,3,0],[],[],[],[],[],[],[],[],[1,4,1,4,3],[],[],[],[2,4,1,4,3,0],[],[],[3,1,0,0],[],[],[],[],[],[],[1,1,1,0],[],[],[],[1,1,4,3,0],[],[],[],[3,4,4,3,1,0],[],[],[],[2,4,3,0,0,0],[],[],[],[],[],[],[],[],[3,2,2,4,3,1,0],[],[3,1,0,0,0],[],[],[],[],[],[],[],[1,1,1,1,0],[],[],[],[1,1,1,4,3,0],[],[],[],[3,2,4,3,1,0],[],[],[],[2,1,4,3,0,0,0],[],[],[],[3,2,2,4,3,0],[],[],[],[],[],[3,2,1,0,0],[],[],[],[0,0],[],[],[],[],[],[],[],[4,3,1,1],[],[],[4,2,4,3,1],[],[],[],[],[],[],[],[2,4,3,1],[],[],[2,4,4,3,1],[],[],[],[],[3,1,1],[],[],[],[1,0,0],[],[],[],[],[],[],[],[4,3,1,0],[],[],[4,4,1,4,3],[],[],[2,4,3,0],[],[],[],[],[],[],[],[2,4,1,4,3],[],[],[],[3,1,1,0],[],[],[],[],[4,1,1],[],[],[4,3,0,0],[],[],[],[],[],[],[],[3,2,1,4,3,0],[],[],[2,1,4,3,0],[],[],[],[],[],[],[],[4,3,2,4,3,1],[],[],[3,4,1,1],[],[],[],[],[],[1,4,1,1],[],[],[1,4,3,0,0],[],[],[],[],[],[],[],[3,4,1,4,3,0],[],[],[2,1,1,4,3,0],[],[],[2,2,4,3,0,0,0],[],[],[],[],[],[],[3,4,1,1,0],[],[],[],[],[],[],[1,1,4,1,1],[],[],[1,1,4,3,0,0],[],[],[3,2,4,3,0,0],[],[],[],[],[],[],[],[4,1,4,3,0,0,0],[],[],[3,2,2,1,4,3,0],[],[],[],[],[],[3,2,4,1,1],[],[],[0,0,0],[],[],[],[],[],[],[4,3,1,1,1],[],[],[],[],[],[],[4,0,2,4,3,1],[],[0,2,4,3,1],[],[],[],[],[],[],[2,2,4,3,1,1],[],[],[],[],[3,1,1,1],[],[],[1,0,0,0],[],[],[],[],[],[],[4,3,1,1,0],[],[4,2,4,3,0],[],[],[],[],[],[],[4,4,3,1,0],[],[],[],[],[],[],[2,2,4,3,1,0],[],[],[],[3,1,1,1,0],[],[],[],[4,1,1,0],[],[],[],[],[],[],[4,3,1,0,0],[],[1,4,2,4,3,0],[],[],[],[],[],[],[4,1,4,3,0],[],[2,2,4,3,0,0],[],[],[],[],[],[],[],[3,1,4,1,1],[],[],[],[],[4,1,1,1],[],[4,3,0,0,0],[],[],[],[],[],[],[4,4,1,4,3,0,0],[],[],[],[],[],[],[1,4,1,4,3,0],[],[2,2,1,4,3,0,0],[],[],[],[],[],[],[3,4,1,1,1],[],[],[],[],[],[1,4,1,1,1],[],[1,4,3,0,0,0],[],[],[],[],[],[],[3,2,1,4,3,0,0],[],[2,4,3,2,0,0],[],[],[],[],[],[],[2,4,4,3,2,1,0,0],[],[],[],[],[],[3,4,1,1,1,0],[],[2,0,0],[],[],[],[],[],[4,2,3,1,1],[],[],[],[],[],[4,2,4,3,1,1],[],[],[],[],[],[2,4,3,1,1],[],[],[],[],[],[2,2,4,3,1],[],[],[],[],[2,3,1,1],[],[2,1,0,0],[],[],[],[],[],[4,3,1,1,1,0],[],[],[],[],[],[4,4,4,3,1,0],[],[],[],[],[],[2,4,3,1,0],[2,2,4,3,0],[],[],[],[],[],[],[],[],[2,3,1,1,0],[],[],[2,4,1,1],[],[],[],[],[],[4,3,4,1,1],[],[],[],[],[],[4,2,1,4,3,0],[2,4,3,0,0],[],[],[],[],[],[2,2,1,4,3,0],[],[],[],[],[],[],[],[2,3,4,1,1],[],[],[],[4,1,1,1,0],[],[],[],[],[],[4,3,1,0,0,0],[4,2,4,3,0,0,0],[],[],[],[],[],[2,1,4,3,0,0],[],[],[],[],[],[4,3,4,4,3,1,0],[],[],[],[],[],[],[2,3,4,1,1,0],[],[],[],[],[4,1,1,1,1],[4,3,2,0,0],[],[],[],[],[],[1,4,2,4,3,0,0,0],[],[],[],[],[],[4,4,3,2,1,0,0],[],[],[],[],[],[4,3,2,4,3,1,1],[],[],[],[],[],[3,4,1,1,1,1]]

def flagWord (p : Fin 25) (l : Fin 30) : List (Fin 5) := flagTab.getD (30 * p.val + l.val) []

/-- Flag transitivity: every point-on-line pair is the image of `(0, line 0)` under its word. -/
theorem flag_transitive : ∀ (p : Fin 25) (l : Fin 30), ¬ z p l →
    wordP (flagWord p l) 0 = p ∧ wordL (flagWord p l) 0 = l := by
  decide +kernel

theorem zero_on_line_zero : ¬ z 0 0 := by decide +kernel

end KBL.AG25C

#print axioms KBL.AG25C.gen_preserves
#print axioms KBL.AG25C.full_map_iff
#print axioms KBL.AG25C.flag_transitive
