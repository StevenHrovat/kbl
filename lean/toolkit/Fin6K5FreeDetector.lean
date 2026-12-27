import Mathlib

/-!
# KBL Toolkit Brick 2nj: 4COL_6 / K5-Free Equivalence & Affine Detector Obstructions over ZMod 3

**DMP / PDL IM Frame**
- **COUNT:** 15 unordered edges `Edge6 := {p : Fin 6 × Fin 6 // p.1 < p.2}`, 6 vertices `Fin 6`,
  4 colours `Fin 4`, 6 five-clique subgraphs `K5(v)`, 1 complete graph `K6`,
  general matrix size `d : ℕ` over any `CommRing R` / `Field F`, and specifically
  `d = 8, 9` over `ZMod 3`.
- **WHY-LINKS:**
  - Directly targets pnp certified-cut rows `56c2b3b36d2f` (63p L2 t0, depth 1, piece 2 of 2,
    open: 9×9 diagonal-baseline affine non-edge-linear `ZMod 3` detector of `4COL_6` with at
    least one edge matrix of rank ≥ 2) and `d7946dffcb3d` (63p L2 t0, depth 1, piece 2 of 2,
    open: 8×8 affine edge-linear `ZMod 3` detector of `4COL_6` meeting the GF(3) Fermat floor).
  - Provides:
    1. Exact combinatorial equivalence on `Edge6`:
       `FourColorable6 x ↔ ¬ HasK5 x ↔ NonEdgeCoversK5 (missingEdges x)`,
       together with monotonicity of `NonEdgeCoversK5`, necessity of `|S| ≥ 2`, and exact
       characterization of minimal true sets (a pair `{e₁, e₂}` covers all `K5`s iff `e₁, e₂`
       are vertex-disjoint).
    2. Exact hub formal statements `Hub_56c2b3b36d2f` and `Hub_d7946dffcb3d`, plus the
       complement-linear reparameterization `IsEdgeDetector ↔ IsNonEdgeDetector` over any
       `CommRing R` via `B = M0 + ∑ e, Me e`, `D e = -Me e`.
    3. Structural necessity over any `CommRing R`: `B.det = 0`, singleton vanishing
       `(B + D e).det = 0`, adjacent-pair vanishing, K5-star vanishing, and disjoint-pair
       non-vanishing `(B + D e₁ + D e₂).det ≠ 0`.
    4. Exact symmetries over any `CommRing R`: two-sided `GL_d(R)` invariance (also preserving
       rank-1 `vecMulVec u v`), transpose invariance (preserving rank-1), and
       `Equiv.Perm (Fin 6)` vertex-permutation invariance.
    5. Field rank-1 baseline obstruction: if `B = diag(1_{<r})` with `r + 2 < d` over any
       `Field F`, then adding any two rank-1 matrices `vecMulVec u₁ v₁ + vecMulVec u₂ v₂`
       yields `det = 0`; hence any all-rank-1 diagonal detector of `4COL_6` requires `d ≤ r + 2`.
- **TICKS:** Elementary constructive 4-colourings, pigeonhole on `Fin 5 → Fin 4`, algebraic
  identities over `CommRing R`, and explicit 3-row linear dependence over `Field F`; zero
  `sorry`, no `native_decide`, standard axioms only.
- **BREAK:**
  1. `break_zmod3_rank1_deficit_9x9`: for `d = 9`, `r = 6` over `ZMod 3`, NO family of
     rank-1 edge matrices `D e = vecMulVec (u e) (v e)` can detect `NonEdgeCoversK5`,
     failing already on the disjoint pair `({0,1}, {2,3})`.
  2. `break_k5_in_k6_and_repair`: the `K5` subgraph on `{0,1,2,3,4}` inside `Fin 6` fails
     `FourColorable6` and `NonEdgeCoversK5`, whereas removing a single edge `{0,1}` (adding
     `{0,1}` to the missing-edge star at vertex `5`) restores both.
-/

namespace KBL.Fin6K5FreeDetector

open Matrix Finset

/-- The 15 unordered edges on `Fin 6`, matching `56c2b3b36d2f` and `d7946dffcb3d` verbatim. -/
abbrev Edge6 := {p : Fin 6 × Fin 6 // p.1 < p.2}

/-- Construct an ordered edge in `Edge6` from any two distinct vertices. -/
def mkEdge (a b : Fin 6) (h : a ≠ b) : Edge6 :=
  if hab : a < b then ⟨(a, b), hab⟩
  else ⟨(b, a), lt_of_le_of_ne (le_of_not_gt hab) h.symm⟩

lemma mkEdge_endpoints (a b : Fin 6) (h : a ≠ b) :
    ((mkEdge a b h).1.1 = a ∧ (mkEdge a b h).1.2 = b) ∨
    ((mkEdge a b h).1.1 = b ∧ (mkEdge a b h).1.2 = a) := by
  unfold mkEdge
  split_ifs
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr ⟨rfl, rfl⟩

lemma mkEdge_symm (a b : Fin 6) (h : a ≠ b) :
    mkEdge a b h = mkEdge b a h.symm := by
  unfold mkEdge
  by_cases h1 : a < b
  · have h2 : ¬ b < a := not_lt_of_gt h1
    simp [h1, h2]
  · have h2 : b < a := lt_of_le_of_ne (le_of_not_gt h1) h.symm
    simp [h1, h2]

lemma mkEdge_eq_self (e : Edge6) :
    mkEdge e.1.1 e.1.2 (ne_of_lt e.2) = e := by
  apply Subtype.ext
  simp [mkEdge, e.2]

lemma mkEdge_eq_of_endpoints {e : Edge6} {a b : Fin 6} {hab : a ≠ b}
    (h : (e.1.1 = a ∧ e.1.2 = b) ∨ (e.1.1 = b ∧ e.1.2 = a)) :
    e = mkEdge a b hab := by
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have hlt : a < b := by rw [← h1, ← h2]; exact e.2
    apply Subtype.ext
    apply Prod.ext <;> simp [mkEdge, hlt, h1, h2]
  · have hba : ¬ a < b := not_lt_of_gt (by rw [← h1, ← h2]; exact e.2)
    apply Subtype.ext
    apply Prod.ext <;> simp [mkEdge, hba, h1, h2]

/-- 4-colourability on `Edge6 → Bool`, matching `d7946dffcb3d` verbatim. -/
def FourColorable6 (x : Edge6 → Bool) : Prop :=
  ∃ c : Fin 6 → Fin 4, ∀ e : Edge6, x e = true → c e.1.1 ≠ c e.1.2

/-- Presence of a 5-clique avoiding some vertex `v : Fin 6`. -/
def HasK5 (x : Edge6 → Bool) : Prop :=
  ∃ v : Fin 6, ∀ e : Edge6, e.1.1 ≠ v → e.1.2 ≠ v → x e = true

/-- The non-edge covering predicate from `56c2b3b36d2f` verbatim: every 5-clique has a missing edge. -/
def NonEdgeCoversK5 (S : Finset Edge6) : Prop :=
  ∀ v : Fin 6, ∃ e ∈ S, e.1.1 ≠ v ∧ e.1.2 ≠ v

/-- The finset of missing edges (non-edges) of a 6-vertex graph `x : Edge6 → Bool`. -/
def missingEdges (x : Edge6 → Bool) : Finset Edge6 :=
  Finset.univ.filter (fun e => x e = false)

/-- Two edges in `Edge6` are vertex-disjoint. -/
def EdgesDisjoint (e₁ e₂ : Edge6) : Prop :=
  e₁.1.1 ≠ e₂.1.1 ∧ e₁.1.1 ≠ e₂.1.2 ∧ e₁.1.2 ≠ e₂.1.1 ∧ e₁.1.2 ≠ e₂.1.2

/-- A matrix has rank ≤ 1 (outer product `vecMulVec u v`), matching `56c2b3b36d2f`. -/
def IsRankOne {R : Type*} [CommRing R] {d : ℕ} (M : Matrix (Fin d) (Fin d) R) : Prop :=
  ∃ u v : Fin d → R, M = Matrix.vecMulVec u v

/-- Prefix-identity diagonal matrix `diag(1_{<r})`, matching `56c2b3b36d2f`. -/
def diagPrefix {R : Type*} [CommRing R] {d : ℕ} (r : ℕ) : Matrix (Fin d) (Fin d) R :=
  Matrix.diagonal (fun i : Fin d => if i.val < r then (1 : R) else 0)

/-- Exact formal statement of pnp row `56c2b3b36d2f` (63p L2 t0, open). -/
def Hub_56c2b3b36d2f : Prop :=
  let E := Edge6
  let F := ZMod 3
  let M := Matrix (Fin 9) (Fin 9) F
  ∃ (r : Fin 9) (D : E → M),
    (∃ e : E, ¬ ∃ u v : Fin 9 → F, D e = Matrix.vecMulVec u v) ∧
    ∀ S : Finset E,
      (Matrix.diagonal (fun i : Fin 9 => if i.val < r.val then (1 : F) else 0) +
        ∑ e ∈ S, D e).det ≠ 0 ↔
        ∀ v : Fin 6, ∃ e ∈ S, e.1.1 ≠ v ∧ e.1.2 ≠ v

/-- Exact formal statement of pnp row `d7946dffcb3d` (63p L2 t0, open). -/
def Hub_d7946dffcb3d : Prop :=
  ∃ (M0 : Matrix (Fin 8) (Fin 8) (ZMod 3))
    (Me : Edge6 → Matrix (Fin 8) (Fin 8) (ZMod 3)),
    ∀ x : Edge6 → Bool,
      ((∃ c : Fin 6 → Fin 4, ∀ e : Edge6, x e = true → c e.1.1 ≠ c e.1.2) ↔
        ((M0 + ∑ e, if x e = true then Me e else 0).det ≠ 0))

/-! ### Part 1: Combinatorial equivalence `4COL_6 ↔ ¬ HasK5 ↔ NonEdgeCoversK5` -/

theorem fourColorable6_imp_not_hasK5 (x : Edge6 → Bool) :
    FourColorable6 x → ¬ HasK5 x := by
  rintro ⟨c, hc⟩ ⟨v, hv⟩
  let f : {u : Fin 6 // u ≠ v} → Fin 4 := fun u => c u.1
  have hcard : Fintype.card (Fin 4) < Fintype.card {u : Fin 6 // u ≠ v} := by
    have h1 : Fintype.card {u : Fin 6 // u ≠ v} = 5 := by
      rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, Fintype.card_fin]
    rw [h1, Fintype.card_fin]
    omega
  obtain ⟨u₁, u₂, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
  have hne' : u₁.1 ≠ u₂.1 := fun h => hne (Subtype.ext h)
  let e := mkEdge u₁.1 u₂.1 hne'
  rcases mkEdge_endpoints u₁.1 u₂.1 hne' with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have hxe : x e = true := hv e (h1.symm ▸ u₁.2) (h2.symm ▸ u₂.2)
    have hcol := hc e hxe
    rw [h1, h2] at hcol
    exact hcol heq
  · have hxe : x e = true := hv e (h1.symm ▸ u₂.2) (h2.symm ▸ u₁.2)
    have hcol := hc e hxe
    rw [h1, h2] at hcol
    exact hcol heq.symm

lemma fourColorable6_of_two_disjoint_nonedges (x : Edge6 → Bool)
    {a b c d : Fin 6} (hab : a ≠ b) (hcd : c ≠ d)
    (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d)
    (h1 : x (mkEdge a b hab) = false) (h2 : x (mkEdge c d hcd) = false) :
    FourColorable6 x := by
  let S : Finset (Fin 6) := {a, b, c, d}
  have hS : S.card = 4 := by
    simp [S, hab, hac, had, hbc, hbd, hcd]
  have hcompl : (Finset.univ \ S).card = 2 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ, Fintype.card_fin, hS]
  obtain ⟨p, q, _, hEq⟩ := Finset.card_eq_two.mp hcompl
  have hmem_pq : ∀ u : Fin 6, u ≠ a → u ≠ b → u ≠ c → u ≠ d → u = p ∨ u = q := by
    intro u ha hb hc' hd
    have hu : u ∈ Finset.univ \ S := by
      simp [S, ha, hb, hc', hd]
    rw [hEq] at hu
    simpa using hu
  refine ⟨fun u =>
    if u = a ∨ u = b then (0 : Fin 4)
    else if u = c ∨ u = d then 1
    else if u = p then 2
    else 3, ?_⟩
  intro e hxe hcol
  have hne : e.1.1 ≠ e.1.2 := ne_of_lt e.2
  by_cases h1ab : e.1.1 = a ∨ e.1.1 = b
  · by_cases h2ab : e.1.2 = a ∨ e.1.2 = b
    · rcases h1ab with h1' | h1' <;> rcases h2ab with h2' | h2'
      · exact hne (h1'.trans h2'.symm)
      · have he : e = mkEdge a b hab := mkEdge_eq_of_endpoints (Or.inl ⟨h1', h2'⟩)
        rw [he, h1] at hxe; exact Bool.false_ne_true hxe
      · have he : e = mkEdge a b hab := mkEdge_eq_of_endpoints (Or.inr ⟨h1', h2'⟩)
        rw [he, h1] at hxe; exact Bool.false_ne_true hxe
      · exact hne (h1'.trans h2'.symm)
    · simp only [h1ab, ↓reduceIte, h2ab] at hcol
      split_ifs at hcol <;> exact absurd hcol (by decide)
  · by_cases h1cd : e.1.1 = c ∨ e.1.1 = d
    · by_cases h2ab : e.1.2 = a ∨ e.1.2 = b
      · simp only [h1ab, h1cd, h2ab, ↓reduceIte] at hcol
        exact absurd hcol (by decide)
      · by_cases h2cd : e.1.2 = c ∨ e.1.2 = d
        · rcases h1cd with h1' | h1' <;> rcases h2cd with h2' | h2'
          · exact hne (h1'.trans h2'.symm)
          · have he : e = mkEdge c d hcd := mkEdge_eq_of_endpoints (Or.inl ⟨h1', h2'⟩)
            rw [he, h2] at hxe; exact Bool.false_ne_true hxe
          · have he : e = mkEdge c d hcd := mkEdge_eq_of_endpoints (Or.inr ⟨h1', h2'⟩)
            rw [he, h2] at hxe; exact Bool.false_ne_true hxe
          · exact hne (h1'.trans h2'.symm)
        · simp only [h1ab, h1cd, h2ab, h2cd, ↓reduceIte] at hcol
          split_ifs at hcol <;> exact absurd hcol (by decide)
    · by_cases h2ab : e.1.2 = a ∨ e.1.2 = b
      · simp only [h1ab, h1cd, h2ab, ↓reduceIte] at hcol
        split_ifs at hcol <;> exact absurd hcol (by decide)
      · by_cases h2cd : e.1.2 = c ∨ e.1.2 = d
        · simp only [h1ab, h1cd, h2ab, h2cd, ↓reduceIte] at hcol
          split_ifs at hcol <;> exact absurd hcol (by decide)
        · simp only [h1ab, h1cd, h2ab, h2cd, ↓reduceIte] at hcol
          push Not at h1ab h1cd h2ab h2cd
          by_cases h1p : e.1.1 = p
          · by_cases h2p : e.1.2 = p
            · exact hne (h1p.trans h2p.symm)
            · simp only [h1p, h2p, ↓reduceIte] at hcol
              exact absurd hcol (by decide)
          · by_cases h2p : e.1.2 = p
            · simp only [h1p, h2p, ↓reduceIte] at hcol
              exact absurd hcol (by decide)
            · have hq1 : e.1.1 = q := (hmem_pq e.1.1 h1ab.1 h1ab.2 h1cd.1 h1cd.2).resolve_left h1p
              have hq2 : e.1.2 = q := (hmem_pq e.1.2 h2ab.1 h2ab.2 h2cd.1 h2cd.2).resolve_left h2p
              exact hne (hq1.trans hq2.symm)

lemma fourColorable6_of_indep_triple (x : Edge6 → Bool)
    {a b c : Fin 6} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (h1 : x (mkEdge a b hab) = false)
    (h2 : x (mkEdge a c hac) = false)
    (h3 : x (mkEdge b c hbc) = false) :
    FourColorable6 x := by
  let S : Finset (Fin 6) := {a, b, c}
  have hS : S.card = 3 := by
    simp [S, hab, hac, hbc]
  have hcompl : (Finset.univ \ S).card = 3 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ, Fintype.card_fin, hS]
  obtain ⟨p, q, r, _, _, _, hEq⟩ := Finset.card_eq_three.mp hcompl
  have hmem_pqr : ∀ u : Fin 6, u ≠ a → u ≠ b → u ≠ c → u = p ∨ u = q ∨ u = r := by
    intro u ha hb hc'
    have hu : u ∈ Finset.univ \ S := by
      simp [S, ha, hb, hc']
    rw [hEq] at hu
    simpa using hu
  refine ⟨fun u =>
    if u = a ∨ u = b ∨ u = c then (0 : Fin 4)
    else if u = p then 1
    else if u = q then 2
    else 3, ?_⟩
  intro e hxe hcol
  have hne : e.1.1 ≠ e.1.2 := ne_of_lt e.2
  by_cases h1S : e.1.1 = a ∨ e.1.1 = b ∨ e.1.1 = c
  · by_cases h2S : e.1.2 = a ∨ e.1.2 = b ∨ e.1.2 = c
    · rcases h1S with h1' | h1' | h1' <;> rcases h2S with h2' | h2' | h2'
      · exact hne (h1'.trans h2'.symm)
      · have he : e = mkEdge a b hab := mkEdge_eq_of_endpoints (Or.inl ⟨h1', h2'⟩)
        rw [he, h1] at hxe; exact Bool.false_ne_true hxe
      · have he : e = mkEdge a c hac := mkEdge_eq_of_endpoints (Or.inl ⟨h1', h2'⟩)
        rw [he, h2] at hxe; exact Bool.false_ne_true hxe
      · have he : e = mkEdge a b hab := mkEdge_eq_of_endpoints (Or.inr ⟨h1', h2'⟩)
        rw [he, h1] at hxe; exact Bool.false_ne_true hxe
      · exact hne (h1'.trans h2'.symm)
      · have he : e = mkEdge b c hbc := mkEdge_eq_of_endpoints (Or.inl ⟨h1', h2'⟩)
        rw [he, h3] at hxe; exact Bool.false_ne_true hxe
      · have he : e = mkEdge a c hac := mkEdge_eq_of_endpoints (Or.inr ⟨h1', h2'⟩)
        rw [he, h2] at hxe; exact Bool.false_ne_true hxe
      · have he : e = mkEdge b c hbc := mkEdge_eq_of_endpoints (Or.inr ⟨h1', h2'⟩)
        rw [he, h3] at hxe; exact Bool.false_ne_true hxe
      · exact hne (h1'.trans h2'.symm)
    · simp only [h1S, h2S, ↓reduceIte] at hcol
      split_ifs at hcol <;> exact absurd hcol (by decide)
  · by_cases h2S : e.1.2 = a ∨ e.1.2 = b ∨ e.1.2 = c
    · simp only [h1S, h2S, ↓reduceIte] at hcol
      split_ifs at hcol <;> exact absurd hcol (by decide)
    · simp only [h1S, h2S, ↓reduceIte] at hcol
      push Not at h1S h2S
      by_cases h1p : e.1.1 = p
      · by_cases h2p : e.1.2 = p
        · exact hne (h1p.trans h2p.symm)
        · simp only [h1p, h2p, ↓reduceIte] at hcol
          split_ifs at hcol <;> exact absurd hcol (by decide)
      · by_cases h2p : e.1.2 = p
        · simp only [h1p, h2p, ↓reduceIte] at hcol
          split_ifs at hcol <;> exact absurd hcol (by decide)
        · simp only [h1p, h2p, ↓reduceIte] at hcol
          by_cases h1q : e.1.1 = q
          · by_cases h2q : e.1.2 = q
            · exact hne (h1q.trans h2q.symm)
            · simp only [h1q, h2q, ↓reduceIte] at hcol
              exact absurd hcol (by decide)
          · by_cases h2q : e.1.2 = q
            · simp only [h1q, h2q, ↓reduceIte] at hcol
              exact absurd hcol (by decide)
            · have hr1 : e.1.1 = r :=
                ((hmem_pqr e.1.1 h1S.1 h1S.2.1 h1S.2.2).resolve_left h1p).resolve_left h1q
              have hr2 : e.1.2 = r :=
                ((hmem_pqr e.1.2 h2S.1 h2S.2.1 h2S.2.2).resolve_left h2p).resolve_left h2q
              exact hne (hr1.trans hr2.symm)

theorem not_hasK5_imp_fourColorable6 (x : Edge6 → Bool) :
    ¬ HasK5 x → FourColorable6 x := by
  intro hno
  have hall : ∀ v : Fin 6, ∃ e : Edge6, e.1.1 ≠ v ∧ e.1.2 ≠ v ∧ x e = false := by
    intro v
    by_contra h
    push Not at h
    apply hno
    exact ⟨v, fun e h1 h2 => Bool.eq_true_of_not_eq_false (h e h1 h2)⟩
  obtain ⟨e0, _, _, he0⟩ := hall 0
  let a := e0.1.1
  let b := e0.1.2
  have hab : a ≠ b := ne_of_lt e0.2
  have h_ab : x (mkEdge a b hab) = false := by
    have he : e0 = mkEdge a b hab := mkEdge_eq_of_endpoints (Or.inl ⟨rfl, rfl⟩)
    rw [← he]; exact he0
  by_cases hdisj : ∃ e1 : Edge6,
      e1.1.1 ≠ a ∧ e1.1.1 ≠ b ∧ e1.1.2 ≠ a ∧ e1.1.2 ≠ b ∧ x e1 = false
  · obtain ⟨e1, h1a, h1b, h2a, h2b, he1⟩ := hdisj
    have hcd : e1.1.1 ≠ e1.1.2 := ne_of_lt e1.2
    have h_cd : x (mkEdge e1.1.1 e1.1.2 hcd) = false := by
      have he : e1 = mkEdge e1.1.1 e1.1.2 hcd := mkEdge_eq_of_endpoints (Or.inl ⟨rfl, rfl⟩)
      rw [← he]; exact he1
    exact fourColorable6_of_two_disjoint_nonedges x hab hcd
      h1a.symm h2a.symm h1b.symm h2b.symm h_ab h_cd
  · push Not at hdisj
    obtain ⟨ea, hea1, hea2, hxea⟩ := hall b
    have hea_hit : ea.1.1 = a ∨ ea.1.2 = a := by
      by_contra hna
      push Not at hna
      exact hdisj ea hna.1 hea1 hna.2 hea2 hxea
    have hu1 : ∃ u₁ : Fin 6, u₁ ≠ a ∧ u₁ ≠ b ∧ ∃ h : a ≠ u₁, x (mkEdge a u₁ h) = false := by
      rcases hea_hit with h1 | h2
      · have hne : a ≠ ea.1.2 := by rw [← h1]; exact ne_of_lt ea.2
        refine ⟨ea.1.2, hne.symm, hea2, hne, ?_⟩
        have heq : ea = mkEdge a ea.1.2 hne := mkEdge_eq_of_endpoints (Or.inl ⟨h1, rfl⟩)
        rw [← heq]; exact hxea
      · have hne : a ≠ ea.1.1 := by rw [← h2]; exact (ne_of_lt ea.2).symm
        refine ⟨ea.1.1, hne.symm, hea1, hne, ?_⟩
        have heq : ea = mkEdge a ea.1.1 hne := mkEdge_eq_of_endpoints (Or.inr ⟨rfl, h2⟩)
        rw [← heq]; exact hxea
    obtain ⟨eb, heb1, heb2, hxeb⟩ := hall a
    have heb_hit : eb.1.1 = b ∨ eb.1.2 = b := by
      by_contra hnb
      push Not at hnb
      exact hdisj eb heb1 hnb.1 heb2 hnb.2 hxeb
    have hu2 : ∃ u₂ : Fin 6, u₂ ≠ a ∧ u₂ ≠ b ∧ ∃ h : b ≠ u₂, x (mkEdge b u₂ h) = false := by
      rcases heb_hit with h1 | h2
      · have hne : b ≠ eb.1.2 := by rw [← h1]; exact ne_of_lt eb.2
        refine ⟨eb.1.2, heb2, hne.symm, hne, ?_⟩
        have heq : eb = mkEdge b eb.1.2 hne := mkEdge_eq_of_endpoints (Or.inl ⟨h1, rfl⟩)
        rw [← heq]; exact hxeb
      · have hne : b ≠ eb.1.1 := by rw [← h2]; exact (ne_of_lt eb.2).symm
        refine ⟨eb.1.1, heb1, hne.symm, hne, ?_⟩
        have heq : eb = mkEdge b eb.1.1 hne := mkEdge_eq_of_endpoints (Or.inr ⟨rfl, h2⟩)
        rw [← heq]; exact hxeb
    obtain ⟨u₁, hu1a, hu1b, hau1, hxau1⟩ := hu1
    obtain ⟨u₂, hu2a, hu2b, hbu2, hxbu2⟩ := hu2
    by_cases hu : u₁ = u₂
    · subst hu
      exact fourColorable6_of_indep_triple x hab hau1 hbu2 h_ab hxau1 hxbu2
    · exact fourColorable6_of_two_disjoint_nonedges x hau1 hbu2
        hab hu2a.symm hu1b hu hxau1 hxbu2

theorem fourColorable6_iff_not_hasK5 (x : Edge6 → Bool) :
    FourColorable6 x ↔ ¬ HasK5 x :=
  ⟨fourColorable6_imp_not_hasK5 x, not_hasK5_imp_fourColorable6 x⟩

theorem not_hasK5_iff_nonEdgeCoversK5 (x : Edge6 → Bool) :
    ¬ HasK5 x ↔ NonEdgeCoversK5 (missingEdges x) := by
  unfold HasK5 NonEdgeCoversK5 missingEdges
  constructor
  · intro h v
    by_contra hv
    push Not at hv
    apply h
    refine ⟨v, fun e h1 h2 => ?_⟩
    by_contra hne
    have hfalse : x e = false := Bool.eq_false_iff.mpr hne
    have hmem : e ∈ Finset.univ.filter (fun e => x e = false) := by simp [hfalse]
    exact h2 (hv e hmem h1)
  · rintro h ⟨v, hv⟩
    obtain ⟨e, hmem, h1, h2⟩ := h v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
    have htrue : x e = true := hv e h1 h2
    rw [hmem] at htrue
    exact Bool.false_ne_true htrue

theorem fourColorable6_iff_nonEdgeCoversK5 (x : Edge6 → Bool) :
    FourColorable6 x ↔ NonEdgeCoversK5 (missingEdges x) :=
  (fourColorable6_iff_not_hasK5 x).trans (not_hasK5_iff_nonEdgeCoversK5 x)

theorem nonEdgeCoversK5_mono {S T : Finset Edge6} (hST : S ⊆ T) :
    NonEdgeCoversK5 S → NonEdgeCoversK5 T := by
  intro h v
  obtain ⟨e, he, h1, h2⟩ := h v
  exact ⟨e, hST he, h1, h2⟩

theorem not_nonEdgeCoversK5_empty : ¬ NonEdgeCoversK5 (∅ : Finset Edge6) := by
  intro h
  obtain ⟨e, he, _⟩ := h 0
  exact Finset.notMem_empty e he

theorem not_nonEdgeCoversK5_singleton (e : Edge6) : ¬ NonEdgeCoversK5 ({e} : Finset Edge6) := by
  intro h
  obtain ⟨e', he', h1, _⟩ := h e.1.1
  rw [Finset.mem_singleton] at he'
  subst he'
  exact h1 rfl

theorem nonEdgeCoversK5_card_ge_two {S : Finset Edge6} (h : NonEdgeCoversK5 S) :
    2 ≤ S.card := by
  by_contra hlt
  have hle : S.card ≤ 1 := by omega
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle with h0 | h1
  · rw [Finset.card_eq_zero.mp h0] at h
    exact not_nonEdgeCoversK5_empty h
  · obtain ⟨e, rfl⟩ := Finset.card_eq_one.mp h1
    exact not_nonEdgeCoversK5_singleton e h

theorem nonEdgeCoversK5_pair_iff_disjoint (e₁ e₂ : Edge6) :
    NonEdgeCoversK5 ({e₁, e₂} : Finset Edge6) ↔ EdgesDisjoint e₁ e₂ := by
  constructor
  · intro h
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro heq
      obtain ⟨e, he, h1, _⟩ := h e₁.1.1
      rw [Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl
      · exact h1 rfl
      · exact h1 heq.symm
    · intro heq
      obtain ⟨e, he, h1, h2⟩ := h e₁.1.1
      rw [Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl
      · exact h1 rfl
      · exact h2 heq.symm
    · intro heq
      obtain ⟨e, he, h1, h2⟩ := h e₁.1.2
      rw [Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl
      · exact h2 rfl
      · exact h1 heq.symm
    · intro heq
      obtain ⟨e, he, _, h2⟩ := h e₁.1.2
      rw [Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl
      · exact h2 rfl
      · exact h2 heq.symm
  · rintro ⟨h11, h12, h21, h22⟩ v
    by_cases hv : e₁.1.1 = v ∨ e₁.1.2 = v
    · refine ⟨e₂, by simp, ?_, ?_⟩
      · rcases hv with rfl | rfl
        · exact h11.symm
        · exact h21.symm
      · rcases hv with rfl | rfl
        · exact h12.symm
        · exact h22.symm
    · push Not at hv
      exact ⟨e₁, by simp, hv.1, hv.2⟩

/-- The star of all 5 edges incident to a vertex `v : Fin 6`. -/
def starEdges (v : Fin 6) : Finset Edge6 :=
  Finset.univ.filter (fun e => e.1.1 = v ∨ e.1.2 = v)

theorem not_nonEdgeCoversK5_star (v : Fin 6) : ¬ NonEdgeCoversK5 (starEdges v) := by
  intro h
  obtain ⟨e, he, h1, h2⟩ := h v
  simp only [starEdges, Finset.mem_filter, Finset.mem_univ, true_and] at he
  rcases he with rfl | rfl
  · exact h1 rfl
  · exact h2 rfl

/-! ### Part 2: Complement-linear bridge between edge and non-edge detectors -/

/-- Edge-linear matrix family evaluated on `x : Edge6 → Bool`. -/
def evalEdge {R : Type*} [CommRing R] {d : ℕ}
    (M0 : Matrix (Fin d) (Fin d) R) (Me : Edge6 → Matrix (Fin d) (Fin d) R)
    (x : Edge6 → Bool) : Matrix (Fin d) (Fin d) R :=
  M0 + ∑ e : Edge6, if x e = true then Me e else 0

/-- Non-edge-linear matrix family evaluated on `S : Finset Edge6`. -/
def evalNonEdge {R : Type*} [CommRing R] {d : ℕ}
    (B : Matrix (Fin d) (Fin d) R) (D : Edge6 → Matrix (Fin d) (Fin d) R)
    (S : Finset Edge6) : Matrix (Fin d) (Fin d) R :=
  B + ∑ e ∈ S, D e

/-- Edge-linear `d × d` determinant detector of `4COL_6`. -/
def IsEdgeDetector {R : Type*} [CommRing R] {d : ℕ}
    (M0 : Matrix (Fin d) (Fin d) R) (Me : Edge6 → Matrix (Fin d) (Fin d) R) : Prop :=
  ∀ x : Edge6 → Bool, (evalEdge M0 Me x).det ≠ 0 ↔ FourColorable6 x

/-- Non-edge-linear `d × d` determinant detector of `NonEdgeCoversK5`. -/
def IsNonEdgeDetector {R : Type*} [CommRing R] {d : ℕ}
    (B : Matrix (Fin d) (Fin d) R) (D : Edge6 → Matrix (Fin d) (Fin d) R) : Prop :=
  ∀ S : Finset Edge6, (evalNonEdge B D S).det ≠ 0 ↔ NonEdgeCoversK5 S

lemma evalEdge_eq_evalNonEdge_complement {R : Type*} [CommRing R] {d : ℕ}
    (M0 : Matrix (Fin d) (Fin d) R) (Me : Edge6 → Matrix (Fin d) (Fin d) R)
    (x : Edge6 → Bool) :
    evalEdge M0 Me x =
      evalNonEdge (M0 + ∑ e : Edge6, Me e) (fun e => -Me e) (missingEdges x) := by
  unfold evalEdge evalNonEdge missingEdges
  have hsplit :
      (∑ e : Edge6, Me e) =
        (∑ e ∈ Finset.univ.filter (fun e => x e = true), Me e) +
        (∑ e ∈ Finset.univ.filter (fun e => x e = false), Me e) := by
    have hfilt :
        Finset.univ.filter (fun e : Edge6 => ¬ x e = true) =
          Finset.univ.filter (fun e : Edge6 => x e = false) := by
      ext e
      simp [Bool.not_eq_true]
    rw [← hfilt, Finset.sum_filter_add_sum_filter_not]
  have hite :
      (∑ e : Edge6, if x e = true then Me e else 0) =
        ∑ e ∈ Finset.univ.filter (fun e => x e = true), Me e := by
    rw [Finset.sum_filter]
  rw [hite, hsplit, Finset.sum_neg_distrib]
  abel

theorem isEdgeDetector_iff_isNonEdgeDetector {R : Type*} [CommRing R] {d : ℕ}
    (M0 : Matrix (Fin d) (Fin d) R) (Me : Edge6 → Matrix (Fin d) (Fin d) R) :
    IsEdgeDetector M0 Me ↔
      IsNonEdgeDetector (M0 + ∑ e : Edge6, Me e) (fun e => -Me e) := by
  constructor
  · intro h S
    let x : Edge6 → Bool := fun e => decide (e ∉ S)
    have hmiss : missingEdges x = S := by
      ext e
      simp [missingEdges, x]
    have h1 := h x
    rw [evalEdge_eq_evalNonEdge_complement, hmiss, fourColorable6_iff_nonEdgeCoversK5, hmiss] at h1
    exact h1
  · intro h x
    rw [evalEdge_eq_evalNonEdge_complement, fourColorable6_iff_nonEdgeCoversK5]
    exact h (missingEdges x)

theorem hub_d7946dffcb3d_iff :
    Hub_d7946dffcb3d ↔
      ∃ (M0 : Matrix (Fin 8) (Fin 8) (ZMod 3))
        (Me : Edge6 → Matrix (Fin 8) (Fin 8) (ZMod 3)),
        IsEdgeDetector M0 Me := by
  unfold Hub_d7946dffcb3d IsEdgeDetector evalEdge FourColorable6
  constructor
  · rintro ⟨M0, Me, h⟩
    exact ⟨M0, Me, fun x => (h x).symm⟩
  · rintro ⟨M0, Me, h⟩
    exact ⟨M0, Me, fun x => (h x).symm⟩

theorem hub_56c2b3b36d2f_iff :
    Hub_56c2b3b36d2f ↔
      ∃ (r : Fin 9) (D : Edge6 → Matrix (Fin 9) (Fin 9) (ZMod 3)),
        (∃ e : Edge6, ¬ IsRankOne (D e)) ∧
        IsNonEdgeDetector (diagPrefix r.val) D := by
  rfl

/-! ### Part 3: Structural necessity & symmetries over any `CommRing R` -/

theorem nonEdgeDetector_empty_det_zero {R : Type*} [CommRing R] {d : ℕ}
    {B : Matrix (Fin d) (Fin d) R} {D : Edge6 → Matrix (Fin d) (Fin d) R}
    (h : IsNonEdgeDetector B D) :
    B.det = 0 := by
  by_contra hne
  have h1 := (h ∅).mp (by simpa [evalNonEdge] using hne)
  exact not_nonEdgeCoversK5_empty h1

theorem nonEdgeDetector_singleton_det_zero {R : Type*} [CommRing R] {d : ℕ}
    {B : Matrix (Fin d) (Fin d) R} {D : Edge6 → Matrix (Fin d) (Fin d) R}
    (h : IsNonEdgeDetector B D) (e : Edge6) :
    (B + D e).det = 0 := by
  by_contra hne
  have h1 := (h {e}).mp (by simpa [evalNonEdge] using hne)
  exact not_nonEdgeCoversK5_singleton e h1

theorem nonEdgeDetector_adjacent_pair_det_zero {R : Type*} [CommRing R] {d : ℕ}
    {B : Matrix (Fin d) (Fin d) R} {D : Edge6 → Matrix (Fin d) (Fin d) R}
    (h : IsNonEdgeDetector B D) {e₁ e₂ : Edge6} (hadj : ¬ EdgesDisjoint e₁ e₂) :
    (evalNonEdge B D {e₁, e₂}).det = 0 := by
  by_contra hne
  have h1 := (h {e₁, e₂}).mp hne
  exact hadj ((nonEdgeCoversK5_pair_iff_disjoint e₁ e₂).mp h1)

theorem nonEdgeDetector_disjoint_pair_det_ne_zero {R : Type*} [CommRing R] {d : ℕ}
    {B : Matrix (Fin d) (Fin d) R} {D : Edge6 → Matrix (Fin d) (Fin d) R}
    (h : IsNonEdgeDetector B D) {e₁ e₂ : Edge6} (hdisj : EdgesDisjoint e₁ e₂) :
    (B + D e₁ + D e₂).det ≠ 0 := by
  have hne : e₁ ≠ e₂ := by
    intro heq
    subst heq
    exact hdisj.1 rfl
  have h1 := (h {e₁, e₂}).mpr ((nonEdgeCoversK5_pair_iff_disjoint e₁ e₂).mpr hdisj)
  simpa [evalNonEdge, Finset.sum_pair hne, add_assoc] using h1

theorem nonEdgeDetector_star_det_zero {R : Type*} [CommRing R] {d : ℕ}
    {B : Matrix (Fin d) (Fin d) R} {D : Edge6 → Matrix (Fin d) (Fin d) R}
    (h : IsNonEdgeDetector B D) (v : Fin 6) :
    (evalNonEdge B D (starEdges v)).det = 0 := by
  by_contra hne
  exact not_nonEdgeCoversK5_star v ((h (starEdges v)).mp hne)

theorem nonEdgeDetector_gl_equiv {R : Type*} [CommRing R] {d : ℕ}
    {B : Matrix (Fin d) (Fin d) R} {D : Edge6 → Matrix (Fin d) (Fin d) R}
    {P Q : Matrix (Fin d) (Fin d) R} (hP : IsUnit P.det) (hQ : IsUnit Q.det)
    (h : IsNonEdgeDetector B D) :
    IsNonEdgeDetector (P * B * Q) (fun e => P * D e * Q) := by
  intro S
  have heval : evalNonEdge (P * B * Q) (fun e => P * D e * Q) S =
      P * evalNonEdge B D S * Q := by
    unfold evalNonEdge
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sum, Matrix.sum_mul]
  rw [heval, Matrix.det_mul, Matrix.det_mul]
  have hunit : IsUnit (P.det * Q.det) := hP.mul hQ
  have hiff : P.det * (evalNonEdge B D S).det * Q.det ≠ 0 ↔ (evalNonEdge B D S).det ≠ 0 := by
    have hcomm : P.det * (evalNonEdge B D S).det * Q.det =
        (P.det * Q.det) * (evalNonEdge B D S).det := by ring
    rw [hcomm]
    constructor
    · intro hne hz; rw [hz, mul_zero] at hne; exact hne rfl
    · intro hne hz
      obtain ⟨u, hu⟩ := hunit
      have h1 : (u⁻¹ : Rˣ) * (↑u * (evalNonEdge B D S).det) = (u⁻¹ : Rˣ) * 0 := by
        rw [hu, hz]
      simp only [← mul_assoc, Units.inv_mul, one_mul, mul_zero] at h1
      exact hne h1
  exact hiff.trans (h S)

theorem isRankOne_mul_left_right {R : Type*} [CommRing R] {d : ℕ}
    {M P Q : Matrix (Fin d) (Fin d) R} (h : IsRankOne M) :
    IsRankOne (P * M * Q) := by
  rcases h with ⟨u, v, rfl⟩
  refine ⟨P.mulVec u, Q.vecMul v, ?_⟩
  ext i j
  simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.mulVec, Matrix.vecMul,
    dotProduct, Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro l _
  ring

theorem nonEdgeDetector_transpose {R : Type*} [CommRing R] {d : ℕ}
    {B : Matrix (Fin d) (Fin d) R} {D : Edge6 → Matrix (Fin d) (Fin d) R}
    (h : IsNonEdgeDetector B D) :
    IsNonEdgeDetector Bᵀ (fun e => (D e)ᵀ) := by
  intro S
  have heval : evalNonEdge Bᵀ (fun e => (D e)ᵀ) S = (evalNonEdge B D S)ᵀ := by
    unfold evalNonEdge
    rw [Matrix.transpose_add, Matrix.transpose_sum]
  rw [heval, Matrix.det_transpose]
  exact h S

theorem isRankOne_transpose {R : Type*} [CommRing R] {d : ℕ}
    {M : Matrix (Fin d) (Fin d) R} (h : IsRankOne M) :
    IsRankOne Mᵀ := by
  rcases h with ⟨u, v, rfl⟩
  refine ⟨v, u, ?_⟩
  ext i j
  simp [Matrix.vecMulVec_apply, mul_comm]

/-- Action of a vertex permutation `σ : Equiv.Perm (Fin 6)` on `Edge6`. -/
def permEdge (σ : Equiv.Perm (Fin 6)) (e : Edge6) : Edge6 :=
  mkEdge (σ e.1.1) (σ e.1.2) (fun h => ne_of_lt e.2 (σ.injective h))

lemma permEdge_inv (σ : Equiv.Perm (Fin 6)) (e : Edge6) :
    permEdge σ⁻¹ (permEdge σ e) = e := by
  have h1 :
      ((permEdge σ e).1.1 = σ e.1.1 ∧ (permEdge σ e).1.2 = σ e.1.2) ∨
      ((permEdge σ e).1.1 = σ e.1.2 ∧ (permEdge σ e).1.2 = σ e.1.1) :=
    mkEdge_endpoints (σ e.1.1) (σ e.1.2) (fun h => ne_of_lt e.2 (σ.injective h))
  symm
  apply mkEdge_eq_of_endpoints
  rcases h1 with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · exact Or.inl ⟨by rw [ha]; simp, by rw [hb]; simp⟩
  · exact Or.inr ⟨by rw [hb]; simp, by rw [ha]; simp⟩

/-- Equivalence on `Edge6` induced by a vertex permutation. -/
def permEdgeEquiv (σ : Equiv.Perm (Fin 6)) : Edge6 ≃ Edge6 where
  toFun := permEdge σ
  invFun := permEdge σ⁻¹
  left_inv := permEdge_inv σ
  right_inv := by
    intro e
    simpa using permEdge_inv σ⁻¹ e

lemma nonEdgeCoversK5_map_perm (σ : Equiv.Perm (Fin 6)) (S : Finset Edge6) :
    NonEdgeCoversK5 (S.map (permEdgeEquiv σ).toEmbedding) ↔ NonEdgeCoversK5 S := by
  constructor
  · intro h v
    obtain ⟨e', he', h1, h2⟩ := h (σ v)
    rw [Finset.mem_map] at he'
    obtain ⟨e, he, rfl⟩ := he'
    refine ⟨e, he, ?_, ?_⟩
    · intro hv
      rcases mkEdge_endpoints (σ e.1.1) (σ e.1.2) (fun h => ne_of_lt e.2 (σ.injective h)) with
        ⟨ha, _⟩ | ⟨_, hb⟩
      · exact h1 (ha.trans (congrArg σ hv))
      · exact h2 (hb.trans (congrArg σ hv))
    · intro hv
      rcases mkEdge_endpoints (σ e.1.1) (σ e.1.2) (fun h => ne_of_lt e.2 (σ.injective h)) with
        ⟨_, hb⟩ | ⟨ha, _⟩
      · exact h2 (hb.trans (congrArg σ hv))
      · exact h1 (ha.trans (congrArg σ hv))
  · intro h v
    obtain ⟨e, he, h1, h2⟩ := h (σ⁻¹ v)
    refine ⟨permEdge σ e, Finset.mem_map.mpr ⟨e, he, rfl⟩, ?_, ?_⟩
    · intro hv
      dsimp [permEdge] at hv
      rcases mkEdge_endpoints (σ e.1.1) (σ e.1.2) (fun h => ne_of_lt e.2 (σ.injective h)) with
        ⟨ha, _⟩ | ⟨ha, _⟩
      · exact h1 (σ.injective (by rw [← ha, hv]; simp))
      · exact h2 (σ.injective (by rw [← ha, hv]; simp))
    · intro hv
      dsimp [permEdge] at hv
      rcases mkEdge_endpoints (σ e.1.1) (σ e.1.2) (fun h => ne_of_lt e.2 (σ.injective h)) with
        ⟨_, hb⟩ | ⟨_, hb⟩
      · exact h2 (σ.injective (by rw [← hb, hv]; simp))
      · exact h1 (σ.injective (by rw [← hb, hv]; simp))

theorem nonEdgeDetector_perm_vertices {R : Type*} [CommRing R] {d : ℕ}
    {B : Matrix (Fin d) (Fin d) R} {D : Edge6 → Matrix (Fin d) (Fin d) R}
    (σ : Equiv.Perm (Fin 6)) (h : IsNonEdgeDetector B D) :
    IsNonEdgeDetector B (fun e => D (permEdge σ e)) := by
  intro S
  have heval : evalNonEdge B (fun e => D (permEdge σ e)) S =
      evalNonEdge B D (S.map (permEdgeEquiv σ).toEmbedding) := by
    unfold evalNonEdge
    rw [Finset.sum_map]
    rfl
  rw [heval]
  exact (h (S.map (permEdgeEquiv σ).toEmbedding)).trans (nonEdgeCoversK5_map_perm σ S)

/-! ### Part 4: Field rank-1 baseline obstruction (`r + 2 < d` kills all disjoint pairs) -/

/-- Three vectors in `F × F` always admit a nontrivial linear dependence over any `Field F`. -/
lemma exists_dep_three_pairs {F : Type*} [Field F] (a0 b0 a1 b1 a2 b2 : F) :
    ∃ c0 c1 c2 : F,
      (c0 ≠ 0 ∨ c1 ≠ 0 ∨ c2 ≠ 0) ∧
      c0 * a0 + c1 * a1 + c2 * a2 = 0 ∧
      c0 * b0 + c1 * b1 + c2 * b2 = 0 := by
  let d0 := a1 * b2 - b1 * a2
  let d1 := a2 * b0 - b2 * a0
  let d2 := a0 * b1 - b0 * a1
  by_cases hd : d0 ≠ 0 ∨ d1 ≠ 0 ∨ d2 ≠ 0
  · refine ⟨d0, d1, d2, hd, ?_, ?_⟩ <;> dsimp only [d0, d1, d2] <;> ring
  · push Not at hd
    rcases hd with ⟨_, _, hd2⟩
    dsimp only [d2] at hd2
    by_cases ha0 : a0 ≠ 0
    · refine ⟨a1, -a0, 0, Or.inr (Or.inl (neg_ne_zero.mpr ha0)), by ring, ?_⟩
      have h : a1 * b0 + -a0 * b1 + 0 * b2 = -(a0 * b1 - b0 * a1) := by ring
      rw [h, hd2, neg_zero]
    · push Not at ha0
      by_cases hb0 : b0 ≠ 0
      · refine ⟨b1, -b0, 0, Or.inr (Or.inl (neg_ne_zero.mpr hb0)), ?_, by ring⟩
        have h : b1 * a0 + -b0 * a1 + 0 * a2 = -(a1 * b0) := by rw [ha0]; ring
        have h0 : a0 * b1 - b0 * a1 = 0 := hd2
        rw [ha0, zero_mul, zero_sub, neg_eq_zero] at h0
        rw [h, mul_comm a1 b0, h0, neg_zero]
      · push Not at hb0
        exact ⟨1, 0, 0, Or.inl one_ne_zero, by simp [ha0], by simp [hb0]⟩

/-- Over any `Field F`, adding two rank-1 matrices to `diag(1_{<r})` has `det = 0` whenever `r + 2 < d`. -/
theorem diagPrefix_add_two_rankOne_det_zero {F : Type*} [Field F] {d r : ℕ}
    (hr : r + 2 < d) (u₁ v₁ u₂ v₂ : Fin d → F) :
    (diagPrefix (R := F) (d := d) r +
      Matrix.vecMulVec u₁ v₁ + Matrix.vecMulVec u₂ v₂).det = 0 := by
  let M : Matrix (Fin d) (Fin d) F :=
    diagPrefix (R := F) (d := d) r + Matrix.vecMulVec u₁ v₁ + Matrix.vecMulVec u₂ v₂
  let i0 : Fin d := ⟨r, by omega⟩
  let i1 : Fin d := ⟨r + 1, by omega⟩
  let i2 : Fin d := ⟨r + 2, by omega⟩
  have h01 : i0 ≠ i1 := by intro h; have := congrArg Fin.val h; dsimp [i0, i1] at this; omega
  have h02 : i0 ≠ i2 := by intro h; have := congrArg Fin.val h; dsimp [i0, i2] at this; omega
  have h12 : i1 ≠ i2 := by intro h; have := congrArg Fin.val h; dsimp [i1, i2] at this; omega
  obtain ⟨c0, c1, c2, hcne, hcu1, hcu2⟩ :=
    exists_dep_three_pairs (u₁ i0) (u₂ i0) (u₁ i1) (u₂ i1) (u₁ i2) (u₂ i2)
  let w : Fin d → F := fun i =>
    if i = i0 then c0 else if i = i1 then c1 else if i = i2 then c2 else 0
  have hw_ne : w ≠ 0 := by
    intro hw
    rcases hcne with h | h | h
    · have := congrFun hw i0; simp [w] at this; exact h this
    · have := congrFun hw i1; simp [w, h01.symm] at this; exact h this
    · have := congrFun hw i2; simp [w, h02.symm, h12.symm] at this; exact h this
  have hrow : ∀ i : Fin d, r ≤ i.val → ∀ j : Fin d,
      M i j = u₁ i * v₁ j + u₂ i * v₂ j := by
    intro i hi j
    have hnot : ¬ i.val < r := Nat.not_lt.mpr hi
    simp only [M, diagPrefix, Matrix.add_apply, Matrix.diagonal_apply, Matrix.vecMulVec_apply, hnot,
      ↓reduceIte]
    split_ifs <;> simp
  have hmul : Mᵀ.mulVec w = 0 := by
    ext j
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.zero_apply]
    have hsum : (∑ i : Fin d, M i j * w i) =
        M i0 j * c0 + M i1 j * c1 + M i2 j * c2 := by
      have hsupp : ∀ i : Fin d, i ∉ ({i0, i1, i2} : Finset (Fin d)) → M i j * w i = 0 := by
        intro i hi
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
        simp [w, hi.1, hi.2.1, hi.2.2]
      rw [← Finset.sum_subset (Finset.subset_univ ({i0, i1, i2} : Finset (Fin d))) (fun i _ hi => hsupp i hi)]
      rw [Finset.sum_insert (by simp [h01, h02]),
          Finset.sum_insert (by simp [h12]),
          Finset.sum_singleton]
      simp [w, h01.symm, h02.symm, h12.symm, add_assoc]
    rw [hsum,
        hrow i0 (by dsimp [i0]; omega) j,
        hrow i1 (by dsimp [i1]; omega) j,
        hrow i2 (by dsimp [i2]; omega) j]
    calc
      (u₁ i0 * v₁ j + u₂ i0 * v₂ j) * c0 +
        (u₁ i1 * v₁ j + u₂ i1 * v₂ j) * c1 +
        (u₁ i2 * v₁ j + u₂ i2 * v₂ j) * c2
          = (c0 * u₁ i0 + c1 * u₁ i1 + c2 * u₁ i2) * v₁ j +
            (c0 * u₂ i0 + c1 * u₂ i1 + c2 * u₂ i2) * v₂ j := by ring
      _ = 0 * v₁ j + 0 * v₂ j := by rw [hcu1, hcu2]
      _ = 0 := by ring
  have hdetT : Mᵀ.det = 0 :=
    Matrix.exists_mulVec_eq_zero_iff.mp ⟨w, hw_ne, hmul⟩
  simpa [Matrix.det_transpose] using hdetT

/-- Over any `Field F`, an all-rank-1 diagonal-baseline detector of `4COL_6` requires `d ≤ r + 2`. -/
theorem diagPrefix_rank1_requires_r_ge_d_sub_2 {F : Type*} [Field F] {d r : ℕ}
    {D : Edge6 → Matrix (Fin d) (Fin d) F}
    (hdet : IsNonEdgeDetector (diagPrefix r) D)
    (hr1 : ∀ e : Edge6, IsRankOne (D e)) :
    d ≤ r + 2 := by
  by_contra hlt
  have hr : r + 2 < d := Nat.lt_of_not_ge hlt
  let e1 : Edge6 := ⟨(0, 1), by decide⟩
  let e2 : Edge6 := ⟨(2, 3), by decide⟩
  have hdisj : EdgesDisjoint e1 e2 := by
    refine ⟨by decide, by decide, by decide, by decide⟩
  have hne : (diagPrefix (R := F) (d := d) r + D e1 + D e2).det ≠ 0 :=
    nonEdgeDetector_disjoint_pair_det_ne_zero hdet hdisj
  obtain ⟨u1, v1, h1⟩ := hr1 e1
  obtain ⟨u2, v2, h2⟩ := hr1 e2
  rw [h1, h2] at hne
  exact hne (diagPrefix_add_two_rankOne_det_zero hr u1 v1 u2 v2)

/-! ### Part 5: Explicit BREAK tests over `ZMod 3` and `Fin 6` -/

/-- BREAK 1: For `d = 9, r = 6` over `ZMod 3`, NO all-rank-1 family `D` can detect `4COL_6`. -/
theorem break_zmod3_rank1_deficit_9x9
    (D : Edge6 → Matrix (Fin 9) (Fin 9) (ZMod 3))
    (hr1 : ∀ e : Edge6, IsRankOne (D e)) :
    ¬ IsNonEdgeDetector (diagPrefix 6) D := by
  intro hdet
  have hle := diagPrefix_rank1_requires_r_ge_d_sub_2 hdet hr1
  omega

/-- BREAK 2: The `K5` subgraph on `{0,1,2,3,4}` inside `Fin 6` is NOT 4-colourable,
    whereas deleting the single edge `{0,1}` makes it 4-colourable. -/
theorem break_k5_in_k6_and_repair :
    let xK5 : Edge6 → Bool := fun e => decide (e.1.1 ≠ 5 ∧ e.1.2 ≠ 5)
    let xRepaired : Edge6 → Bool :=
      fun e => decide (e.1.1 ≠ 5 ∧ e.1.2 ≠ 5 ∧ ¬ (e.1.1 = 0 ∧ e.1.2 = 1))
    ¬ FourColorable6 xK5 ∧ ¬ NonEdgeCoversK5 (missingEdges xK5) ∧
      FourColorable6 xRepaired ∧ NonEdgeCoversK5 (missingEdges xRepaired) := by
  dsimp only
  have hK5 : HasK5 (fun e : Edge6 => decide (e.1.1 ≠ 5 ∧ e.1.2 ≠ 5)) :=
    ⟨5, fun e h1 h2 => by simp [h1, h2]⟩
  have hnot4 : ¬ FourColorable6 (fun e : Edge6 => decide (e.1.1 ≠ 5 ∧ e.1.2 ≠ 5)) := by
    rw [fourColorable6_iff_not_hasK5]
    exact not_not.mpr hK5
  have hnotCov : ¬ NonEdgeCoversK5 (missingEdges (fun e : Edge6 => decide (e.1.1 ≠ 5 ∧ e.1.2 ≠ 5))) := by
    rw [← not_hasK5_iff_nonEdgeCoversK5]
    exact not_not.mpr hK5
  have hRep : FourColorable6
      (fun e : Edge6 => decide (e.1.1 ≠ 5 ∧ e.1.2 ≠ 5 ∧ ¬ (e.1.1 = 0 ∧ e.1.2 = 1))) := by
    refine ⟨fun v =>
      if v = 0 ∨ v = 1 then (0 : Fin 4)
      else if v = 2 then 1
      else if v = 3 then 2
      else 3, ?_⟩
    intro e hxe
    simp only [decide_eq_true_eq] at hxe
    rcases hxe with ⟨h1, h2, h01⟩
    fin_cases e
    all_goals simp_all
  have hRepCov : NonEdgeCoversK5
      (missingEdges (fun e : Edge6 => decide (e.1.1 ≠ 5 ∧ e.1.2 ≠ 5 ∧ ¬ (e.1.1 = 0 ∧ e.1.2 = 1)))) :=
    (fourColorable6_iff_nonEdgeCoversK5 _).mp hRep
  exact ⟨hnot4, hnotCov, hRep, hRepCov⟩

end KBL.Fin6K5FreeDetector
