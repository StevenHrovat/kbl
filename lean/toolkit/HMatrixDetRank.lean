import Mathlib

/-!
DMP / PDL IM Frame (Front A / pnp, task 002479b0d099):
- COUNT: cluster tree Fin mT (depth <= L), matrix Fin N x Fin N over CommRing F, cut c_cut
  partitions Fin N into S (subtree) and S^c (outside) and Fin n variables into X_S and X_{S^c};
  off-diagonal blocks factor through K = L * r_m ancestors x rank r_m.
- WHY-LINKS:
  1. Cluster-tree reachability: strict decrease of parent^d val gives inSub u v <-> exists d : Nat,
     parent^[d] v = u (transitivity and root reachability).
  2. Unique split ancestor stOf(j) < L for j outside S gives global rank <= K = L * r_m
     factorizations U * V^T on S x S^c and W * Z^T on S^c x S with U, Z depending only on X_S
     and V, W depending only on X_{S^c}.
  3. Block elimination over any CommRing F (no division): H * Lop is block upper-triangular with
     det = det(M), so det(M) = det(H) = det(H') where H' separates X_S rows (alpha + K) from
     X_{S^c} rows (beta + K) with zero blocks (top, beta) and (bottom, alpha).
  4. Perm-decomposition (generalized Laplace expansion) on H' groups valid permutations by the
     K-subset T of the 2K middle columns assigned to top rows; each T factors as A_T(X_S) * B_T(X_{S^c}),
     yielding choose(2*(L*r_m), L*r_m) terms.
- TICKS: finite sums over Finset.powersetCard (L*r_m) (Fin (L*r_m) ⊕ Fin (L*r_m)).
- BREAK: checked L = 0, r_m = 0, N = 0, non-field CommRing F (no inverses used).
- GG: SAY ON 002479b0d099; COUNT ON K = L * r_m middle columns; ANSWER proved in Lean 4 + Mathlib.
-/

section HMatrixDetRank

open scoped BigOperators Matrix

private lemma iterate_root {mT : Nat} (hmT : 0 < mT) (parent : Fin mT → Fin mT)
    (hroot : parent ⟨0, hmT⟩ = ⟨0, hmT⟩) :
    ∀ d : Nat, Nat.iterate parent d ⟨0, hmT⟩ = ⟨0, hmT⟩ := by
  intro d
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [Function.iterate_succ_apply', ih, hroot]

private lemma iterate_val_le {mT : Nat} (hmT : 0 < mT) (parent : Fin mT → Fin mT)
    (hroot : parent ⟨0, hmT⟩ = ⟨0, hmT⟩)
    (hdec : ∀ u : Fin mT, u.val ≠ 0 → (parent u).val + 1 ≤ u.val) :
    ∀ d : Nat, ∀ u : Fin mT, (Nat.iterate parent d u).val ≤ u.val - d := by
  intro d
  induction d with
  | zero =>
    intro u
    simp
  | succ d ih =>
    intro u
    rw [Function.iterate_succ_apply]
    by_cases hu : u.val = 0
    · have hu0 : u = ⟨0, hmT⟩ := Fin.ext hu
      rw [hu0, hroot, iterate_root hmT parent hroot d]
      simp
    · have h1 : (parent u).val + 1 ≤ u.val := hdec u hu
      have h2 := ih (parent u)
      omega

private lemma reaches_root {mT : Nat} (hmT : 0 < mT) (parent : Fin mT → Fin mT)
    (hroot : parent ⟨0, hmT⟩ = ⟨0, hmT⟩)
    (hdec : ∀ u : Fin mT, u.val ≠ 0 → (parent u).val + 1 ≤ u.val)
    (v : Fin mT) :
    ∃ d : Fin (mT + 1), Nat.iterate parent d.val v = ⟨0, hmT⟩ := by
  refine ⟨⟨v.val, by omega⟩, ?_⟩
  have h := iterate_val_le hmT parent hroot hdec v.val v
  exact Fin.ext (by dsimp; omega)

private lemma reaches_bound {mT : Nat} (hmT : 0 < mT) (parent : Fin mT → Fin mT)
    (hroot : parent ⟨0, hmT⟩ = ⟨0, hmT⟩)
    (hdec : ∀ u : Fin mT, u.val ≠ 0 → (parent u).val + 1 ≤ u.val)
    {v u : Fin mT} {d : Nat} (hd : Nat.iterate parent d v = u) :
    ∃ d' : Fin (mT + 1), Nat.iterate parent d'.val v = u := by
  by_cases hu : u.val = 0
  · have hu0 : u = ⟨0, hmT⟩ := Fin.ext hu
    rw [hu0]
    exact reaches_root hmT parent hroot hdec v
  · have h := iterate_val_le hmT parent hroot hdec d v
    rw [hd] at h
    exact ⟨⟨d, by omega⟩, hd⟩

private lemma reaches_trans {mT : Nat} (hmT : 0 < mT) (parent : Fin mT → Fin mT)
    (hroot : parent ⟨0, hmT⟩ = ⟨0, hmT⟩)
    (hdec : ∀ u : Fin mT, u.val ≠ 0 → (parent u).val + 1 ≤ u.val)
    {v u w : Fin mT}
    (h1 : ∃ d : Fin (mT + 1), Nat.iterate parent d.val v = u)
    (h2 : ∃ d : Fin (mT + 1), Nat.iterate parent d.val u = w) :
    ∃ d : Fin (mT + 1), Nat.iterate parent d.val v = w := by
  rcases h1 with ⟨d1, hd1⟩
  rcases h2 with ⟨d2, hd2⟩
  have hadd : Nat.iterate parent (d2.val + d1.val) v = w := by
    rw [Function.iterate_add_apply, hd1, hd2]
  exact reaches_bound hmT parent hroot hdec hadd

private lemma exists_split_ancestor {mT L : Nat} (hmT : 0 < mT) (parent : Fin mT → Fin mT)
    (c_cut : Fin mT)
    (hroot : parent ⟨0, hmT⟩ = ⟨0, hmT⟩)
    (hdec : ∀ u : Fin mT, u.val ≠ 0 → (parent u).val + 1 ≤ u.val)
    (hdepth : ∀ u : Fin mT, Nat.iterate parent L u = ⟨0, hmT⟩)
    (v : Fin mT) (hv : ¬ ∃ d : Fin (mT + 1), Nat.iterate parent d.val v = c_cut) :
    ∃ st : Fin L,
      (Nat.iterate parent st.val c_cut).val ≠ 0 ∧
      (∃ d : Fin (mT + 1), Nat.iterate parent d.val v = parent (Nat.iterate parent st.val c_cut)) ∧
      (¬ ∃ d : Fin (mT + 1), Nat.iterate parent d.val v = Nat.iterate parent st.val c_cut) := by
  classical
  let P : Nat → Prop := fun k => ∃ d : Fin (mT + 1), Nat.iterate parent d.val v = Nat.iterate parent k c_cut
  have hPL : P L := by
    dsimp [P]
    rw [hdepth c_cut]
    exact reaches_root hmT parent hroot hdec v
  have hex : ∃ k, P k := ⟨L, hPL⟩
  let s := Nat.find hex
  have hs_spec : P s := Nat.find_spec hex
  have hs_le : s ≤ L := Nat.find_min' hex hPL
  have hs_pos : 0 < s := by
    by_contra h0
    have hs0 : s = 0 := by omega
    rw [hs0] at hs_spec
    exact hv hs_spec
  have hprev : ¬ P (s - 1) := Nat.find_min hex (by omega)
  refine ⟨⟨s - 1, by omega⟩, ?_, ?_, hprev⟩
  · intro hz
    have h0 : Nat.iterate parent (s - 1) c_cut = ⟨0, hmT⟩ := Fin.ext hz
    apply hprev
    dsimp [P]
    rw [h0]
    exact reaches_root hmT parent hroot hdec v
  · have hstep : parent (Nat.iterate parent (s - 1) c_cut) = Nat.iterate parent s c_cut := by
      rw [← Function.iterate_succ_apply' parent (s - 1) c_cut]
      congr 1
      omega
    rw [hstep]
    exact hs_spec

private def blockSwapEquiv (α β K : Type*) :
    ((α ⊕ β) ⊕ (K ⊕ K)) ≃ ((α ⊕ K) ⊕ (β ⊕ K)) where
  toFun
    | Sum.inl (Sum.inl a) => Sum.inl (Sum.inl a)
    | Sum.inl (Sum.inr b) => Sum.inr (Sum.inl b)
    | Sum.inr (Sum.inl k) => Sum.inr (Sum.inr k)
    | Sum.inr (Sum.inr k) => Sum.inl (Sum.inr k)
  invFun
    | Sum.inl (Sum.inl a) => Sum.inl (Sum.inl a)
    | Sum.inl (Sum.inr k) => Sum.inr (Sum.inr k)
    | Sum.inr (Sum.inl b) => Sum.inl (Sum.inr b)
    | Sum.inr (Sum.inr k) => Sum.inr (Sum.inl k)
  left_inv x := by rcases x with (a | b) | (k | k) <;> rfl
  right_inv x := by rcases x with (a | k) | (b | k) <;> rfl

private def midSplitEquiv (α β K : Type*) :
    ((α ⊕ K) ⊕ (β ⊕ K)) ≃ ((α ⊕ β) ⊕ (K ⊕ K)) where
  toFun
    | Sum.inl (Sum.inl a) => Sum.inl (Sum.inl a)
    | Sum.inl (Sum.inr k) => Sum.inr (Sum.inl k)
    | Sum.inr (Sum.inl b) => Sum.inl (Sum.inr b)
    | Sum.inr (Sum.inr k) => Sum.inr (Sum.inr k)
  invFun
    | Sum.inl (Sum.inl a) => Sum.inl (Sum.inl a)
    | Sum.inl (Sum.inr b) => Sum.inr (Sum.inl b)
    | Sum.inr (Sum.inl k) => Sum.inl (Sum.inr k)
    | Sum.inr (Sum.inr k) => Sum.inr (Sum.inr k)
  left_inv x := by rcases x with (a | k) | (b | k) <;> rfl
  right_inv x := by rcases x with (a | b) | (k | k) <;> rfl

private def augMatrix {F : Type*} [CommRing F]
    {α β K : Type*} [DecidableEq K]
    (A : Matrix α α F) (D : Matrix β β F)
    (U Z : Matrix α K F) (V W : Matrix β K F) :
    Matrix ((α ⊕ K) ⊕ (β ⊕ K)) ((α ⊕ K) ⊕ (β ⊕ K)) F :=
  (Matrix.fromBlocks
    (Matrix.fromBlocks A 0 0 D)
    (Matrix.fromBlocks U 0 0 W)
    (Matrix.fromBlocks 0 (-Vᵀ) (-Zᵀ) 0)
    (1 : Matrix (K ⊕ K) (K ⊕ K) F)).reindex
      (blockSwapEquiv α β K) (blockSwapEquiv α β K)

private lemma det_block_rank_elim {F : Type*} [CommRing F]
    {α β K : Type*} [Fintype α] [Fintype β] [Fintype K]
    [DecidableEq α] [DecidableEq β] [DecidableEq K]
    (A : Matrix α α F) (D : Matrix β β F)
    (U Z : Matrix α K F) (V W : Matrix β K F) :
    (Matrix.fromBlocks A (U * Vᵀ) (W * Zᵀ) D).det =
    (augMatrix A D U Z V W).det := by
  let H : Matrix ((α ⊕ β) ⊕ (K ⊕ K)) ((α ⊕ β) ⊕ (K ⊕ K)) F :=
    Matrix.fromBlocks
      (Matrix.fromBlocks A 0 0 D)
      (Matrix.fromBlocks U 0 0 W)
      (Matrix.fromBlocks 0 (-Vᵀ) (-Zᵀ) 0)
      1
  let Lop : Matrix ((α ⊕ β) ⊕ (K ⊕ K)) ((α ⊕ β) ⊕ (K ⊕ K)) F :=
    Matrix.fromBlocks 1 0 (Matrix.fromBlocks 0 Vᵀ Zᵀ 0) 1
  have hHL : H * Lop =
      Matrix.fromBlocks (Matrix.fromBlocks A (U * Vᵀ) (W * Zᵀ) D)
        (Matrix.fromBlocks U 0 0 W) 0 1 := by
    dsimp [H, Lop]
    rw [Matrix.fromBlocks_multiply]
    simp only [Matrix.mul_one, Matrix.one_mul, Matrix.mul_zero, zero_add]
    congr 1
    · rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_add]
      simp
    · rw [Matrix.fromBlocks_add]
      simp
  have hdetL : Lop.det = 1 := by
    dsimp [Lop]
    rw [Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, Matrix.det_one, mul_one]
  have hdetHL : (H * Lop).det = (Matrix.fromBlocks A (U * Vᵀ) (W * Zᵀ) D).det := by
    rw [hHL, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, mul_one]
  have hH : H.det = (Matrix.fromBlocks A (U * Vᵀ) (W * Zᵀ) D).det := by
    rw [← hdetHL, Matrix.det_mul, hdetL, mul_one]
  change (Matrix.fromBlocks A (U * Vᵀ) (W * Zᵀ) D).det = (H.reindex (blockSwapEquiv α β K) (blockSwapEquiv α β K)).det
  rw [Matrix.det_reindex_self, hH]

private lemma augMatrix_zero_top_beta {F : Type*} [CommRing F]
    {α β K : Type*} [DecidableEq K]
    (A : Matrix α α F) (D : Matrix β β F)
    (U Z : Matrix α K F) (V W : Matrix β K F)
    (i : α ⊕ K) (b : β) :
    augMatrix A D U Z V W (Sum.inl i) (Sum.inr (Sum.inl b)) = 0 := by
  cases i <;> simp [augMatrix, blockSwapEquiv, Matrix.reindex_apply]

private lemma augMatrix_zero_bot_alpha {F : Type*} [CommRing F]
    {α β K : Type*} [DecidableEq K]
    (A : Matrix α α F) (D : Matrix β β F)
    (U Z : Matrix α K F) (V W : Matrix β K F)
    (j : β ⊕ K) (a : α) :
    augMatrix A D U Z V W (Sum.inr j) (Sum.inl (Sum.inl a)) = 0 := by
  cases j <;> simp [augMatrix, blockSwapEquiv, Matrix.reindex_apply]

private def midCol {α β K : Type*} : K ⊕ K → (α ⊕ K) ⊕ (β ⊕ K)
  | Sum.inl k => Sum.inl (Sum.inr k)
  | Sum.inr k => Sum.inr (Sum.inr k)

private lemma midCol_injective {α β K : Type*} : Function.Injective (@midCol α β K) := by
  intro x y h
  rcases x with k | k <;> rcases y with k' | k' <;> simp [midCol] at h <;> simp [h]

private def validPerm {α β K : Type*} (σ : Equiv.Perm ((α ⊕ K) ⊕ (β ⊕ K))) : Prop :=
  (∀ i : α ⊕ K, ∀ b : β, σ (Sum.inl i) ≠ Sum.inr (Sum.inl b)) ∧
  (∀ j : β ⊕ K, ∀ a : α, σ (Sum.inr j) ≠ Sum.inl (Sum.inl a))

private def midSet {α β K : Type*} [Fintype K]
    (σ : Equiv.Perm ((α ⊕ K) ⊕ (β ⊕ K))) : Finset (K ⊕ K) :=
  Finset.univ.filter (fun m : K ⊕ K => (σ.symm (midCol m)).isLeft)

private lemma card_midSet_of_valid {α β K : Type*} [Fintype α] [Fintype β] [Fintype K]
    {σ : Equiv.Perm ((α ⊕ K) ⊕ (β ⊕ K))} (hσ : validPerm σ) :
    (midSet σ).card = Fintype.card K := by
  classical
  let Lset : Finset ((α ⊕ K) ⊕ (β ⊕ K)) :=
    Finset.univ.filter (fun c => (σ.symm c).isLeft)
  have hLcard : Lset.card = Fintype.card α + Fintype.card K := by
    have heq : Lset = Finset.univ.map ⟨fun i : α ⊕ K => σ (Sum.inl i),
        fun i1 i2 h => Sum.inl.inj (σ.injective h)⟩ := by
      ext c
      simp only [Lset, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
      constructor
      · intro hc
        cases h : σ.symm c with
        | inl i =>
          refine ⟨i, ?_⟩
          change σ (Sum.inl i) = c
          rw [← h, Equiv.apply_symm_apply]
        | inr j => simp [h] at hc
      · rintro ⟨i, rfl⟩
        change (σ.symm (σ (Sum.inl i))).isLeft = true
        rw [Equiv.symm_apply_apply]
        rfl
    rw [heq, Finset.card_map, Finset.card_univ, Fintype.card_sum]
  let Aset : Finset ((α ⊕ K) ⊕ (β ⊕ K)) :=
    Finset.univ.map ⟨fun a : α => Sum.inl (Sum.inl a), fun _ _ h => Sum.inl.inj (Sum.inl.inj h)⟩
  let Mset : Finset ((α ⊕ K) ⊕ (β ⊕ K)) :=
    (midSet σ).map ⟨midCol, midCol_injective⟩
  have hdisj : Disjoint Aset Mset := by
    rw [Finset.disjoint_left]
    intro c hA hM
    simp only [Aset, Mset, Finset.mem_map, Finset.mem_univ, true_and,
      Function.Embedding.coeFn_mk] at hA hM
    rcases hA with ⟨a, rfl⟩
    rcases hM with ⟨m, _, hm⟩
    cases m <;> cases hm
  have hUnion : Lset = Aset ∪ Mset := by
    ext c
    simp only [Lset, Aset, Mset, midSet, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
      true_and, Finset.mem_map, Function.Embedding.coeFn_mk]
    rcases c with (a | k) | (b | k)
    · constructor
      · intro _; exact Or.inl ⟨a, rfl⟩
      · intro _
        cases h : σ.symm (Sum.inl (Sum.inl a)) with
        | inl i => rfl
        | inr j =>
          exfalso
          have := hσ.2 j a
          apply this
          rw [← h, Equiv.apply_symm_apply]
    · constructor
      · intro hc; exact Or.inr ⟨Sum.inl k, hc, rfl⟩
      · rintro (⟨a, ha⟩ | ⟨m, hm, hm'⟩)
        · cases ha
        · cases m with
          | inl k' => cases hm'; exact hm
          | inr k' => cases hm'
    · constructor
      · intro hc
        cases h : σ.symm (Sum.inr (Sum.inl b)) with
        | inl i =>
          exfalso
          have := hσ.1 i b
          apply this
          rw [← h, Equiv.apply_symm_apply]
        | inr j => simp [h] at hc
      · rintro (⟨a, ha⟩ | ⟨m, _, hm'⟩)
        · cases ha
        · cases m <;> cases hm'
    · constructor
      · intro hc; exact Or.inr ⟨Sum.inr k, hc, rfl⟩
      · rintro (⟨a, ha⟩ | ⟨m, hm, hm'⟩)
        · cases ha
        · cases m with
          | inl k' => cases hm'
          | inr k' => cases hm'; exact hm
  have hcard : Lset.card = Aset.card + Mset.card := by
    rw [hUnion, Finset.card_union_of_disjoint hdisj]
  have hAcard : Aset.card = Fintype.card α := by
    simp [Aset]
  have hMcard : Mset.card = (midSet σ).card := by
    simp [Mset]
  omega

private lemma card_mem_eq {K : Type*} [Fintype K] [DecidableEq K]
    (T : Finset (K ⊕ K)) (hT : T.card = Fintype.card K) :
    Fintype.card K = Fintype.card {m : K ⊕ K // m ∈ T} := by
  rw [Fintype.card_coe, hT]

private lemma card_not_mem_eq {K : Type*} [Fintype K] [DecidableEq K]
    (T : Finset (K ⊕ K)) (hT : T.card = Fintype.card K) :
    Fintype.card K = Fintype.card {m : K ⊕ K // m ∉ T} := by
  classical
  have hcomp : Fintype.card {m : K ⊕ K // m ∉ T} = Fintype.card (K ⊕ K) - T.card := by
    rw [Fintype.card_subtype_compl, Fintype.card_coe]
  rw [hcomp, Fintype.card_sum, hT]
  omega

private noncomputable def canonMidEquiv {K : Type*} [Fintype K] [DecidableEq K]
    (T : Finset (K ⊕ K)) (hT : T.card = Fintype.card K) :
    Equiv.Perm (K ⊕ K) :=
  (Equiv.sumCongr
    (Fintype.equivOfCardEq (card_mem_eq T hT))
    (Fintype.equivOfCardEq (card_not_mem_eq T hT))).trans
      (Equiv.sumCompl (· ∈ T))

private lemma canonMidEquiv_inl_mem {K : Type*} [Fintype K] [DecidableEq K]
    (T : Finset (K ⊕ K)) (hT : T.card = Fintype.card K) (k : K) :
    canonMidEquiv T hT (Sum.inl k) ∈ T :=
  (Fintype.equivOfCardEq (card_mem_eq T hT) k).2

private lemma canonMidEquiv_inr_not_mem {K : Type*} [Fintype K] [DecidableEq K]
    (T : Finset (K ⊕ K)) (hT : T.card = Fintype.card K) (k : K) :
    canonMidEquiv T hT (Sum.inr k) ∉ T :=
  (Fintype.equivOfCardEq (card_not_mem_eq T hT) k).2

private lemma canonMidEquiv_symm_isLeft_iff {K : Type*} [Fintype K] [DecidableEq K]
    (T : Finset (K ⊕ K)) (hT : T.card = Fintype.card K) (m : K ⊕ K) :
    ((canonMidEquiv T hT).symm m).isLeft = true ↔ m ∈ T := by
  cases h : (canonMidEquiv T hT).symm m with
  | inl k =>
    have hm : m = canonMidEquiv T hT (Sum.inl k) := by
      rw [← h, Equiv.apply_symm_apply]
    rw [hm]
    simp [canonMidEquiv_inl_mem]
  | inr k =>
    have hm : m = canonMidEquiv T hT (Sum.inr k) := by
      rw [← h, Equiv.apply_symm_apply]
    rw [hm]
    simp [canonMidEquiv_inr_not_mem]

private noncomputable def canonTau {α β K : Type*} [Fintype K] [DecidableEq K]
    (T : Finset (K ⊕ K)) (hT : T.card = Fintype.card K) :
    Equiv.Perm ((α ⊕ K) ⊕ (β ⊕ K)) :=
  ((midSplitEquiv α β K).trans
    (Equiv.sumCongr (Equiv.refl (α ⊕ β)) (canonMidEquiv T hT))).trans
      (midSplitEquiv α β K).symm

private lemma canonTau_inl_inl {α β K : Type*} [Fintype K] [DecidableEq K]
    (T : Finset (K ⊕ K)) (hT : T.card = Fintype.card K) (a : α) :
    canonTau (α := α) (β := β) T hT (Sum.inl (Sum.inl a)) = Sum.inl (Sum.inl a) := rfl

private lemma canonTau_inr_inl {α β K : Type*} [Fintype K] [DecidableEq K]
    (T : Finset (K ⊕ K)) (hT : T.card = Fintype.card K) (b : β) :
    canonTau (α := α) (β := β) T hT (Sum.inr (Sum.inl b)) = Sum.inr (Sum.inl b) := rfl

private lemma canonTau_inl_inr {α β K : Type*} [Fintype K] [DecidableEq K]
    (T : Finset (K ⊕ K)) (hT : T.card = Fintype.card K) (k : K) :
    canonTau (α := α) (β := β) T hT (Sum.inl (Sum.inr k)) =
      midCol (canonMidEquiv T hT (Sum.inl k)) := by
  dsimp [canonTau, midSplitEquiv]
  cases canonMidEquiv T hT (Sum.inl k) <;> rfl

private lemma canonTau_inr_inr {α β K : Type*} [Fintype K] [DecidableEq K]
    (T : Finset (K ⊕ K)) (hT : T.card = Fintype.card K) (k : K) :
    canonTau (α := α) (β := β) T hT (Sum.inr (Sum.inr k)) =
      midCol (canonMidEquiv T hT (Sum.inr k)) := by
  dsimp [canonTau, midSplitEquiv]
  cases canonMidEquiv T hT (Sum.inr k) <;> rfl

private lemma canonTau_symm_midCol {α β K : Type*} [Fintype K] [DecidableEq K]
    (T : Finset (K ⊕ K)) (hT : T.card = Fintype.card K) (m : K ⊕ K) :
    (canonTau (α := α) (β := β) T hT).symm (midCol m) =
      midCol ((canonMidEquiv T hT).symm m) := by
  rcases m with k | k <;>
  · dsimp [canonTau, midSplitEquiv, midCol]
    cases (canonMidEquiv T hT).symm _ <;> rfl

private lemma midCol_isLeft {α β K : Type*} (m : K ⊕ K) :
    (@midCol α β K m).isLeft = m.isLeft := by
  cases m <;> rfl

private lemma canonTau_valid_midSet {α β K : Type*} [Fintype K] [DecidableEq K]
    (T : Finset (K ⊕ K)) (hT : T.card = Fintype.card K)
    (ρ₁ : Equiv.Perm (α ⊕ K)) (ρ₂ : Equiv.Perm (β ⊕ K)) :
    validPerm (canonTau (α := α) (β := β) T hT * Equiv.Perm.sumCongr ρ₁ ρ₂) ∧
    midSet (canonTau (α := α) (β := β) T hT * Equiv.Perm.sumCongr ρ₁ ρ₂) = T := by
  let τ := canonTau (α := α) (β := β) T hT
  let σ := τ * Equiv.Perm.sumCongr ρ₁ ρ₂
  have hval : validPerm σ := by
    constructor
    · intro i b
      change τ (Sum.inl (ρ₁ i)) ≠ Sum.inr (Sum.inl b)
      cases ρ₁ i with
      | inl a => rw [canonTau_inl_inl]; simp
      | inr k =>
        rw [canonTau_inl_inr]
        cases canonMidEquiv T hT (Sum.inl k) <;> simp [midCol]
    · intro j a
      change τ (Sum.inr (ρ₂ j)) ≠ Sum.inl (Sum.inl a)
      cases ρ₂ j with
      | inl b => rw [canonTau_inr_inl]; simp
      | inr k =>
        rw [canonTau_inr_inr]
        cases canonMidEquiv T hT (Sum.inr k) <;> simp [midCol]
  refine ⟨hval, ?_⟩
  ext m
  simp only [midSet, Finset.mem_filter, Finset.mem_univ, true_and]
  have hsymm : σ.symm (midCol m) = (Equiv.Perm.sumCongr ρ₁.symm ρ₂.symm) (τ.symm (midCol m)) := by
    rfl
  rw [hsymm, canonTau_symm_midCol]
  have hisL : ((Equiv.Perm.sumCongr ρ₁.symm ρ₂.symm) (midCol ((canonMidEquiv T hT).symm m))).isLeft =
      ((canonMidEquiv T hT).symm m).isLeft := by
    cases (canonMidEquiv T hT).symm m <;> rfl
  rw [hisL, canonMidEquiv_symm_isLeft_iff]

private lemma perm_sum_decompose {X Y : Type*} (π : Equiv.Perm (X ⊕ Y))
    (hL : ∀ x : X, (π (Sum.inl x)).isLeft = true)
    (hR : ∀ y : Y, (π (Sum.inr y)).isLeft = false) :
    ∃ (ρ₁ : Equiv.Perm X) (ρ₂ : Equiv.Perm Y), π = Equiv.Perm.sumCongr ρ₁ ρ₂ := by
  have hL' : ∀ x : X, ∃ x' : X, π (Sum.inl x) = Sum.inl x' := by
    intro x; cases h : π (Sum.inl x) with
    | inl x' => exact ⟨x', rfl⟩
    | inr y' => have := hL x; rw [h] at this; simp at this
  have hR' : ∀ y : Y, ∃ y' : Y, π (Sum.inr y) = Sum.inr y' := by
    intro y; cases h : π (Sum.inr y) with
    | inl x' => have := hR y; rw [h] at this; simp at this
    | inr y' => exact ⟨y', rfl⟩
  have hLs : ∀ x : X, ∃ x' : X, π.symm (Sum.inl x) = Sum.inl x' := by
    intro x; cases h : π.symm (Sum.inl x) with
    | inl x' => exact ⟨x', rfl⟩
    | inr y' =>
      have := hR y'
      rw [← h, Equiv.apply_symm_apply] at this
      simp at this
  have hRs : ∀ y : Y, ∃ y' : Y, π.symm (Sum.inr y) = Sum.inr y' := by
    intro y; cases h : π.symm (Sum.inr y) with
    | inl x' =>
      have := hL x'
      rw [← h, Equiv.apply_symm_apply] at this
      simp at this
    | inr y' => exact ⟨y', rfl⟩
  choose f hf using hL'
  choose fi hfi using hLs
  choose g hg using hR'
  choose gi hgi using hRs
  let ρ₁ : Equiv.Perm X :=
    { toFun := f, invFun := fi,
      left_inv := fun x => Sum.inl.inj (by rw [← hfi, ← hf, Equiv.symm_apply_apply]),
      right_inv := fun x => Sum.inl.inj (by rw [← hf, ← hfi, Equiv.apply_symm_apply]) }
  let ρ₂ : Equiv.Perm Y :=
    { toFun := g, invFun := gi,
      left_inv := fun y => Sum.inr.inj (by rw [← hgi, ← hg, Equiv.symm_apply_apply]),
      right_inv := fun y => Sum.inr.inj (by rw [← hg, ← hgi, Equiv.apply_symm_apply]) }
  refine ⟨ρ₁, ρ₂, ?_⟩
  ext z
  cases z with
  | inl x => exact hf x
  | inr y => exact hg y

private lemma exists_perm_factor_of_valid_midSet {α β K : Type*} [Fintype K] [DecidableEq K]
    (T : Finset (K ⊕ K)) (hT : T.card = Fintype.card K)
    {σ : Equiv.Perm ((α ⊕ K) ⊕ (β ⊕ K))} (hval : validPerm σ) (hmid : midSet σ = T) :
    ∃ (ρ₁ : Equiv.Perm (α ⊕ K)) (ρ₂ : Equiv.Perm (β ⊕ K)),
      σ = canonTau (α := α) (β := β) T hT * Equiv.Perm.sumCongr ρ₁ ρ₂ := by
  let τ := canonTau (α := α) (β := β) T hT
  let π := τ⁻¹ * σ
  have hL : ∀ i : α ⊕ K, (π (Sum.inl i)).isLeft = true := by
    intro i
    change (τ.symm (σ (Sum.inl i))).isLeft = true
    cases h : σ (Sum.inl i) with
    | inl z =>
      cases z with
      | inl a =>
        have : τ.symm (Sum.inl (Sum.inl a)) = Sum.inl (Sum.inl a) := by
          rw [Equiv.symm_apply_eq]; rfl
        rw [this]; rfl
      | inr k =>
        have hm : Sum.inl k ∈ T := by
          rw [← hmid]
          simp only [midSet, Finset.mem_filter, Finset.mem_univ, true_and]
          change (σ.symm (Sum.inl (Sum.inr k))).isLeft = true
          rw [← h, Equiv.symm_apply_apply]; rfl
        change (τ.symm (midCol (Sum.inl k))).isLeft = true
        rw [canonTau_symm_midCol, midCol_isLeft, canonMidEquiv_symm_isLeft_iff]
        exact hm
    | inr z =>
      cases z with
      | inl b => exact absurd h (hval.1 i b)
      | inr k =>
        have hm : Sum.inr k ∈ T := by
          rw [← hmid]
          simp only [midSet, Finset.mem_filter, Finset.mem_univ, true_and]
          change (σ.symm (Sum.inr (Sum.inr k))).isLeft = true
          rw [← h, Equiv.symm_apply_apply]; rfl
        change (τ.symm (midCol (Sum.inr k))).isLeft = true
        rw [canonTau_symm_midCol, midCol_isLeft, canonMidEquiv_symm_isLeft_iff]
        exact hm
  have hR : ∀ j : β ⊕ K, (π (Sum.inr j)).isLeft = false := by
    intro j
    change (τ.symm (σ (Sum.inr j))).isLeft = false
    cases h : σ (Sum.inr j) with
    | inl z =>
      cases z with
      | inl a => exact absurd h (hval.2 j a)
      | inr k =>
        have hm : Sum.inl k ∉ T := by
          rw [← hmid]
          simp only [midSet, Finset.mem_filter, Finset.mem_univ, true_and]
          change ¬ (σ.symm (Sum.inl (Sum.inr k))).isLeft = true
          rw [← h, Equiv.symm_apply_apply]; simp
        change (τ.symm (midCol (Sum.inl k))).isLeft = false
        rw [canonTau_symm_midCol, midCol_isLeft]
        cases h' : (canonMidEquiv T hT).symm (Sum.inl k) with
        | inl _ =>
          exfalso
          apply hm
          rw [← canonMidEquiv_symm_isLeft_iff T hT, h']
          rfl
        | inr _ => rfl
    | inr z =>
      cases z with
      | inl b =>
        have : τ.symm (Sum.inr (Sum.inl b)) = Sum.inr (Sum.inl b) := by
          rw [Equiv.symm_apply_eq]; rfl
        rw [this]; rfl
      | inr k =>
        have hm : Sum.inr k ∉ T := by
          rw [← hmid]
          simp only [midSet, Finset.mem_filter, Finset.mem_univ, true_and]
          change ¬ (σ.symm (Sum.inr (Sum.inr k))).isLeft = true
          rw [← h, Equiv.symm_apply_apply]; simp
        change (τ.symm (midCol (Sum.inr k))).isLeft = false
        rw [canonTau_symm_midCol, midCol_isLeft]
        cases h' : (canonMidEquiv T hT).symm (Sum.inr k) with
        | inl _ =>
          exfalso
          apply hm
          rw [← canonMidEquiv_symm_isLeft_iff T hT, h']
          rfl
        | inr _ => rfl
  rcases perm_sum_decompose π hL hR with ⟨ρ₁, ρ₂, hπ⟩
  refine ⟨ρ₁, ρ₂, ?_⟩
  rw [← hπ]
  exact (mul_inv_cancel_left τ σ).symm

private lemma det_augMatrix_laplace {F : Type*} [CommRing F]
    {α β K : Type*} [Fintype α] [Fintype β] [Fintype K]
    [DecidableEq α] [DecidableEq β] [DecidableEq K]
    (H : Matrix ((α ⊕ K) ⊕ (β ⊕ K)) ((α ⊕ K) ⊕ (β ⊕ K)) F)
    (h01 : ∀ i : α ⊕ K, ∀ b : β, H (Sum.inl i) (Sum.inr (Sum.inl b)) = 0)
    (h02 : ∀ j : β ⊕ K, ∀ a : α, H (Sum.inr j) (Sum.inl (Sum.inl a)) = 0) :
    H.det =
      ∑ T : {T : Finset (K ⊕ K) // T ∈ Finset.powersetCard (Fintype.card K) (Finset.univ : Finset (K ⊕ K))},
        (let hT : T.1.card = Fintype.card K := (Finset.mem_powersetCard.mp T.2).2
         let τ := canonTau (α := α) (β := β) T.1 hT
         (Equiv.Perm.sign τ •
            ∑ ρ₁ : Equiv.Perm (α ⊕ K),
              Equiv.Perm.sign ρ₁ • ∏ i₁ : α ⊕ K, H (Sum.inl i₁) (τ (Sum.inl (ρ₁ i₁)))) *
         (∑ ρ₂ : Equiv.Perm (β ⊕ K),
            Equiv.Perm.sign ρ₂ • ∏ i₂ : β ⊕ K, H (Sum.inr i₂) (τ (Sum.inr (ρ₂ i₂))))) := by
  classical
  have hdetT : H.det = ∑ σ : Equiv.Perm ((α ⊕ K) ⊕ (β ⊕ K)),
      Equiv.Perm.sign σ • ∏ i, H i (σ i) := by
    rw [← Matrix.det_transpose, Matrix.det_apply]
    rfl
  rw [hdetT]
  have hfilter :
      (∑ σ : Equiv.Perm ((α ⊕ K) ⊕ (β ⊕ K)), Equiv.Perm.sign σ • ∏ i, H i (σ i)) =
      ∑ σ ∈ Finset.univ.filter validPerm, Equiv.Perm.sign σ • ∏ i, H i (σ i) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun σ _ => ?_
    split_ifs with hσ
    · rfl
    · suffices hprod : ∏ i, H i (σ i) = 0 by rw [hprod, smul_zero]
      simp only [validPerm, not_and_or, not_forall, not_ne_iff] at hσ
      rcases hσ with ⟨i, b, hb⟩ | ⟨j, a, ha⟩
      · exact Finset.prod_eq_zero (Finset.mem_univ (Sum.inl i)) (by rw [hb]; exact h01 i b)
      · exact Finset.prod_eq_zero (Finset.mem_univ (Sum.inr j)) (by rw [ha]; exact h02 j a)
  rw [hfilter]
  let Pset := Finset.powersetCard (Fintype.card K) (Finset.univ : Finset (K ⊕ K))
  rw [← Finset.sum_fiberwise_of_maps_to (g := midSet) (t := Pset)]
  · rw [← Finset.sum_attach Pset]
    rw [← Finset.univ_eq_attach]
    refine Finset.sum_congr rfl fun T _ => ?_
    have hT : T.1.card = Fintype.card K := (Finset.mem_powersetCard.mp T.2).2
    let τ := canonTau (α := α) (β := β) T.1 hT
    have hfiber :
        ∑ σ ∈ (Finset.univ.filter validPerm).filter (fun σ => midSet σ = T.1),
          Equiv.Perm.sign σ • ∏ i, H i (σ i) =
        ∑ p : Equiv.Perm (α ⊕ K) × Equiv.Perm (β ⊕ K),
          Equiv.Perm.sign (τ * Equiv.Perm.sumCongr p.1 p.2) •
            ∏ i, H i ((τ * Equiv.Perm.sumCongr p.1 p.2) i) := by
      symm
      refine Finset.sum_bij (fun p _ => τ * Equiv.Perm.sumCongr p.1 p.2) ?_ ?_ ?_ ?_
      · intro p _
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact canonTau_valid_midSet T.1 hT p.1 p.2
      · intro p1 _ p2 _ heq
        have hsc : Equiv.Perm.sumCongr p1.1 p1.2 = Equiv.Perm.sumCongr p2.1 p2.2 :=
          mul_left_cancel heq
        ext x
        · have := Equiv.congr_fun hsc (Sum.inl x)
          exact Sum.inl.inj this
        · have := Equiv.congr_fun hsc (Sum.inr x)
          exact Sum.inr.inj this
      · intro σ hσ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ
        rcases exists_perm_factor_of_valid_midSet T.1 hT hσ.1 hσ.2 with ⟨ρ₁, ρ₂, hEq⟩
        exact ⟨(ρ₁, ρ₂), Finset.mem_univ _, hEq.symm⟩
      · intro p _; rfl
    rw [hfiber, Fintype.sum_prod_type]
    have hterm : ∀ (ρ₁ : Equiv.Perm (α ⊕ K)) (ρ₂ : Equiv.Perm (β ⊕ K)),
        Equiv.Perm.sign (τ * Equiv.Perm.sumCongr ρ₁ ρ₂) •
          ∏ i : (α ⊕ K) ⊕ (β ⊕ K), H i ((τ * Equiv.Perm.sumCongr ρ₁ ρ₂) i) =
        (Equiv.Perm.sign τ • (Equiv.Perm.sign ρ₁ •
          ∏ x : α ⊕ K, H (Sum.inl x) (τ (Sum.inl (ρ₁ x))))) *
        (Equiv.Perm.sign ρ₂ •
          ∏ y : β ⊕ K, H (Sum.inr y) (τ (Sum.inr (ρ₂ y)))) := by
      intro ρ₁ ρ₂
      rw [map_mul, Equiv.Perm.sign_sumCongr, Fintype.prod_sum_type]
      have h1 : ∀ x : α ⊕ K, (τ * Equiv.Perm.sumCongr ρ₁ ρ₂) (Sum.inl x) = τ (Sum.inl (ρ₁ x)) :=
        fun _ => rfl
      have h2 : ∀ y : β ⊕ K, (τ * Equiv.Perm.sumCongr ρ₁ ρ₂) (Sum.inr y) = τ (Sum.inr (ρ₂ y)) :=
        fun _ => rfl
      simp_rw [h1, h2]
      simp only [Units.smul_def, zsmul_eq_mul, Units.val_mul, Int.cast_mul]
      ring
    calc ∑ ρ₁ : Equiv.Perm (α ⊕ K), ∑ ρ₂ : Equiv.Perm (β ⊕ K),
          Equiv.Perm.sign (τ * Equiv.Perm.sumCongr ρ₁ ρ₂) •
            ∏ i : (α ⊕ K) ⊕ (β ⊕ K), H i ((τ * Equiv.Perm.sumCongr ρ₁ ρ₂) i)
        = ∑ ρ₁ : Equiv.Perm (α ⊕ K), ∑ ρ₂ : Equiv.Perm (β ⊕ K),
            (Equiv.Perm.sign τ • (Equiv.Perm.sign ρ₁ •
              ∏ x : α ⊕ K, H (Sum.inl x) (τ (Sum.inl (ρ₁ x))))) *
            (Equiv.Perm.sign ρ₂ •
              ∏ y : β ⊕ K, H (Sum.inr y) (τ (Sum.inr (ρ₂ y)))) := by
          refine Finset.sum_congr rfl fun ρ₁ _ => Finset.sum_congr rfl fun ρ₂ _ => hterm ρ₁ ρ₂
      _ = (∑ ρ₁ : Equiv.Perm (α ⊕ K), Equiv.Perm.sign τ • (Equiv.Perm.sign ρ₁ •
              ∏ x : α ⊕ K, H (Sum.inl x) (τ (Sum.inl (ρ₁ x))))) *
          (∑ ρ₂ : Equiv.Perm (β ⊕ K), Equiv.Perm.sign ρ₂ •
              ∏ y : β ⊕ K, H (Sum.inr y) (τ (Sum.inr (ρ₂ y)))) := by
          rw [Finset.sum_mul_sum]
      _ = (Equiv.Perm.sign τ • ∑ ρ₁ : Equiv.Perm (α ⊕ K), Equiv.Perm.sign ρ₁ •
              ∏ x : α ⊕ K, H (Sum.inl x) (τ (Sum.inl (ρ₁ x)))) *
          (∑ ρ₂ : Equiv.Perm (β ⊕ K), Equiv.Perm.sign ρ₂ •
              ∏ y : β ⊕ K, H (Sum.inr y) (τ (Sum.inr (ρ₂ y)))) := by
          rw [← Finset.smul_sum]
  · intro σ hσ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ
    exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, card_midSet_of_valid hσ⟩

end HMatrixDetRank

theorem t_002479b0d099 :
  ∀ (F : Type) [CommRing F] (n mT L N r_m : Nat) (hmT : Nat.lt 0 mT) (parent : Fin mT → Fin mT) (c_cut : Fin mT), parent ⟨0, hmT⟩ = ⟨0, hmT⟩ → (∀ u : Fin mT, u.val ≠ 0 → (parent u).val + 1 ≤ u.val) → (∀ u : Fin mT, Nat.iterate parent L u = ⟨0, hmT⟩) → ∀ (xbag : Fin n → Fin mT) (nodeOf : Fin N → Fin mT) (MD : (Fin n → Bool) → Matrix (Fin N) (Fin N) F) (U1D V2D W2D Z1D : Fin mT → (Fin n → Bool) → Fin N → Fin r_m → F), (∀ i i2 x1 x2, (∃ d : Fin (mT + 1), Nat.iterate parent d.val (nodeOf i) = c_cut) → (∃ d : Fin (mT + 1), Nat.iterate parent d.val (nodeOf i2) = c_cut) → (∀ v : Fin n, (∃ d : Fin (mT + 1), Nat.iterate parent d.val (xbag v) = c_cut) → x1 v = x2 v) → MD x1 i i2 = MD x2 i i2) → (∀ i i2 x1 x2, (¬ ∃ d : Fin (mT + 1), Nat.iterate parent d.val (nodeOf i) = c_cut) → (¬ ∃ d : Fin (mT + 1), Nat.iterate parent d.val (nodeOf i2) = c_cut) → (∀ v : Fin n, (¬ ∃ d : Fin (mT + 1), Nat.iterate parent d.val (xbag v) = c_cut) → x1 v = x2 v) → MD x1 i i2 = MD x2 i i2) → (∀ u x i i2, u.val ≠ 0 → (∃ d : Fin (mT + 1), Nat.iterate parent d.val (nodeOf i) = u) → (∃ d : Fin (mT + 1), Nat.iterate parent d.val (nodeOf i2) = parent u) → (¬ ∃ d : Fin (mT + 1), Nat.iterate parent d.val (nodeOf i2) = u) → MD x i i2 = Finset.sum (Finset.univ : Finset (Fin r_m)) (fun t ↦ U1D u x i t * V2D u x i2 t)) → (∀ u x i i2, u.val ≠ 0 → (∃ d : Fin (mT + 1), Nat.iterate parent d.val (nodeOf i2) = u) → (∃ d : Fin (mT + 1), Nat.iterate parent d.val (nodeOf i) = parent u) → (¬ ∃ d : Fin (mT + 1), Nat.iterate parent d.val (nodeOf i) = u) → MD x i i2 = Finset.sum (Finset.univ : Finset (Fin r_m)) (fun t ↦ W2D u x i t * Z1D u x i2 t)) → (∀ (st : Fin L) i t x1 x2, (∃ d : Fin (mT + 1), Nat.iterate parent d.val (nodeOf i) = c_cut) → (∀ v : Fin n, (∃ d : Fin (mT + 1), Nat.iterate parent d.val (xbag v) = c_cut) → x1 v = x2 v) → U1D (Nat.iterate parent st.val c_cut) x1 i t = U1D (Nat.iterate parent st.val c_cut) x2 i t ∧ Z1D (Nat.iterate parent st.val c_cut) x1 i t = Z1D (Nat.iterate parent st.val c_cut) x2 i t) → (∀ (st : Fin L) i t x1 x2, (¬ ∃ d : Fin (mT + 1), Nat.iterate parent d.val (nodeOf i) = c_cut) → (∀ v : Fin n, (¬ ∃ d : Fin (mT + 1), Nat.iterate parent d.val (xbag v) = c_cut) → x1 v = x2 v) → V2D (Nat.iterate parent st.val c_cut) x1 i t = V2D (Nat.iterate parent st.val c_cut) x2 i t ∧ W2D (Nat.iterate parent st.val c_cut) x1 i t = W2D (Nat.iterate parent st.val c_cut) x2 i t) → ∃ (A B : Fin (Nat.choose (2 * (L * r_m)) (L * r_m)) → (Fin n → Bool) → F), (∀ k x1 x2, (∀ v : Fin n, (∃ d : Fin (mT + 1), Nat.iterate parent d.val (xbag v) = c_cut) → x1 v = x2 v) → A k x1 = A k x2) ∧ (∀ k x1 x2, (∀ v : Fin n, (¬ ∃ d : Fin (mT + 1), Nat.iterate parent d.val (xbag v) = c_cut) → x1 v = x2 v) → B k x1 = B k x2) ∧ ∀ x : Fin n → Bool, Matrix.det (MD x) = Finset.sum (Finset.univ : Finset (Fin (Nat.choose (2 * (L * r_m)) (L * r_m)))) (fun k ↦ A k x * B k x) := by
  classical
  intro F _ n mT L N r_m hmT parent c_cut hroot hdec hdepth xbag nodeOf MD U1D V2D W2D Z1D
    hdiag1 hdiag2 hUV hWZ hdep1 hdep2
  let inCut : Fin mT → Prop := fun v => ∃ d : Fin (mT + 1), Nat.iterate parent d.val v = c_cut
  let α := {i : Fin N // inCut (nodeOf i)}
  let β := {i : Fin N // ¬ inCut (nodeOf i)}
  let K := Fin L × Fin r_m
  let eN : Fin N ≃ α ⊕ β := (Equiv.sumCompl (fun i : Fin N => inCut (nodeOf i))).symm
  have hsplit : ∀ j : β, ∃ st : Fin L,
      (Nat.iterate parent st.val c_cut).val ≠ 0 ∧
      (∃ d : Fin (mT + 1), Nat.iterate parent d.val (nodeOf j.1) = parent (Nat.iterate parent st.val c_cut)) ∧
      (¬ ∃ d : Fin (mT + 1), Nat.iterate parent d.val (nodeOf j.1) = Nat.iterate parent st.val c_cut) :=
    fun j => exists_split_ancestor hmT parent c_cut hroot hdec hdepth (nodeOf j.1) j.2
  choose stOf hst_ne hst_par hst_not using hsplit
  let Ablk : (Fin n → Bool) → Matrix α α F := fun x i1 i2 => MD x i1.1 i2.1
  let Dblk : (Fin n → Bool) → Matrix β β F := fun x j1 j2 => MD x j1.1 j2.1
  let Ublk : (Fin n → Bool) → Matrix α K F :=
    fun x i p => U1D (Nat.iterate parent p.1.val c_cut) x i.1 p.2
  let Vblk : (Fin n → Bool) → Matrix β K F :=
    fun x j p => if stOf j = p.1 then V2D (Nat.iterate parent p.1.val c_cut) x j.1 p.2 else 0
  let Wblk : (Fin n → Bool) → Matrix β K F :=
    fun x j p => if stOf j = p.1 then W2D (Nat.iterate parent p.1.val c_cut) x j.1 p.2 else 0
  let Zblk : (Fin n → Bool) → Matrix α K F :=
    fun x i p => Z1D (Nat.iterate parent p.1.val c_cut) x i.1 p.2
  have hMD_eq : ∀ x, (MD x).reindex eN eN =
      Matrix.fromBlocks (Ablk x) (Ublk x * Matrix.transpose (Vblk x))
        (Wblk x * Matrix.transpose (Zblk x)) (Dblk x) := by
    intro x
    ext r c
    rcases r with i | j <;> rcases c with i2 | j2
    · rfl
    · simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₂,
        Ublk, Vblk]
      change MD x i.1 j2.1 = ∑ p : Fin L × Fin r_m,
        U1D (Nat.iterate parent p.1.val c_cut) x i.1 p.2 *
        (if stOf j2 = p.1 then V2D (Nat.iterate parent p.1.val c_cut) x j2.1 p.2 else 0)
      rw [Fintype.sum_prod_type]
      have hinner : ∀ st : Fin L,
          (∑ t : Fin r_m, U1D (Nat.iterate parent st.val c_cut) x i.1 t *
            (if stOf j2 = st then V2D (Nat.iterate parent st.val c_cut) x j2.1 t else 0)) =
          if st = stOf j2 then
            ∑ t : Fin r_m, U1D (Nat.iterate parent st.val c_cut) x i.1 t *
              V2D (Nat.iterate parent st.val c_cut) x j2.1 t
          else 0 := by
        intro st
        by_cases h : st = stOf j2
        · subst h; simp
        · have h' : stOf j2 ≠ st := Ne.symm h
          simp [h, h']
      simp_rw [hinner, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      have hi_u : ∃ d : Fin (mT + 1), Nat.iterate parent d.val (nodeOf i.1) =
          Nat.iterate parent (stOf j2).val c_cut :=
        reaches_trans hmT parent hroot hdec i.2
          (reaches_bound hmT parent hroot hdec rfl)
      exact hUV (Nat.iterate parent (stOf j2).val c_cut) x i.1 j2.1
        (hst_ne j2) hi_u (hst_par j2) (hst_not j2)
    · simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₁,
        Wblk, Zblk]
      change MD x j.1 i2.1 = ∑ p : Fin L × Fin r_m,
        (if stOf j = p.1 then W2D (Nat.iterate parent p.1.val c_cut) x j.1 p.2 else 0) *
        Z1D (Nat.iterate parent p.1.val c_cut) x i2.1 p.2
      rw [Fintype.sum_prod_type]
      have hinner : ∀ st : Fin L,
          (∑ t : Fin r_m,
            (if stOf j = st then W2D (Nat.iterate parent st.val c_cut) x j.1 t else 0) *
            Z1D (Nat.iterate parent st.val c_cut) x i2.1 t) =
          if st = stOf j then
            ∑ t : Fin r_m, W2D (Nat.iterate parent st.val c_cut) x j.1 t *
              Z1D (Nat.iterate parent st.val c_cut) x i2.1 t
          else 0 := by
        intro st
        by_cases h : st = stOf j
        · subst h; simp
        · have h' : stOf j ≠ st := Ne.symm h
          simp [h, h']
      simp_rw [hinner, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      have hi2_u : ∃ d : Fin (mT + 1), Nat.iterate parent d.val (nodeOf i2.1) =
          Nat.iterate parent (stOf j).val c_cut :=
        reaches_trans hmT parent hroot hdec i2.2
          (reaches_bound hmT parent hroot hdec rfl)
      exact hWZ (Nat.iterate parent (stOf j).val c_cut) x j.1 i2.1
        (hst_ne j) hi2_u (hst_par j) (hst_not j)
    · rfl
  let Hx : (Fin n → Bool) → Matrix ((α ⊕ K) ⊕ (β ⊕ K)) ((α ⊕ K) ⊕ (β ⊕ K)) F :=
    fun x => augMatrix (Ablk x) (Dblk x) (Ublk x) (Zblk x) (Vblk x) (Wblk x)
  have hHx_top : ∀ (i : α ⊕ K) (c : (α ⊕ K) ⊕ (β ⊕ K)) (x1 x2 : Fin n → Bool),
      (∀ v : Fin n, inCut (xbag v) → x1 v = x2 v) →
      Hx x1 (Sum.inl i) c = Hx x2 (Sum.inl i) c := by
    intro i c x1 x2 hx
    rcases i with a | p <;> rcases c with (a' | p') | (b' | p')
    · exact hdiag1 a.1 a'.1 x1 x2 a.2 a'.2 hx
    · simp [Hx, augMatrix, blockSwapEquiv, Matrix.reindex_apply]
    · simp [Hx, augMatrix, blockSwapEquiv, Matrix.reindex_apply]
    · exact (hdep1 p'.1 a.1 p'.2 x1 x2 a.2 hx).1
    · change -Zblk x1 a' p = -Zblk x2 a' p
      exact congrArg Neg.neg (hdep1 p.1 a'.1 p.2 x1 x2 a'.2 hx).2
    · simp [Hx, augMatrix, blockSwapEquiv, Matrix.reindex_apply]
    · simp [Hx, augMatrix, blockSwapEquiv, Matrix.reindex_apply]
    · simp [Hx, augMatrix, blockSwapEquiv, Matrix.reindex_apply]
  have hHx_bot : ∀ (j : β ⊕ K) (c : (α ⊕ K) ⊕ (β ⊕ K)) (x1 x2 : Fin n → Bool),
      (∀ v : Fin n, ¬ inCut (xbag v) → x1 v = x2 v) →
      Hx x1 (Sum.inr j) c = Hx x2 (Sum.inr j) c := by
    intro j c x1 x2 hx
    rcases j with b | p <;> rcases c with (a' | p') | (b' | p')
    · simp [Hx, augMatrix, blockSwapEquiv, Matrix.reindex_apply]
    · change Wblk x1 b p' = Wblk x2 b p'
      dsimp [Wblk]
      split_ifs
      · exact (hdep2 p'.1 b.1 p'.2 x1 x2 b.2 hx).2
      · rfl
    · exact hdiag2 b.1 b'.1 x1 x2 b.2 b'.2 hx
    · simp [Hx, augMatrix, blockSwapEquiv, Matrix.reindex_apply]
    · simp [Hx, augMatrix, blockSwapEquiv, Matrix.reindex_apply]
    · simp [Hx, augMatrix, blockSwapEquiv, Matrix.reindex_apply]
    · change -Vblk x1 b' p = -Vblk x2 b' p
      dsimp [Vblk]
      split_ifs
      · exact congrArg Neg.neg (hdep2 p.1 b'.1 p.2 x1 x2 b'.2 hx).1
      · rfl
    · simp [Hx, augMatrix, blockSwapEquiv, Matrix.reindex_apply]
  let Pset := Finset.powersetCard (Fintype.card K) (Finset.univ : Finset (K ⊕ K))
  have hPcard : Fintype.card {T : Finset (K ⊕ K) // T ∈ Pset} =
      Nat.choose (2 * (L * r_m)) (L * r_m) := by
    rw [Fintype.card_coe]
    dsimp [Pset]
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_sum]
    have hK : Fintype.card K = L * r_m := by
      simp [K]
    rw [hK, ← two_mul]
  let eIdx : {T : Finset (K ⊕ K) // T ∈ Pset} ≃ Fin (Nat.choose (2 * (L * r_m)) (L * r_m)) :=
    Fintype.equivFinOfCardEq hPcard
  let Afun : Fin (Nat.choose (2 * (L * r_m)) (L * r_m)) → (Fin n → Bool) → F :=
    fun k x =>
      let T := eIdx.symm k
      let hT : T.1.card = Fintype.card K := (Finset.mem_powersetCard.mp T.2).2
      let τ := canonTau (α := α) (β := β) T.1 hT
      Equiv.Perm.sign τ •
        ∑ ρ₁ : Equiv.Perm (α ⊕ K),
          Equiv.Perm.sign ρ₁ • ∏ i₁ : α ⊕ K, Hx x (Sum.inl i₁) (τ (Sum.inl (ρ₁ i₁)))
  let Bfun : Fin (Nat.choose (2 * (L * r_m)) (L * r_m)) → (Fin n → Bool) → F :=
    fun k x =>
      let T := eIdx.symm k
      let hT : T.1.card = Fintype.card K := (Finset.mem_powersetCard.mp T.2).2
      let τ := canonTau (α := α) (β := β) T.1 hT
      ∑ ρ₂ : Equiv.Perm (β ⊕ K),
        Equiv.Perm.sign ρ₂ • ∏ i₂ : β ⊕ K, Hx x (Sum.inr i₂) (τ (Sum.inr (ρ₂ i₂)))
  refine ⟨Afun, Bfun, ?_, ?_, ?_⟩
  · intro k x1 x2 hx
    dsimp [Afun]
    congr 1
    refine Finset.sum_congr rfl fun ρ₁ _ => ?_
    congr 1
    refine Finset.prod_congr rfl fun i₁ _ => ?_
    exact hHx_top i₁ _ x1 x2 hx
  · intro k x1 x2 hx
    dsimp [Bfun]
    refine Finset.sum_congr rfl fun ρ₂ _ => ?_
    congr 1
    refine Finset.prod_congr rfl fun i₂ _ => ?_
    exact hHx_bot i₂ _ x1 x2 hx
  · intro x
    calc Matrix.det (MD x)
        = Matrix.det ((MD x).reindex eN eN) := (Matrix.det_reindex_self eN (MD x)).symm
      _ = Matrix.det (Matrix.fromBlocks (Ablk x) (Ublk x * Matrix.transpose (Vblk x))
            (Wblk x * Matrix.transpose (Zblk x)) (Dblk x)) := by rw [hMD_eq x]
      _ = (Hx x).det := det_block_rank_elim (Ablk x) (Dblk x) (Ublk x) (Zblk x) (Vblk x) (Wblk x)
      _ = ∑ T : {T : Finset (K ⊕ K) // T ∈ Pset},
            (let hT : T.1.card = Fintype.card K := (Finset.mem_powersetCard.mp T.2).2
             let τ := canonTau (α := α) (β := β) T.1 hT
             (Equiv.Perm.sign τ •
                ∑ ρ₁ : Equiv.Perm (α ⊕ K),
                  Equiv.Perm.sign ρ₁ • ∏ i₁ : α ⊕ K, Hx x (Sum.inl i₁) (τ (Sum.inl (ρ₁ i₁)))) *
             (∑ ρ₂ : Equiv.Perm (β ⊕ K),
                Equiv.Perm.sign ρ₂ • ∏ i₂ : β ⊕ K, Hx x (Sum.inr i₂) (τ (Sum.inr (ρ₂ i₂))))) :=
          det_augMatrix_laplace (Hx x)
            (augMatrix_zero_top_beta (Ablk x) (Dblk x) (Ublk x) (Zblk x) (Vblk x) (Wblk x))
            (augMatrix_zero_bot_alpha (Ablk x) (Dblk x) (Ublk x) (Zblk x) (Vblk x) (Wblk x))
      _ = ∑ k : Fin (Nat.choose (2 * (L * r_m)) (L * r_m)), Afun k x * Bfun k x := by
          refine Fintype.sum_equiv eIdx _ _ fun T => ?_
          dsimp [Afun, Bfun]
          simp

#print axioms t_002479b0d099
