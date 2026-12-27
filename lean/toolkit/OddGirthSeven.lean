import Mathlib

/-!
# KBL Toolkit Brick 2na: Odd-Girth-7 Dichotomy on 7 Vertices

Proves the structural dichotomy for 7-vertex graphs without triangles or 5-cycles
(hub row `c4f2c31fde37`, 60p L2 t0, parent `ad4fb82e78d6`):
every `G : SimpleGraph (Fin 7)` with no 3-clique and no 5-cycle is either
2-colorable (bipartite) or isomorphic to the 7-cycle `C_7`.

Proof architecture (purely structural, no brute force):
1. `two_colorable_of_no_odd_closed_walk`: if `G` has no odd closed walk,
   walk-length parity from a chosen root per connected component gives a 2-coloring.
2. `min_odd_closed_walk_inj`: a minimum-length odd closed walk `w` of length `L`
   has distinct vertices `w.getVert 0, ..., w.getVert (L - 1)` (any repetition
   splits `w` into two shorter closed walks, one of odd length).
3. Since `L` is odd and `3 ≤ L ≤ 7`, `L ∈ {3, 5, 7}`. Lengths 3 and 5 contradict
   triangle-freeness and 5-cycle-freeness.
4. Length 7 yields a bijection `e : Fin 7 ≃ Fin 7` embedding `C_7` into `G`; any
   chord of `C_7` has cyclic step 2 or 5 (triangle) or 3 or 4 (5-cycle), so
   `e.symm : Equiv.Perm (Fin 7)` is a graph isomorphism `G ≃g C_7`.
-/

namespace KBL.OddGirthSeven

/-- The 7-cycle graph on `Fin 7`. -/
def cyc7 : SimpleGraph (Fin 7) :=
  SimpleGraph.fromRel (fun i j : Fin 7 ↦ j = i + 1)

/-- If `G` has no odd closed walk, then `G` is 2-colorable. -/
theorem two_colorable_of_no_odd_closed_walk {V : Type*} (G : SimpleGraph V)
    (hno : ∀ (u : V) (w : G.Walk u u), w.length % 2 = 0) :
    ∃ f : V → Bool, ∀ a b, G.Adj a b → f a ≠ f b := by
  classical
  let root : V → V := fun v => Quot.out (G.connectedComponentMk v)
  have hreach : ∀ v, G.Reachable (root v) v := fun v => by
    have : G.connectedComponentMk (root v) = G.connectedComponentMk v :=
      Quot.out_eq (G.connectedComponentMk v)
    exact SimpleGraph.ConnectedComponent.exact this
  let f : V → Bool := fun v => decide (∃ w : G.Walk (root v) v, w.length % 2 = 1)
  refine ⟨f, fun a b hab => ?_⟩
  have hcomp : root a = root b := by
    have : G.connectedComponentMk a = G.connectedComponentMk b :=
      SimpleGraph.ConnectedComponent.sound hab.reachable
    simp [root, this]
  obtain ⟨wa⟩ := hreach a
  obtain ⟨wb⟩ := hreach b
  rw [← hcomp] at wb
  have hclosed := hno (root a) (wa.append (SimpleGraph.Walk.cons hab wb.reverse))
  have hlen : (wa.append (SimpleGraph.Walk.cons hab wb.reverse)).length =
      wa.length + 1 + wb.length := by
    simp [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_reverse]
    omega
  rw [hlen] at hclosed
  have hpar : ∀ v (w1 w2 : G.Walk (root a) v), w1.length % 2 = w2.length % 2 := by
    intro v w1 w2
    have h0 := hno (root a) (w1.append w2.reverse)
    simp [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_reverse] at h0
    omega
  have hfa : f a = decide (wa.length % 2 = 1) := by
    simp only [f]
    congr 1
    exact propext ⟨fun ⟨w, hw⟩ => by rw [← hpar a w wa]; exact hw, fun h => ⟨wa, h⟩⟩
  have hfb : f b = decide (wb.length % 2 = 1) := by
    simp only [f]
    rw [← hcomp]
    congr 1
    exact propext ⟨fun ⟨w, hw⟩ => by rw [← hpar b w wb]; exact hw, fun h => ⟨wb, h⟩⟩
  rw [hfa, hfb]
  intro heq
  have hiff : wa.length % 2 = 1 ↔ wb.length % 2 = 1 := by
    simpa [decide_eq_decide] using heq
  omega

/-- Split a walk at index `k ≤ w.length` preserving `getVert` on the suffix. -/
private theorem walk_split_at {V : Type*} {G : SimpleGraph V} {u v : V}
    (w : G.Walk u v) (k : ℕ) (hk : k ≤ w.length) :
    ∃ (w1 : G.Walk u (w.getVert k)) (w2 : G.Walk (w.getVert k) v),
      w1.length = k ∧ w2.length = w.length - k ∧
      ∀ m, w2.getVert m = w.getVert (k + m) := by
  induction w generalizing k with
  | nil =>
    cases k with
    | zero => exact ⟨.nil, .nil, rfl, rfl, fun m => by simp⟩
    | succ k => simp at hk
  | @cons a b c hab p ih =>
    cases k with
    | zero =>
      exact ⟨.nil, .cons hab p, rfl, (Nat.sub_zero _).symm, fun m => congrArg (SimpleGraph.Walk.cons hab p).getVert (Nat.zero_add m).symm⟩
    | succ k =>
      simp only [SimpleGraph.Walk.length_cons, Nat.add_le_add_iff_right] at hk
      obtain ⟨w1, w2, h1, h2, hget⟩ := ih k hk
      refine ⟨.cons hab w1, w2, ?_, ?_, ?_⟩
      · simp [h1]
      · simp [h2]
      · intro m
        have hkm : k + 1 + m = (k + m) + 1 := by omega
        rw [hkm]
        exact hget m

/-- Helper: in a minimum-length odd closed walk, `i < j < L` implies `getVert i ≠ getVert j`. -/
private theorem min_odd_closed_walk_ne_of_lt {V : Type*} {G : SimpleGraph V} {u : V}
    (w : G.Walk u u) (hodd : w.length % 2 = 1)
    (hmin : ∀ (x : V) (w' : G.Walk x x), w'.length % 2 = 1 → w.length ≤ w'.length)
    {i j : ℕ} (hlt : i < j) (hj : j < w.length) (hij : w.getVert i = w.getVert j) : False := by
  obtain ⟨w1, w23, hlen1, hlen23, hget23⟩ := walk_split_at w i (by omega)
  have hj_sub : j - i ≤ w23.length := by omega
  obtain ⟨w2, w3, hlen2, hlen3, _⟩ := walk_split_at w23 (j - i) hj_sub
  have hvert : w23.getVert (j - i) = w.getVert i := by
    rw [hget23 (j - i)]
    have : i + (j - i) = j := by omega
    rw [this, hij]
  let w2_closed : G.Walk (w.getVert i) (w.getVert i) := w2.copy rfl hvert
  let w13_closed : G.Walk u u := w1.append (w3.copy hvert rfl)
  have hlen_w2 : w2_closed.length = j - i := by
    simp [w2_closed, hlen2]
  have hlen_w13 : w13_closed.length = i + (w.length - j) := by
    simp only [w13_closed, SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_copy, hlen1, hlen3]
    omega
  by_cases hp : w2_closed.length % 2 = 1
  · have := hmin (w.getVert i) w2_closed hp
    omega
  · have hp2 : w13_closed.length % 2 = 1 := by omega
    have := hmin u w13_closed hp2
    omega

/-- A minimum-length odd closed walk has all vertices `getVert 0, ..., getVert (L - 1)` distinct. -/
theorem min_odd_closed_walk_inj {V : Type*} {G : SimpleGraph V} {u : V}
    (w : G.Walk u u) (hodd : w.length % 2 = 1)
    (hmin : ∀ (x : V) (w' : G.Walk x x), w'.length % 2 = 1 → w.length ≤ w'.length) :
    Function.Injective (fun i : Fin w.length => w.getVert i.val) := by
  intro i j hij
  by_contra hne
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
  · exact min_odd_closed_walk_ne_of_lt w hodd hmin hlt j.isLt hij
  · exact min_odd_closed_walk_ne_of_lt w hodd hmin hlt i.isLt hij.symm

/-- Helper: extracting a 3-clique from three pairwise adjacent distinct vertices. -/
private theorem not_triangle {V : Type*} {G : SimpleGraph V} (htri : G.CliqueFree 3)
    {a b c : V} (hab : G.Adj a b) (hbc : G.Adj b c) (hac : G.Adj a c) : False := by
  classical
  have hne_ab : a ≠ b := hab.ne
  have hne_bc : b ≠ c := hbc.ne
  have hne_ac : a ≠ c := hac.ne
  have hcl : G.IsNClique 3 {a, b, c} := by
    refine ⟨?_, ?_⟩
    · intro x hx y hy hxy
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
      · exact (hxy rfl).elim
      · exact hab
      · exact hac
      · exact hab.symm
      · exact (hxy rfl).elim
      · exact hbc
      · exact hac.symm
      · exact hbc.symm
      · exact (hxy rfl).elim
    · rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · exact Finset.notMem_singleton.mpr hne_bc
      · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨hne_ab, hne_ac⟩
  exact htri {a, b, c} hcl

-- Small decidable arithmetic facts on Fin 7
private theorem fin7_add1_add1 : ∀ i : Fin 7, i + 1 + 1 = i + 2 := by decide
private theorem fin7_sub_eq_1 : ∀ i j : Fin 7, j - i = 1 → j = i + 1 := by decide
private theorem fin7_sub_eq_2 : ∀ i j : Fin 7, j - i = 2 → j = i + 2 := by decide
private theorem fin7_sub_eq_3 : ∀ i j : Fin 7, j - i = 3 → j = i + 3 := by decide
private theorem fin7_sub_eq_4 : ∀ i j : Fin 7, j - i = 4 → i = j + 3 := by decide
private theorem fin7_sub_eq_5 : ∀ i j : Fin 7, j - i = 5 → i = j + 2 := by decide
private theorem fin7_sub_eq_6 : ∀ i j : Fin 7, j - i = 6 → i = j + 1 := by decide
private theorem fin7_ne_add1 : ∀ i : Fin 7, i ≠ i + 1 := by decide
private theorem fin7_c5_step (i : Fin 7) :
    (i + 3 + 1 = i + 4) ∧ (i + 4 + 1 = i + 5) ∧ (i + 5 + 1 = i + 6) ∧ (i + 6 + 1 = i) := by
  revert i; decide
private theorem fin7_c5_inj (i : Fin 7) :
    Function.Injective (fun k : Fin 5 =>
      match k with
      | ⟨0, _⟩ => i
      | ⟨1, _⟩ => i + 3
      | ⟨2, _⟩ => i + 4
      | ⟨3, _⟩ => i + 5
      | ⟨4, _⟩ => i + 6) := by
  revert i; decide

/-- Any chord of a 7-cycle in a triangle-free and 5-cycle-free graph is impossible,
so a bijective embedding of `C_7` into `G` is a graph isomorphism. -/
theorem iso_cyc7_of_cycle7 {G : SimpleGraph (Fin 7)}
    (htri : G.CliqueFree 3)
    (hc5 : ¬ ∃ v : Fin 5 → Fin 7, Function.Injective v ∧ ∀ i : Fin 5, G.Adj (v i) (v (i + 1)))
    (e : Fin 7 ≃ Fin 7)
    (hadj : ∀ i : Fin 7, G.Adj (e i) (e (i + 1))) :
    ∃ σ : Equiv.Perm (Fin 7), ∀ a b, G.Adj a b ↔ cyc7.Adj (σ a) (σ b) := by
  refine ⟨e.symm, fun a b => ?_⟩
  constructor
  · intro hab
    set i := e.symm a
    set j := e.symm b
    have hij_adj : G.Adj (e i) (e j) := by simpa [i, j] using hab
    have hne : i ≠ j := fun h => hij_adj.ne (congrArg e h)
    have hd : j - i = 1 ∨ j - i = 6 := by
      have h0 : j - i ≠ 0 := sub_ne_zero.mpr hne.symm
      have h2 : j - i ≠ 2 := by
        intro h
        have hj : j = i + 2 := fin7_sub_eq_2 i j h
        rw [hj] at hij_adj
        have h12 : G.Adj (e (i + 1)) (e (i + 2)) := by
          rw [← fin7_add1_add1 i]; exact hadj (i + 1)
        exact not_triangle htri (hadj i) h12 hij_adj
      have h5 : j - i ≠ 5 := by
        intro h
        have hi : i = j + 2 := fin7_sub_eq_5 i j h
        rw [hi] at hij_adj
        have h12 : G.Adj (e (j + 1)) (e (j + 2)) := by
          rw [← fin7_add1_add1 j]; exact hadj (j + 1)
        exact not_triangle htri (hadj j) h12 hij_adj.symm
      have h3 : j - i ≠ 3 := by
        intro h
        have hj : j = i + 3 := fin7_sub_eq_3 i j h
        rw [hj] at hij_adj
        apply hc5
        let f5 : Fin 5 → Fin 7 := fun k =>
          match k with
          | ⟨0, _⟩ => i
          | ⟨1, _⟩ => i + 3
          | ⟨2, _⟩ => i + 4
          | ⟨3, _⟩ => i + 5
          | ⟨4, _⟩ => i + 6
        have ⟨hs1, hs2, hs3, hs4⟩ := fin7_c5_step i
        refine ⟨fun k => e (f5 k), ?_, fun k => ?_⟩
        · exact e.injective.comp (fin7_c5_inj i)
        fin_cases k
        · exact hij_adj
        · change G.Adj (e (i + 3)) (e (i + 4)); rw [← hs1]; exact hadj (i + 3)
        · change G.Adj (e (i + 4)) (e (i + 5)); rw [← hs2]; exact hadj (i + 4)
        · change G.Adj (e (i + 5)) (e (i + 6)); rw [← hs3]; exact hadj (i + 5)
        · change G.Adj (e (i + 6)) (e i); simpa [hs4] using hadj (i + 6)
      have h4 : j - i ≠ 4 := by
        intro h
        have hi : i = j + 3 := fin7_sub_eq_4 i j h
        rw [hi] at hij_adj
        apply hc5
        let f5 : Fin 5 → Fin 7 := fun k =>
          match k with
          | ⟨0, _⟩ => j
          | ⟨1, _⟩ => j + 3
          | ⟨2, _⟩ => j + 4
          | ⟨3, _⟩ => j + 5
          | ⟨4, _⟩ => j + 6
        have ⟨hs1, hs2, hs3, hs4⟩ := fin7_c5_step j
        refine ⟨fun k => e (f5 k), ?_, fun k => ?_⟩
        · exact e.injective.comp (fin7_c5_inj j)
        fin_cases k
        · exact hij_adj.symm
        · change G.Adj (e (j + 3)) (e (j + 4)); rw [← hs1]; exact hadj (j + 3)
        · change G.Adj (e (j + 4)) (e (j + 5)); rw [← hs2]; exact hadj (j + 4)
        · change G.Adj (e (j + 5)) (e (j + 6)); rw [← hs3]; exact hadj (j + 5)
        · change G.Adj (e (j + 6)) (e j); simpa [hs4] using hadj (j + 6)
      generalize j - i = d at h0 h2 h3 h4 h5 ⊢
      fin_cases d <;> simp_all
    refine ⟨hne, ?_⟩
    rcases hd with h1 | h6
    · left; exact fin7_sub_eq_1 i j h1
    · right; exact fin7_sub_eq_6 i j h6
  · intro hcyc
    rcases hcyc with ⟨_, hrel | hrel⟩
    · have h := hadj (e.symm a)
      rw [← hrel, e.apply_symm_apply, e.apply_symm_apply] at h
      exact h
    · have h := hadj (e.symm b)
      rw [← hrel, e.apply_symm_apply, e.apply_symm_apply] at h
      exact h.symm

/-- Main structural dichotomy on `Fin 7`. -/
theorem dichotomy (G : SimpleGraph (Fin 7))
    (htri : G.CliqueFree 3)
    (hc5 : ¬ ∃ v : Fin 5 → Fin 7, Function.Injective v ∧ ∀ i : Fin 5, G.Adj (v i) (v (i + 1))) :
    (∃ f : Fin 7 → Bool, ∀ a b, G.Adj a b → f a ≠ f b) ∨
    ∃ σ : Equiv.Perm (Fin 7), ∀ a b, G.Adj a b ↔ cyc7.Adj (σ a) (σ b) := by
  classical
  by_cases hodd : ∃ L, ∃ (u : Fin 7) (w : G.Walk u u), w.length = L ∧ L % 2 = 1
  · right
    let L := Nat.find hodd
    have hL_spec : ∃ (u : Fin 7) (w : G.Walk u u), w.length = L ∧ L % 2 = 1 := Nat.find_spec hodd
    obtain ⟨u, w, hlen, hLodd⟩ := hL_spec
    have hmin : ∀ (x : Fin 7) (w' : G.Walk x x), w'.length % 2 = 1 → w.length ≤ w'.length := by
      intro x w' hw'
      rw [hlen]
      exact Nat.find_min' hodd ⟨x, w', rfl, hw'⟩
    have hinj := min_odd_closed_walk_inj w (by rw [hlen]; exact hLodd) hmin
    have hle7 : w.length ≤ 7 := by
      have := Fintype.card_le_of_injective _ hinj
      simpa using this
    have hne1 : w.length ≠ 1 := by
      intro h1
      have hadj0 : G.Adj (w.getVert 0) (w.getVert 1) := w.adj_getVert_succ (by omega)
      have hget0 : w.getVert 0 = u := w.getVert_zero
      have hget1 : w.getVert 1 = u := (congrArg w.getVert h1.symm).trans w.getVert_length
      exact hadj0.ne (hget0.trans hget1.symm)
    have hne3 : w.length ≠ 3 := by
      intro h3
      have h01 : G.Adj (w.getVert 0) (w.getVert 1) := w.adj_getVert_succ (by omega)
      have h12 : G.Adj (w.getVert 1) (w.getVert 2) := w.adj_getVert_succ (by omega)
      have h23 : G.Adj (w.getVert 2) (w.getVert 3) := w.adj_getVert_succ (by omega)
      have h30 : w.getVert 3 = w.getVert 0 :=
        ((congrArg w.getVert h3.symm).trans w.getVert_length).trans w.getVert_zero.symm
      rw [h30] at h23
      exact not_triangle htri h01 h12 h23.symm
    have hne5 : w.length ≠ 5 := by
      intro h5
      apply hc5
      let v : Fin 5 → Fin 7 := fun i => w.getVert i.val
      refine ⟨v, ?_, ?_⟩
      · intro i j hij
        have := hinj (a₁ := ⟨i.val, by omega⟩) (a₂ := ⟨j.val, by omega⟩) hij
        exact Fin.ext (by simpa using congrArg Fin.val this)
      · intro i
        have h50 : w.getVert 5 = w.getVert 0 :=
          ((congrArg w.getVert h5.symm).trans w.getVert_length).trans w.getVert_zero.symm
        fin_cases i
        · exact w.adj_getVert_succ (by omega)
        · exact w.adj_getVert_succ (by omega)
        · exact w.adj_getVert_succ (by omega)
        · exact w.adj_getVert_succ (by omega)
        · change G.Adj (w.getVert 4) (w.getVert 0)
          rw [← h50]
          exact w.adj_getVert_succ (by omega)
    have h7 : w.length = 7 := by omega
    let f7 : Fin 7 → Fin 7 := fun i => w.getVert i.val
    have hf7_inj : Function.Injective f7 := by
      intro i j hij
      have := hinj (a₁ := ⟨i.val, by omega⟩) (a₂ := ⟨j.val, by omega⟩) hij
      exact Fin.ext (by simpa using congrArg Fin.val this)
    let e : Fin 7 ≃ Fin 7 := Equiv.ofBijective f7 (Finite.injective_iff_bijective.mp hf7_inj)
    have hadj : ∀ i : Fin 7, G.Adj (e i) (e (i + 1)) := by
      intro i
      change G.Adj (w.getVert i.val) (w.getVert (i + 1).val)
      have h70 : w.getVert 7 = w.getVert 0 :=
        ((congrArg w.getVert h7.symm).trans w.getVert_length).trans w.getVert_zero.symm
      fin_cases i
      · exact w.adj_getVert_succ (by omega)
      · exact w.adj_getVert_succ (by omega)
      · exact w.adj_getVert_succ (by omega)
      · exact w.adj_getVert_succ (by omega)
      · exact w.adj_getVert_succ (by omega)
      · exact w.adj_getVert_succ (by omega)
      · change G.Adj (w.getVert 6) (w.getVert 0)
        rw [← h70]
        exact w.adj_getVert_succ (by omega)
    exact iso_cyc7_of_cycle7 htri hc5 e hadj
  · left
    apply two_colorable_of_no_odd_closed_walk
    intro u w
    by_contra hne
    have hwodd : w.length % 2 = 1 := by omega
    exact hodd ⟨w.length, u, w, rfl, hwodd⟩

/-- Exact hub statement for row `c4f2c31fde37`. -/
theorem hub_c4f2c31fde37 :
    let _E : List (Fin 7 × Fin 7) := (List.finRange 7).flatMap (fun a ↦ ((List.finRange 7).filter (fun b ↦ decide (a.val + 1 ≤ b.val))).map (fun b ↦ (a, b)))
    let _tri : (Fin 7 → Fin 7 → Bool) → Bool := fun x ↦ decide (∃ a b c : Fin 7, a.val + 1 ≤ b.val ∧ b.val + 1 ≤ c.val ∧ x a b = true ∧ x b c = true ∧ x a c = true)
    let ed : (Fin 7 → Fin 7 → Bool) → Fin 7 → Fin 7 → Bool := fun x a b ↦ if a.val ≤ b.val then x a b else x b a
    let _c5 : (Fin 7 → Fin 7 → Bool) → Bool := fun x ↦ decide (∃ v : Fin 5 → Fin 7, Function.Injective v ∧ ∀ i : Fin 5, ed x (v i) (v (i + 1)) = true)
    let cyc : SimpleGraph (Fin 7) := SimpleGraph.fromRel (fun i j : Fin 7 ↦ j = i + 1)
    ∀ G : SimpleGraph (Fin 7), G.CliqueFree 3 → (¬ ∃ v : Fin 5 → Fin 7, Function.Injective v ∧ ∀ i : Fin 5, G.Adj (v i) (v (i + 1))) → (∃ f : Fin 7 → Bool, ∀ a b, G.Adj a b → f a ≠ f b) ∨ ∃ σ : Equiv.Perm (Fin 7), ∀ a b, G.Adj a b ↔ cyc.Adj (σ a) (σ b) := by
  intro _ _ _ _ _ G htri hc5
  exact dichotomy G htri hc5

/-- Break test 1: dropping triangle-freeness breaks the dichotomy (a single triangle on `{0, 1, 2}`
is neither 2-colorable nor isomorphic to `C_7`). -/
theorem break_allow_triangle :
    ∃ G : SimpleGraph (Fin 7),
      ¬ (∃ f : Fin 7 → Bool, ∀ a b, G.Adj a b → f a ≠ f b) ∧
      ¬ (∃ σ : Equiv.Perm (Fin 7), ∀ a b, G.Adj a b ↔ cyc7.Adj (σ a) (σ b)) := by
  let G : SimpleGraph (Fin 7) := SimpleGraph.fromRel (fun a b : Fin 7 =>
    (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 0))
  refine ⟨G, ?_, ?_⟩
  · rintro ⟨f, hf⟩
    have h01 : G.Adj 0 1 := ⟨by decide, Or.inl (Or.inl ⟨rfl, rfl⟩)⟩
    have h12 : G.Adj 1 2 := ⟨by decide, Or.inl (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩
    have h20 : G.Adj 2 0 := ⟨by decide, Or.inl (Or.inr (Or.inr ⟨rfl, rfl⟩))⟩
    have c01 := hf 0 1 h01
    have c12 := hf 1 2 h12
    have c20 := hf 2 0 h20
    cases h0 : f 0 <;> cases h1 : f 1 <;> cases h2 : f 2 <;> simp_all
  · rintro ⟨σ, hσ⟩
    have hadj_cyc : cyc7.Adj (σ 3) (σ 3 + 1) := ⟨fin7_ne_add1 (σ 3), Or.inl rfl⟩
    have hadj_G : G.Adj 3 (σ.symm (σ 3 + 1)) := (hσ 3 (σ.symm (σ 3 + 1))).mpr (by simpa using hadj_cyc)
    rcases hadj_G with ⟨_, hrel | hrel⟩
    · rcases hrel with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> exact absurd h (by decide)
    · rcases hrel with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> exact absurd h (by decide)

/-- Break test 2: dropping 5-cycle-freeness breaks the dichotomy (a 5-cycle on `{0,1,2,3,4}`
is triangle-free, yet neither 2-colorable nor isomorphic to `C_7`). -/
theorem break_allow_c5 :
    ∃ G : SimpleGraph (Fin 7),
      G.CliqueFree 3 ∧
      ¬ (∃ f : Fin 7 → Bool, ∀ a b, G.Adj a b → f a ≠ f b) ∧
      ¬ (∃ σ : Equiv.Perm (Fin 7), ∀ a b, G.Adj a b ↔ cyc7.Adj (σ a) (σ b)) := by
  let G : SimpleGraph (Fin 7) := SimpleGraph.fromRel (fun a b : Fin 7 =>
    (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 3) ∨ (a = 3 ∧ b = 4) ∨ (a = 4 ∧ b = 0))
  refine ⟨G, ?_, ?_, ?_⟩
  · intro s ⟨hcl, hcard⟩
    obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hcard
    have ha : G.Adj a b := hcl (by simp) (by simp) hab
    have hb : G.Adj b c := hcl (by simp) (by simp) hbc
    have hc : G.Adj a c := hcl (by simp) (by simp) hac
    fin_cases a <;> fin_cases b <;> fin_cases c <;> simp [G, SimpleGraph.fromRel] at ha hb hc
  · rintro ⟨f, hf⟩
    have h01 : G.Adj 0 1 := ⟨by decide, Or.inl (Or.inl ⟨rfl, rfl⟩)⟩
    have h12 : G.Adj 1 2 := ⟨by decide, Or.inl (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩
    have h23 : G.Adj 2 3 := ⟨by decide, Or.inl (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))⟩
    have h34 : G.Adj 3 4 := ⟨by decide, Or.inl (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))⟩
    have h40 : G.Adj 4 0 := ⟨by decide, Or.inl (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))))⟩
    have c01 := hf 0 1 h01; have c12 := hf 1 2 h12; have c23 := hf 2 3 h23
    have c34 := hf 3 4 h34; have c40 := hf 4 0 h40
    cases h0 : f 0 <;> cases h1 : f 1 <;> cases h2 : f 2 <;> cases h3 : f 3 <;> cases h4 : f 4 <;> simp_all
  · rintro ⟨σ, hσ⟩
    have hadj_cyc : cyc7.Adj (σ 5) (σ 5 + 1) := ⟨fin7_ne_add1 (σ 5), Or.inl rfl⟩
    have hadj_G : G.Adj 5 (σ.symm (σ 5 + 1)) := (hσ 5 (σ.symm (σ 5 + 1))).mpr (by simpa using hadj_cyc)
    rcases hadj_G with ⟨_, hrel | hrel⟩
    · rcases hrel with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> exact absurd h (by decide)
    · rcases hrel with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> exact absurd h (by decide)

end KBL.OddGirthSeven
