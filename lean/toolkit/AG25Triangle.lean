import Mathlib

/-!
# AG25Triangle: the triangle test on the AG(2,5) non-incidence table (KBL toolkit)

Read from the live pnp row e550d876f106 (60p, L2, owner lead-not-equal; ask "Derive the triangle
test. Every deleted point must occur on two completion lines."; og show 13:12 CET, council
pnp/2026-12-12-1311, run-1310). The row statement is proved unchanged as `row_e550d876f106`.
Same table as `AG25Cover.lean`; the line facts are checked with `decide +kernel`.

Columns are lines (30, in six parallel classes `j / 5`), rows are points (25). Three lines `P`
through `t`, three lines `D` off `t`, each in a class different from every line of `P`, and only
three points of `pts P` lost: then every lost point lies on exactly two lines of `D`.
Count: `|pts P| = 12`; each `D` line meets `pts P` in two points; three 2-sets with union 3 and
pairwise meets of at most one point meet pairwise in one and have empty triple meet.
Created with AI assistance.
-/

namespace KBL.AG25T

/-- Inclusion-exclusion for three finite sets. -/
theorem card_union3 {α : Type*} [DecidableEq α] (X Y Z : Finset α) :
    (X ∪ Y ∪ Z).card + (X ∩ Y).card + (X ∩ Z).card + (Y ∩ Z).card
      = X.card + Y.card + Z.card + (X ∩ Y ∩ Z).card := by
  have u1 := Finset.card_union_add_card_inter X Y
  have u2 := Finset.card_union_add_card_inter (X ∪ Y) Z
  rw [Finset.union_inter_distrib_right] at u2
  have u3 := Finset.card_union_add_card_inter (X ∩ Z) (Y ∩ Z)
  have e : (X ∩ Z) ∩ (Y ∩ Z) = X ∩ Y ∩ Z := by
    ext j; simp only [Finset.mem_inter]; tauto
  rw [e] at u3
  omega

/-- Points on line `j`. -/
def L (h : Fin 25 → Fin 30 → Bool) (j : Fin 30) : Finset (Fin 25) :=
  Finset.univ.filter (fun i => h i j = true)

theorem mem_L (h : Fin 25 → Fin 30 → Bool) (i : Fin 25) (j : Fin 30) :
    i ∈ L h j ↔ h i j = true := by simp [L]

/-- Points on none of the lines in `S`. -/
def ptsF (h : Fin 25 → Fin 30 → Bool) (S : Finset (Fin 30)) : Finset (Fin 25) :=
  Finset.univ.filter (fun i => ∀ j ∈ S, ¬ h i j = true)

/-- The triangle test over any table with the line facts of AG(2,5). -/
theorem triangle_test (h : Fin 25 → Fin 30 → Bool)
    (f1 : ∀ j : Fin 30, (L h j).card = 5)
    (f2 : ∀ j k : Fin 30, j.val / 5 ≠ k.val / 5 → (L h j ∩ L h k).card = 1)
    (f3 : ∀ j k : Fin 30, j ≠ k → (L h j ∩ L h k).card ≤ 1) :
    ∀ (P : Finset (Fin 30)) (t : Fin 25), P.card = 3 → (∀ j ∈ P, h t j = true) →
    ∀ (D : Finset (Fin 30)), D.card = 3 → (∀ j ∈ D, ¬ h t j = true) →
    (∀ j ∈ P, ∀ k ∈ D, j.val / 5 ≠ k.val / 5) → (ptsF h (P ∪ D)).card = 9 →
    ∀ i ∈ ptsF h P \ ptsF h (P ∪ D), (D.filter (fun j => h i j = true)).card = 2 := by
  intro P t hP hPt D hD hDt hcls h9 i hi
  obtain ⟨p1, p2, p3, h12, h13, h23, hPe⟩ := Finset.card_eq_three.mp hP
  obtain ⟨d1, d2, d3, e12, e13, e23, hDe⟩ := Finset.card_eq_three.mp hD
  subst hPe hDe
  have mem := mem_L h
  set U := L h p1 ∪ L h p2 ∪ L h p3 with hU
  set V := L h d1 ∪ L h d2 ∪ L h d3 with hV
  have hptsP : ptsF h {p1, p2, p3} = Finset.univ \ U := by
    ext x; simp [ptsF, hU, mem]
  have hun : ∀ A B : Finset (Fin 30), ptsF h (A ∪ B) = ptsF h A ∩ ptsF h B := by
    intro A B; ext x
    simp only [ptsF, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_inter,
      Finset.mem_union]
    constructor
    · intro H; exact ⟨fun j hj => H j (Or.inl hj), fun j hj => H j (Or.inr hj)⟩
    · rintro ⟨H1, H2⟩ j (hj | hj)
      exacts [H1 j hj, H2 j hj]
  have hptsD : ptsF h {d1, d2, d3} = Finset.univ \ V := by
    ext x; simp [ptsF, hV, mem]
  have hptsPD : ptsF h ({p1, p2, p3} ∪ {d1, d2, d3}) = (Finset.univ \ U) \ V := by
    rw [hun, hptsP, hptsD]; ext x
    simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_univ, true_and]
  -- t on the three P lines, off the three D lines
  have tp1 : t ∈ L h p1 := (mem _ _).mpr (hPt p1 (by simp))
  have tp2 : t ∈ L h p2 := (mem _ _).mpr (hPt p2 (by simp))
  have tp3 : t ∈ L h p3 := (mem _ _).mpr (hPt p3 (by simp))
  have td1 : t ∉ L h d1 := fun hx => hDt d1 (by simp) ((mem _ _).mp hx)
  have td2 : t ∉ L h d2 := fun hx => hDt d2 (by simp) ((mem _ _).mp hx)
  have td3 : t ∉ L h d3 := fun hx => hDt d3 (by simp) ((mem _ _).mp hx)
  -- two P lines meet only at t
  have onlyt : ∀ a b : Fin 30, a ≠ b → t ∈ L h a → t ∈ L h b → ∀ x ∈ L h a ∩ L h b, x = t :=
    fun a b hab ha hb x hx =>
      Finset.card_le_one.mp (f3 a b hab) x hx t (Finset.mem_inter.mpr ⟨ha, hb⟩)
  have c1 : ∀ a b : Fin 30, a ≠ b → t ∈ L h a → t ∈ L h b → (L h a ∩ L h b).card = 1 :=
    fun a b hab ha hb => le_antisymm (f3 a b hab)
      (Finset.card_pos.mpr ⟨t, Finset.mem_inter.mpr ⟨ha, hb⟩⟩)
  have c123 : (L h p1 ∩ L h p2 ∩ L h p3).card = 1 := by
    refine le_antisymm ?_ (Finset.card_pos.mpr ⟨t, by simp [tp1, tp2, tp3]⟩)
    exact le_trans (Finset.card_le_card Finset.inter_subset_left) (f3 p1 p2 h12)
  have hUc : U.card = 13 := by
    have := card_union3 (L h p1) (L h p2) (L h p3)
    rw [f1, f1, f1, c1 _ _ h12 tp1 tp2, c1 _ _ h13 tp1 tp3, c1 _ _ h23 tp2 tp3, c123, ← hU] at this
    omega
  have hQc : (Finset.univ \ U).card = 12 := by
    have h1 := Finset.card_sdiff_add_card_inter (Finset.univ : Finset (Fin 25)) U
    have h2 : (Finset.univ : Finset (Fin 25)) ∩ U = U := Finset.univ_inter U
    have h3 : (Finset.univ : Finset (Fin 25)).card = 25 := by simp
    rw [h2, h3] at h1
    omega
  -- each D line meets U in three points
  have hdU : ∀ d ∈ ({d1, d2, d3} : Finset (Fin 30)), t ∉ L h d → (L h d ∩ U).card = 3 := by
    intro d hd htd
    have hc : ∀ p ∈ ({p1, p2, p3} : Finset (Fin 30)), (L h d ∩ L h p).card = 1 :=
      fun p hp => f2 d p (fun e => hcls p hp d hd e.symm)
    have z : ∀ a b : Fin 30, a ≠ b → t ∈ L h a → t ∈ L h b →
        ((L h d ∩ L h a) ∩ (L h d ∩ L h b)).card = 0 := by
      intro a b hab ha hb
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro x hx
      simp only [Finset.mem_inter] at hx
      have := onlyt a b hab ha hb x (Finset.mem_inter.mpr ⟨hx.1.2, hx.2.2⟩)
      exact htd (this ▸ hx.1.1)
    have e : L h d ∩ U = (L h d ∩ L h p1) ∪ (L h d ∩ L h p2) ∪ (L h d ∩ L h p3) := by
      rw [hU, Finset.inter_union_distrib_left, Finset.inter_union_distrib_left]
    have := card_union3 (L h d ∩ L h p1) (L h d ∩ L h p2) (L h d ∩ L h p3)
    have t3 : ((L h d ∩ L h p1) ∩ (L h d ∩ L h p2) ∩ (L h d ∩ L h p3)).card = 0 := by
      have := z p1 p2 h12 tp1 tp2
      exact Nat.eq_zero_of_le_zero (this ▸ Finset.card_le_card Finset.inter_subset_left)
    rw [hc p1 (by simp), hc p2 (by simp), hc p3 (by simp), z p1 p2 h12 tp1 tp2,
      z p1 p3 h13 tp1 tp3, z p2 p3 h23 tp2 tp3, t3] at this
    rw [e]; omega
  have hX : ∀ d ∈ ({d1, d2, d3} : Finset (Fin 30)), t ∉ L h d → (L h d \ U).card = 2 := by
    intro d hd htd
    have := Finset.card_sdiff_add_card_inter (L h d) U
    rw [hdU d hd htd, f1] at this
    omega
  have x1 := hX d1 (by simp) td1
  have x2 := hX d2 (by simp) td2
  have x3 := hX d3 (by simp) td3
  set X1 := L h d1 \ U
  set X2 := L h d2 \ U
  set X3 := L h d3 \ U
  have hW : (X1 ∪ X2 ∪ X3).card = 3 := by
    have := Finset.card_sdiff_add_card_inter (Finset.univ \ U) V
    have e : (Finset.univ \ U) ∩ V = X1 ∪ X2 ∪ X3 := by
      ext x
      simp only [X1, X2, X3, hV, Finset.mem_inter, Finset.mem_sdiff, Finset.mem_univ, true_and,
        Finset.mem_union]
      constructor
      · rintro ⟨hu, (a | a) | a⟩
        exacts [Or.inl (Or.inl ⟨a, hu⟩), Or.inl (Or.inr ⟨a, hu⟩), Or.inr ⟨a, hu⟩]
      · rintro ((⟨a, hu⟩ | ⟨a, hu⟩) | ⟨a, hu⟩)
        exacts [⟨hu, Or.inl (Or.inl a)⟩, ⟨hu, Or.inl (Or.inr a)⟩, ⟨hu, Or.inr a⟩]
    rw [← hptsPD, h9, hQc, e] at this
    omega
  have p12 : (X1 ∩ X2).card ≤ 1 := le_trans (Finset.card_le_card
    (Finset.inter_subset_inter Finset.sdiff_subset Finset.sdiff_subset)) (f3 d1 d2 e12)
  have p13 : (X1 ∩ X3).card ≤ 1 := le_trans (Finset.card_le_card
    (Finset.inter_subset_inter Finset.sdiff_subset Finset.sdiff_subset)) (f3 d1 d3 e13)
  have p23 : (X2 ∩ X3).card ≤ 1 := le_trans (Finset.card_le_card
    (Finset.inter_subset_inter Finset.sdiff_subset Finset.sdiff_subset)) (f3 d2 d3 e23)
  have p123 : (X1 ∩ X2 ∩ X3).card ≤ (X1 ∩ X2).card :=
    Finset.card_le_card Finset.inter_subset_left
  have ie := card_union3 X1 X2 X3
  have s123 : (X1 ∩ X2 ∩ X3).card = 0 := by omega
  have u12 := Finset.card_union_add_card_inter X1 X2
  have u13 := Finset.card_union_add_card_inter X1 X3
  have u23 := Finset.card_union_add_card_inter X2 X3
  -- the point i
  have hi' : i ∈ (Finset.univ \ U) \ ((Finset.univ \ U) \ V) := by
    rw [← hptsPD, ← hptsP]; exact hi
  have hiU : i ∉ U := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hi').1).2
  have hiV : i ∈ V := by
    have h2 := (Finset.mem_sdiff.mp hi').2
    by_contra hn
    exact h2 (Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hi').1, hn⟩)
  have mX : ∀ d, i ∈ L h d → i ∈ L h d \ U := fun d hd => Finset.mem_sdiff.mpr ⟨hd, hiU⟩
  -- a point in exactly one X_a would push the union above 3
  have one : ∀ (A B C : Finset (Fin 25)), (A ∪ B ∪ C).card = 3 → (B ∪ C).card ≥ 3 → i ∉ B → i ∉ C →
      (insert i (B ∪ C)).card ≤ (A ∪ B ∪ C).card → False := by
    intro A B C hABC hBC hB hC hle
    rw [Finset.card_insert_of_notMem (by simp [hB, hC])] at hle
    omega
  have sub : ∀ (A B C : Finset (Fin 25)), i ∈ A → insert i (B ∪ C) ⊆ A ∪ B ∪ C := by
    intro A B C hA x hx
    simp only [Finset.mem_insert, Finset.mem_union] at hx ⊢
    rcases hx with rfl | hx | hx
    · exact Or.inl (Or.inl hA)
    · exact Or.inl (Or.inr hx)
    · exact Or.inr hx
  have hf : ∀ j, h i j = true ↔ i ∈ L h j := fun j => (mem i j).symm
  rw [Finset.filter_insert, Finset.filter_insert, Finset.filter_singleton]
  by_cases a1 : i ∈ L h d1 <;> by_cases a2 : i ∈ L h d2 <;> by_cases a3 : i ∈ L h d3
  · exfalso
    have : i ∈ X1 ∩ X2 ∩ X3 := by simp [X1, X2, X3, a1, a2, a3, hiU]
    rw [Finset.card_eq_zero] at s123; simp [s123] at this
  · simp [hf, a1, a2, a3, e12]
  · simp [hf, a1, a2, a3, e13]
  · exfalso
    have hle := Finset.card_le_card (sub X1 X2 X3 (mX d1 a1))
    exact one X1 X2 X3 hW (by omega) (fun hx => a2 (Finset.mem_sdiff.mp hx).1)
      (fun hx => a3 (Finset.mem_sdiff.mp hx).1) hle
  · simp [hf, a1, a2, a3, e23]
  · exfalso
    have hle := Finset.card_le_card (sub X2 X1 X3 (mX d2 a2))
    have e : X2 ∪ X1 ∪ X3 = X1 ∪ X2 ∪ X3 := by rw [Finset.union_comm X2 X1]
    rw [e] at hle
    exact one X2 X1 X3 (by rw [e]; exact hW) (by omega) (fun hx => a1 (Finset.mem_sdiff.mp hx).1)
      (fun hx => a3 (Finset.mem_sdiff.mp hx).1) (by rw [e]; exact hle)
  · exfalso
    have hle := Finset.card_le_card (sub X3 X1 X2 (mX d3 a3))
    have e : X3 ∪ X1 ∪ X2 = X1 ∪ X2 ∪ X3 := by
      rw [Finset.union_comm X3 X1, Finset.union_assoc, Finset.union_comm X3 X2, ← Finset.union_assoc]
    rw [e] at hle
    exact one X3 X1 X2 (by rw [e]; exact hW) (by omega) (fun hx => a1 (Finset.mem_sdiff.mp hx).1)
      (fun hx => a2 (Finset.mem_sdiff.mp hx).1) (by rw [e]; exact hle)
  · exfalso
    have : i ∈ V := hiV
    simp [hV, a1, a2, a3] at this

/-- The row e550d876f106, statement copied unchanged. -/
theorem row_e550d876f106 :
    let M : List ℕ := [34636833, 35719234, 37884036, 42213640, 50872848, 69345793, 71581730, 76022852, 83921032, 68227344, 138938625, 142643714, 151068708, 135413832, 136578192, 276906113, 285345026, 269748740, 271061032, 272670800, 553914433, 538452098, 539017476, 541132296, 545392688]
    let hit := fun (i : Fin 25) (j : Fin 30) => (M.getD i.val 0).testBit j.val = true
    let pts := fun (S : Finset (Fin 30)) => Finset.univ.filter (fun i => ∀ j ∈ S, ¬ hit i j)
    ∀ (P : Finset (Fin 30)) (t : Fin 25), P.card = 3 → (∀ j ∈ P, hit t j) → ∀ (D : Finset (Fin 30)), D.card = 3 → (∀ j ∈ D, ¬ hit t j) → (∀ j ∈ P, ∀ k ∈ D, j.val / 5 ≠ k.val / 5) → (pts (P ∪ D)).card = 9 → let lost := pts P \ pts (P ∪ D)
    ∀ i ∈ lost, (D.filter (fun j => hit i j)).card = 2 := by
  intro M
  exact triangle_test (fun i j => (M.getD i.val 0).testBit j.val)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)

end KBL.AG25T

#print axioms KBL.AG25T.row_e550d876f106
