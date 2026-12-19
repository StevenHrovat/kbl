import Mathlib

/-!
DMP / PDL IM Frame (daab9e6a7238 — P_8-Free Bipartite Trace Unified 4x4 Matrix Titan, Clique Hitting Set <= 512):
- COUNT: Row type R, finite column type C ([Fintype C]), incidence E : R -> C -> Prop,
  row-set family F = {S(r) : r in R} subset Finset (Finset C), probability weights w : C -> R
  and q : F -> R, sample size m = 512, threshold k = 40, Sauer-Shelah degree d = 3.
- WHY-LINKS:
  (1) Deduplication: since C is finite, F = {S(r) | r : R} is a Finset (Finset C) that is pairwise
      intersecting and forbids the 4x4 P_8 submatrix. If F is empty then T = emptyset suffices.
  (2) Fractional hitting set (tau* <= 9): by geometric Hahn-Banach separation between the compact
      convex image of the column simplex L '' Delta and the closed convex orthant Q = {v | v >= 1/9},
      if no w in Delta hits every S in F with weight >= 1/9 then there is a probability distribution
      q on F such that every column c has sum_{S ni c} q S < 1/9. Drawing (S1, S2, S3, S4) i.i.d.
      from q and picking c1 in S1, c2 in S1 cap S2, c3 in S2 cap S3, c4 in S3 cap S4, the union
      bound over the 9 bad incidences gives total bad weight < 9 * (1/9) = 1, yielding a good
      4-tuple that realizes the forbidden 4x4 submatrix — contradiction.
  (3) Sauer-Shelah (d = 3): forbidding the 4x4 submatrix implies no 4-element subset of C is
      shattered by F (a shattered 4-set realizes {c1,c2}, {c2,c3}, {c3,c4}, {c4}). By induction
      on |A|, |{S cap A | S in F}| <= sum_{i=0}^3 choose(|A|, i).
  (4) Haussler-Welzl epsilon-net via coordinate-wise swap symmetrization (m = 512, k = 40):
      Suppose no T of size <= 512 hits all S in F. Draw x, y : Fin m -> C i.i.d. from w.
      For each x, some S_x in F misses all x_i; since E[|y cap S_x|] = m * w(S_x) >= 512/9,
      Chebyshev gives P_y(|y cap S_x| >= 40) >= 1/2, so P_{x,y}(bad x y) >= 1/2.
      On the other hand, swapping (x_i, y_i) according to uniform sigma : Fin m -> Bool
      preserves the product distribution W(x)*W(y). For fixed (x, y) with U = im(x) cup im(y)
      (|U| <= 1024), at most sum_{i=0}^3 choose(1024, i) = 178957825 traces X = S cap U exist,
      and each trace with >= 40 hits fixes >= 40 bits of sigma, so at most 2^(m - 40) swaps work.
      Hence 2^512 * (1/2) <= 178957825 * 2^(512 - 40), i.e. 2^39 <= 178957825 — contradiction.
- TICKS: Finset induction + Hahn-Banach separation + finite product Fubini + swap involution.
- BREAK: Checked edge cases: R empty (T = emptyset); C empty with R nonempty (impossible since
  Adj r r requires some a : C); S(r) repeated across distinct r (deduplicated into F);
  |U| < 1024 (monotonicity of binomial sum). No edge case breaks.
- Brick name: BipartiteP8HittingSet (kbl/lean/toolkit/BipartiteP8HittingSet.lean).
- Source: OpenGoat pnp task daab9e6a7238.
-/

open Finset BigOperators

namespace BipartiteP8

section SauerShelah

def Shatters {C : Type*} [DecidableEq C] (F : Finset (Finset C)) (B : Finset C) : Prop :=
  ∀ T ⊆ B, ∃ S ∈ F, S ∩ B = T

private lemma sauer_shelah_aux {C : Type*} [DecidableEq C] :
    ∀ (A : Finset C) (d : ℕ) (F : Finset (Finset C)),
      (∀ B ⊆ A, B.card = d + 1 → ¬ Shatters F B) →
      (F.image (fun S => S ∩ A)).card ≤ ∑ i ∈ Finset.range (d + 1), A.card.choose i := by
  intro A
  induction A using Finset.induction_on with
  | empty =>
    intro d F _
    have hsub : F.image (fun S => S ∩ ∅) ⊆ {∅} := by
      intro X hX
      obtain ⟨S, _, rfl⟩ := Finset.mem_image.mp hX
      simp
    calc (F.image (fun S => S ∩ ∅)).card
        ≤ ({∅} : Finset (Finset C)).card := Finset.card_le_card hsub
      _ = 1 := by simp
      _ ≤ ∑ i ∈ Finset.range (d + 1), (0 : ℕ).choose i := by
          rw [Finset.sum_range_succ']
          simp
  | @insert a A ha ih =>
    intro d F hno
    set T := F.image (fun S => S ∩ insert a A) with hT_def
    set T₀ := F.image (fun S => S ∩ A) with hT0_def
    set T₁ := (T.filter (fun X => a ∈ X ∧ X.erase a ∈ T)).image (fun X => X.erase a) with hT1_def
    have hsplit : T.card ≤ T₀.card + T₁.card := by
      have hcard_eq : T.card = (T.filter (fun X => a ∉ X)).card + (T.filter (fun X => a ∈ X)).card := by
        rw [add_comm, Finset.card_filter_add_card_filter_not]
      have hcard_in : (T.filter (fun X => a ∈ X)).card =
          (T.filter (fun X => a ∈ X ∧ X.erase a ∈ T)).card +
          (T.filter (fun X => a ∈ X ∧ X.erase a ∉ T)).card := by
        have h1 : T.filter (fun X => a ∈ X ∧ X.erase a ∈ T) =
            (T.filter (fun X => a ∈ X)).filter (fun X => X.erase a ∈ T) := by
          ext X; simp [and_assoc]
        have h2 : T.filter (fun X => a ∈ X ∧ X.erase a ∉ T) =
            (T.filter (fun X => a ∈ X)).filter (fun X => ¬ (X.erase a ∈ T)) := by
          ext X; simp [and_assoc]
        rw [h1, h2, Finset.card_filter_add_card_filter_not]
      have hT_erase_mem : ∀ X ∈ T, X.erase a ∈ T₀ := by
        intro X hX
        obtain ⟨S, hSF, rfl⟩ := Finset.mem_image.mp hX
        refine Finset.mem_image.mpr ⟨S, hSF, ?_⟩
        ext c
        by_cases hca : c = a
        · subst hca; simp [ha]
        · simp [hca]
      have hA_card : (T.filter (fun X => a ∉ X)).card +
          (T.filter (fun X => a ∈ X ∧ X.erase a ∉ T)).card ≤ T₀.card := by
        let S_no := T.filter (fun X => a ∉ X)
        let S_only := (T.filter (fun X => a ∈ X ∧ X.erase a ∉ T)).image (fun X => X.erase a)
        have hdisj : Disjoint S_no S_only := by
          rw [Finset.disjoint_left]
          intro Y hY1 hY2
          obtain ⟨hYT, _⟩ := Finset.mem_filter.mp hY1
          obtain ⟨X, hX, rfl⟩ := Finset.mem_image.mp hY2
          exact (Finset.mem_filter.mp hX).2.2 hYT
        have hsub1 : S_no ⊆ T₀ := by
          intro X hX
          obtain ⟨hXT, haX⟩ := Finset.mem_filter.mp hX
          have heq : X.erase a = X := Finset.erase_eq_of_notMem haX
          rw [← heq]
          exact hT_erase_mem X hXT
        have hsub2 : S_only ⊆ T₀ := by
          intro Y hY
          obtain ⟨X, hX, rfl⟩ := Finset.mem_image.mp hY
          exact hT_erase_mem X (Finset.mem_filter.mp hX).1
        have hinj_only : S_only.card = (T.filter (fun X => a ∈ X ∧ X.erase a ∉ T)).card := by
          apply Finset.card_image_of_injOn
          intro X₁ hX₁ X₂ hX₂ heq
          dsimp only at heq
          have ha1 := (Finset.mem_filter.mp hX₁).2.1
          have ha2 := (Finset.mem_filter.mp hX₂).2.1
          rw [← Finset.insert_erase ha1, ← Finset.insert_erase ha2, heq]
        calc S_no.card + (T.filter (fun X => a ∈ X ∧ X.erase a ∉ T)).card
            = S_no.card + S_only.card := by rw [hinj_only]
          _ = (S_no ∪ S_only).card := (Finset.card_union_of_disjoint hdisj).symm
          _ ≤ T₀.card := Finset.card_le_card (Finset.union_subset hsub1 hsub2)
      have hB_card : (T.filter (fun X => a ∈ X ∧ X.erase a ∈ T)).card = T₁.card := by
        symm
        apply Finset.card_image_of_injOn
        intro X₁ hX₁ X₂ hX₂ heq
        dsimp only at heq
        have ha1 := (Finset.mem_filter.mp hX₁).2.1
        have ha2 := (Finset.mem_filter.mp hX₂).2.1
        rw [← Finset.insert_erase ha1, ← Finset.insert_erase ha2, heq]
      omega
    have hT0_bound : T₀.card ≤ ∑ i ∈ Finset.range (d + 1), A.card.choose i := by
      apply ih d F
      intro B hBA hBcard
      exact hno B (hBA.trans (Finset.subset_insert a A)) hBcard
    cases d with
    | zero =>
      have hT1_empty : T₁ = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro Y hY
        obtain ⟨X, hX, rfl⟩ := Finset.mem_image.mp hY
        obtain ⟨hXT, haX, hXeT⟩ := Finset.mem_filter.mp hX
        apply hno {a} (by simp) (by simp)
        intro U hU
        rcases Finset.subset_singleton_iff.mp hU with rfl | rfl
        · obtain ⟨S, hSF, hS⟩ := Finset.mem_image.mp hXeT
          refine ⟨S, hSF, ?_⟩
          have haS : a ∉ S := by
            intro haS
            have : a ∈ S ∩ insert a A := Finset.mem_inter.mpr ⟨haS, Finset.mem_insert_self a A⟩
            rw [hS] at this
            exact Finset.notMem_erase a X this
          ext c
          simp only [Finset.mem_inter, Finset.mem_singleton, Finset.notMem_empty, iff_false, not_and]
          rintro hcS rfl
          exact haS hcS
        · obtain ⟨S, hSF, hS⟩ := Finset.mem_image.mp hXT
          refine ⟨S, hSF, ?_⟩
          have haS : a ∈ S := (Finset.mem_inter.mp (hS ▸ haX)).1
          ext c
          simp only [Finset.mem_inter, Finset.mem_singleton]
          exact ⟨fun h => h.2, fun h => ⟨h.symm ▸ haS, h⟩⟩
      simp only [hT1_empty, Finset.card_empty, add_zero] at hsplit
      simp only [zero_add, Finset.sum_range_one, Nat.choose_zero_right] at hT0_bound ⊢
      omega
    | succ d' =>
      have hT1_sub : ∀ Y ∈ T₁, Y ⊆ A := by
        intro Y hY
        obtain ⟨X, hX, rfl⟩ := Finset.mem_image.mp hY
        obtain ⟨S, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hX).1
        intro c hc
        have h1 := Finset.mem_erase.mp hc
        have h2 := Finset.mem_inter.mp h1.2
        rcases Finset.mem_insert.mp h2.2 with rfl | hcA
        · exact (h1.1 rfl).elim
        · exact hcA
      have hT1_eq : T₁.image (fun S => S ∩ A) = T₁ := by
        ext Y
        simp only [Finset.mem_image]
        constructor
        · rintro ⟨Z, hZ, rfl⟩
          rwa [Finset.inter_eq_left.mpr (hT1_sub Z hZ)]
        · intro hY
          exact ⟨Y, hY, Finset.inter_eq_left.mpr (hT1_sub Y hY)⟩
      have hT1_bound : T₁.card ≤ ∑ i ∈ Finset.range (d' + 1), A.card.choose i := by
        rw [← hT1_eq]
        apply ih d' T₁
        intro B hBA hBcard hshat
        have haB : a ∉ B := fun h => ha (hBA h)
        apply hno (insert a B) (Finset.insert_subset_insert a hBA) (by rw [Finset.card_insert_of_notMem haB, hBcard])
        intro U hU
        by_cases haU : a ∈ U
        · obtain ⟨Y, hYT₁, hYB⟩ := hshat (U.erase a) (by
            intro c hc
            have h1 := Finset.mem_erase.mp hc
            rcases Finset.mem_insert.mp (hU h1.2) with rfl | hcB
            · exact (h1.1 rfl).elim
            · exact hcB)
          obtain ⟨X, hX, rfl⟩ := Finset.mem_image.mp hYT₁
          obtain ⟨hXT, haX, _⟩ := Finset.mem_filter.mp hX
          obtain ⟨S, hSF, hS⟩ := Finset.mem_image.mp hXT
          refine ⟨S, hSF, ?_⟩
          ext c
          by_cases hca : c = a
          · subst hca
            have haS : c ∈ S := (Finset.mem_inter.mp (hS ▸ haX)).1
            simp [haS, haU]
          · have h1 : c ∈ S ∩ insert a B ↔ c ∈ (S ∩ insert a A).erase a ∩ B := by
              simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_erase, hca, false_or, ne_eq,
                not_false_eq_true, true_and]
              exact ⟨fun ⟨hcS, hcB⟩ => ⟨⟨hcS, hBA hcB⟩, hcB⟩, fun ⟨⟨hcS, _⟩, hcB⟩ => ⟨hcS, hcB⟩⟩
            rw [h1, hS, hYB]
            simp [hca]
        · obtain ⟨Y, hYT₁, hYB⟩ := hshat U (by
            intro c hc
            rcases Finset.mem_insert.mp (hU hc) with rfl | hcB
            · exact (haU hc).elim
            · exact hcB)
          obtain ⟨X, hX, rfl⟩ := Finset.mem_image.mp hYT₁
          obtain ⟨_, _, hXeT⟩ := Finset.mem_filter.mp hX
          obtain ⟨S, hSF, hS⟩ := Finset.mem_image.mp hXeT
          refine ⟨S, hSF, ?_⟩
          ext c
          by_cases hca : c = a
          · subst hca
            have haS : c ∉ S := by
              intro haS
              have : c ∈ S ∩ insert c A := Finset.mem_inter.mpr ⟨haS, Finset.mem_insert_self c A⟩
              rw [hS] at this
              exact Finset.notMem_erase c X this
            simp [haS, haU]
          · have h1 : c ∈ S ∩ insert a B ↔ c ∈ (S ∩ insert a A) ∩ B := by
              simp only [Finset.mem_inter, Finset.mem_insert, hca, false_or]
              exact ⟨fun ⟨hcS, hcB⟩ => ⟨⟨hcS, hBA hcB⟩, hcB⟩, fun ⟨⟨hcS, _⟩, hcB⟩ => ⟨hcS, hcB⟩⟩
            rw [h1, hS, hYB]
      have hpascal :
          (∑ i ∈ Finset.range (d' + 1 + 1), A.card.choose i) +
          (∑ i ∈ Finset.range (d' + 1), A.card.choose i) =
          ∑ i ∈ Finset.range (d' + 1 + 1), (insert a A).card.choose i := by
        rw [Finset.card_insert_of_notMem ha]
        rw [Finset.sum_range_succ' (fun i => A.card.choose i) (d' + 1)]
        rw [Finset.sum_range_succ' (fun i => (A.card + 1).choose i) (d' + 1)]
        simp only [Nat.choose_zero_right]
        rw [add_right_comm, ← Finset.sum_add_distrib]
        congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [add_comm, Nat.choose_succ_succ]
      omega

end SauerShelah

section FractionalHitting

private lemma exists_good_weight {C : Type*} [Fintype C] [DecidableEq C]
    (F : Finset (Finset C)) (hFne : F.Nonempty)
    (hinter : ∀ S ∈ F, ∀ T ∈ F, (S ∩ T).Nonempty)
    (hforb : ¬ ∃ (S₁ S₂ S₃ S₄ : Finset C), S₁ ∈ F ∧ S₂ ∈ F ∧ S₃ ∈ F ∧ S₄ ∈ F ∧
      ∃ (c₁ c₂ c₃ c₄ : C),
        c₁ ∈ S₁ ∧ c₁ ∉ S₂ ∧ c₁ ∉ S₃ ∧ c₁ ∉ S₄ ∧
        c₂ ∈ S₁ ∧ c₂ ∈ S₂ ∧ c₂ ∉ S₃ ∧ c₂ ∉ S₄ ∧
        c₃ ∉ S₁ ∧ c₃ ∈ S₂ ∧ c₃ ∈ S₃ ∧ c₃ ∉ S₄ ∧
        c₄ ∉ S₁ ∧ c₄ ∉ S₂ ∧ c₄ ∈ S₃ ∧ c₄ ∈ S₄) :
    ∃ w : C → ℝ, (∀ c, 0 ≤ w c) ∧ (∑ c : C, w c = 1) ∧ ∀ S ∈ F, (1 / 9 : ℝ) ≤ ∑ c ∈ S, w c := by
  classical
  have hdual : ∀ q : {S // S ∈ F} → ℝ, (∀ S, 0 ≤ q S) → (∑ S, q S = 1) →
      ∃ c : C, (1 / 9 : ℝ) ≤ ∑ S : {S // S ∈ F}, if c ∈ S.val then q S else 0 := by
    intro q hq_nn hq_sum
    by_contra hlt
    push Not at hlt
    have hc1_ex : ∀ S : {S // S ∈ F}, ∃ c : C, c ∈ S.val := fun S => by
      obtain ⟨c, hc⟩ := hinter S.val S.prop S.val S.prop
      exact ⟨c, (Finset.mem_inter.mp hc).1⟩
    choose c1 hc1 using hc1_ex
    have hg_ex : ∀ S T : {S // S ∈ F}, ∃ c : C, c ∈ S.val ∧ c ∈ T.val := fun S T => by
      obtain ⟨c, hc⟩ := hinter S.val S.prop T.val T.prop
      exact ⟨c, Finset.mem_inter.mp hc⟩
    choose g hg1 hg2 using hg_ex
    have hbad_all : ∀ S1 S2 S3 S4 : {S // S ∈ F},
        (c1 S1 ∈ S2.val) ∨ (c1 S1 ∈ S3.val) ∨ (c1 S1 ∈ S4.val) ∨
        (g S1 S2 ∈ S3.val) ∨ (g S1 S2 ∈ S4.val) ∨
        (g S2 S3 ∈ S1.val) ∨ (g S2 S3 ∈ S4.val) ∨
        (g S3 S4 ∈ S1.val) ∨ (g S3 S4 ∈ S2.val) := by
      intro S1 S2 S3 S4
      by_contra h
      push Not at h
      rcases h with ⟨h12, h13, h14, h23, h24, h31, h34, h41, h42⟩
      exact hforb ⟨S1.val, S2.val, S3.val, S4.val, S1.prop, S2.prop, S3.prop, S4.prop,
        c1 S1, g S1 S2, g S2 S3, g S3 S4,
        hc1 S1, h12, h13, h14,
        hg1 S1 S2, hg2 S1 S2, h23, h24,
        h31, hg1 S2 S3, hg2 S2 S3, h34,
        h41, h42, hg1 S3 S4, hg2 S3 S4⟩
    let ind (P : Prop) : ℝ := if P then 1 else 0
    have hind_sum : ∀ S1 S2 S3 S4 : {S // S ∈ F},
        (1 : ℝ) ≤ ind (c1 S1 ∈ S2.val) + ind (c1 S1 ∈ S3.val) + ind (c1 S1 ∈ S4.val) +
          ind (g S1 S2 ∈ S3.val) + ind (g S1 S2 ∈ S4.val) +
          ind (g S2 S3 ∈ S1.val) + ind (g S2 S3 ∈ S4.val) +
          ind (g S3 S4 ∈ S1.val) + ind (g S3 S4 ∈ S2.val) := by
      intro S1 S2 S3 S4
      have hnn : ∀ P, (0 : ℝ) ≤ ind P := fun P => by dsimp [ind]; split_ifs <;> norm_num
      have hone : ∀ {P}, P → ind P = 1 := fun h => by simp [ind, h]
      have h0 := hnn (c1 S1 ∈ S2.val)
      have h1 := hnn (c1 S1 ∈ S3.val)
      have h2 := hnn (c1 S1 ∈ S4.val)
      have h3 := hnn (g S1 S2 ∈ S3.val)
      have h4 := hnn (g S1 S2 ∈ S4.val)
      have h5 := hnn (g S2 S3 ∈ S1.val)
      have h6 := hnn (g S2 S3 ∈ S4.val)
      have h7 := hnn (g S3 S4 ∈ S1.val)
      have h8 := hnn (g S3 S4 ∈ S2.val)
      rcases hbad_all S1 S2 S3 S4 with h | h | h | h | h | h | h | h | h <;>
        linarith [hone h]
    have hmu : ∀ c : C, (∑ S : {S // S ∈ F}, q S * ind (c ∈ S.val)) < 1 / 9 := by
      intro c
      have heq : (∑ S : {S // S ∈ F}, q S * ind (c ∈ S.val)) =
          ∑ S : {S // S ∈ F}, if c ∈ S.val then q S else 0 := by
        refine Finset.sum_congr rfl fun S _ => ?_
        dsimp [ind]; split_ifs <;> ring
      rw [heq]; exact hlt c
    have hq_pos_ex : ∃ S0 : {S // S ∈ F}, 0 < q S0 := by
      by_contra hall
      push Not at hall
      have hzero : ∑ S : {S // S ∈ F}, q S = 0 :=
        Finset.sum_eq_zero fun S _ => le_antisymm (hall S) (hq_nn S)
      linarith
    have hwt_lt : ∀ (f : {S // S ∈ F} → {S // S ∈ F} → {S // S ∈ F} → C),
        (∑ S1, ∑ S2, ∑ S3, ∑ S4, q S1 * q S2 * q S3 * q S4 * ind (f S1 S2 S3 ∈ S4.val)) < 1 / 9 := by
      intro f
      have hstep : ∀ S1 S2 S3,
          (∑ S4, q S1 * q S2 * q S3 * q S4 * ind (f S1 S2 S3 ∈ S4.val)) ≤
          q S1 * q S2 * q S3 * (∑ S4, q S4 * ind (f S1 S2 S3 ∈ S4.val)) := by
        intro S1 S2 S3
        rw [Finset.mul_sum]
        refine le_of_eq (Finset.sum_congr rfl fun S4 _ => by ring)
      have hstrict : ∑ S1, ∑ S2, ∑ S3, q S1 * q S2 * q S3 * (∑ S4, q S4 * ind (f S1 S2 S3 ∈ S4.val)) <
          ∑ S1, ∑ S2, ∑ S3, q S1 * q S2 * q S3 * (1 / 9 : ℝ) := by
        obtain ⟨S0, hS0⟩ := hq_pos_ex
        refine Finset.sum_lt_sum ?_ ⟨S0, Finset.mem_univ _, ?_⟩
        · intro S1 _
          refine Finset.sum_le_sum fun S2 _ => Finset.sum_le_sum fun S3 _ => ?_
          exact mul_le_mul_of_nonneg_left (le_of_lt (hmu _))
            (mul_nonneg (mul_nonneg (hq_nn S1) (hq_nn S2)) (hq_nn S3))
        · refine Finset.sum_lt_sum ?_ ⟨S0, Finset.mem_univ _, ?_⟩
          · intro S2 _
            refine Finset.sum_le_sum fun S3 _ => ?_
            exact mul_le_mul_of_nonneg_left (le_of_lt (hmu _))
              (mul_nonneg (mul_nonneg (hq_nn S0) (hq_nn S2)) (hq_nn S3))
          · refine Finset.sum_lt_sum ?_ ⟨S0, Finset.mem_univ _, ?_⟩
            · intro S3 _
              exact mul_le_mul_of_nonneg_left (le_of_lt (hmu _))
                (mul_nonneg (mul_nonneg (hq_nn S0) (hq_nn S0)) (hq_nn S3))
            · exact mul_lt_mul_of_pos_left (hmu _) (mul_pos (mul_pos hS0 hS0) hS0)
      have htot : (∑ S1, ∑ S2, ∑ S3, q S1 * q S2 * q S3 * (1 / 9 : ℝ)) = 1 / 9 := by
        have : ∀ S1 S2, (∑ S3, q S1 * q S2 * q S3 * (1 / 9 : ℝ)) = q S1 * q S2 * (1 / 9) := fun S1 S2 => by
          calc (∑ S3, q S1 * q S2 * q S3 * (1 / 9 : ℝ))
              = ∑ S3, (q S1 * q S2 * (1 / 9)) * q S3 := Finset.sum_congr rfl fun S3 _ => by ring
            _ = (q S1 * q S2 * (1 / 9)) * ∑ S3, q S3 := (Finset.mul_sum _ _ _).symm
            _ = q S1 * q S2 * (1 / 9) := by rw [hq_sum, mul_one]
        simp_rw [this]
        have h2 : ∀ S1, (∑ S2, q S1 * q S2 * (1 / 9 : ℝ)) = q S1 * (1 / 9) := fun S1 => by
          calc (∑ S2, q S1 * q S2 * (1 / 9 : ℝ))
              = ∑ S2, (q S1 * (1 / 9)) * q S2 := Finset.sum_congr rfl fun S2 _ => by ring
            _ = (q S1 * (1 / 9)) * ∑ S2, q S2 := (Finset.mul_sum _ _ _).symm
            _ = q S1 * (1 / 9) := by rw [hq_sum, mul_one]
        simp_rw [h2, ← Finset.sum_mul, hq_sum, one_mul]
      calc (∑ S1, ∑ S2, ∑ S3, ∑ S4, q S1 * q S2 * q S3 * q S4 * ind (f S1 S2 S3 ∈ S4.val))
          ≤ ∑ S1, ∑ S2, ∑ S3, q S1 * q S2 * q S3 * (∑ S4, q S4 * ind (f S1 S2 S3 ∈ S4.val)) :=
            Finset.sum_le_sum fun S1 _ => Finset.sum_le_sum fun S2 _ => Finset.sum_le_sum fun S3 _ => hstep S1 S2 S3
        _ < ∑ S1, ∑ S2, ∑ S3, q S1 * q S2 * q S3 * (1 / 9 : ℝ) := hstrict
        _ = 1 / 9 := htot
    have h12 : (∑ S1, ∑ S2, ∑ S3, ∑ S4, q S1 * q S2 * q S3 * q S4 * ind (c1 S1 ∈ S2.val)) < 1 / 9 := by
      have heq : (∑ S1, ∑ S2, ∑ S3, ∑ S4, q S1 * q S2 * q S3 * q S4 * ind (c1 S1 ∈ S2.val)) =
          ∑ S1, ∑ S3, ∑ S4, ∑ S2, q S1 * q S3 * q S4 * q S2 * ind (c1 S1 ∈ S2.val) := by
        refine Finset.sum_congr rfl fun S1 _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun S3 _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun S4 _ => Finset.sum_congr rfl fun S2 _ => by ring
      rw [heq]; exact hwt_lt (fun S1 _ _ => c1 S1)
    have h13 : (∑ S1, ∑ S2, ∑ S3, ∑ S4, q S1 * q S2 * q S3 * q S4 * ind (c1 S1 ∈ S3.val)) < 1 / 9 := by
      have heq : (∑ S1, ∑ S2, ∑ S3, ∑ S4, q S1 * q S2 * q S3 * q S4 * ind (c1 S1 ∈ S3.val)) =
          ∑ S1, ∑ S2, ∑ S4, ∑ S3, q S1 * q S2 * q S4 * q S3 * ind (c1 S1 ∈ S3.val) := by
        refine Finset.sum_congr rfl fun S1 _ => Finset.sum_congr rfl fun S2 _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun S4 _ => Finset.sum_congr rfl fun S3 _ => by ring
      rw [heq]; exact hwt_lt (fun S1 _ _ => c1 S1)
    have h14 : (∑ S1, ∑ S2, ∑ S3, ∑ S4, q S1 * q S2 * q S3 * q S4 * ind (c1 S1 ∈ S4.val)) < 1 / 9 :=
      hwt_lt (fun S1 _ _ => c1 S1)
    have h23 : (∑ S1, ∑ S2, ∑ S3, ∑ S4, q S1 * q S2 * q S3 * q S4 * ind (g S1 S2 ∈ S3.val)) < 1 / 9 := by
      have heq : (∑ S1, ∑ S2, ∑ S3, ∑ S4, q S1 * q S2 * q S3 * q S4 * ind (g S1 S2 ∈ S3.val)) =
          ∑ S1, ∑ S2, ∑ S4, ∑ S3, q S1 * q S2 * q S4 * q S3 * ind (g S1 S2 ∈ S3.val) := by
        refine Finset.sum_congr rfl fun S1 _ => Finset.sum_congr rfl fun S2 _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun S4 _ => Finset.sum_congr rfl fun S3 _ => by ring
      rw [heq]; exact hwt_lt (fun S1 S2 _ => g S1 S2)
    have h24 : (∑ S1, ∑ S2, ∑ S3, ∑ S4, q S1 * q S2 * q S3 * q S4 * ind (g S1 S2 ∈ S4.val)) < 1 / 9 :=
      hwt_lt (fun S1 S2 _ => g S1 S2)
    have h31 : (∑ S1, ∑ S2, ∑ S3, ∑ S4, q S1 * q S2 * q S3 * q S4 * ind (g S2 S3 ∈ S1.val)) < 1 / 9 := by
      have heq : (∑ S1, ∑ S2, ∑ S3, ∑ S4, q S1 * q S2 * q S3 * q S4 * ind (g S2 S3 ∈ S1.val)) =
          ∑ S2, ∑ S3, ∑ S4, ∑ S1, q S2 * q S3 * q S4 * q S1 * ind (g S2 S3 ∈ S1.val) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun S2 _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun S3 _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun S4 _ => Finset.sum_congr rfl fun S1 _ => by ring
      rw [heq]; exact hwt_lt (fun S2 S3 _ => g S2 S3)
    have h34 : (∑ S1, ∑ S2, ∑ S3, ∑ S4, q S1 * q S2 * q S3 * q S4 * ind (g S2 S3 ∈ S4.val)) < 1 / 9 :=
      hwt_lt (fun _ S2 S3 => g S2 S3)
    have h41 : (∑ S1, ∑ S2, ∑ S3, ∑ S4, q S1 * q S2 * q S3 * q S4 * ind (g S3 S4 ∈ S1.val)) < 1 / 9 := by
      have heq : (∑ S1, ∑ S2, ∑ S3, ∑ S4, q S1 * q S2 * q S3 * q S4 * ind (g S3 S4 ∈ S1.val)) =
          ∑ S2, ∑ S3, ∑ S4, ∑ S1, q S2 * q S3 * q S4 * q S1 * ind (g S3 S4 ∈ S1.val) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun S2 _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun S3 _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun S4 _ => Finset.sum_congr rfl fun S1 _ => by ring
      rw [heq]; exact hwt_lt (fun _ S3 S4 => g S3 S4)
    have h42 : (∑ S1, ∑ S2, ∑ S3, ∑ S4, q S1 * q S2 * q S3 * q S4 * ind (g S3 S4 ∈ S2.val)) < 1 / 9 := by
      have heq : (∑ S1, ∑ S2, ∑ S3, ∑ S4, q S1 * q S2 * q S3 * q S4 * ind (g S3 S4 ∈ S2.val)) =
          ∑ S1, ∑ S3, ∑ S4, ∑ S2, q S1 * q S3 * q S4 * q S2 * ind (g S3 S4 ∈ S2.val) := by
        refine Finset.sum_congr rfl fun S1 _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun S3 _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun S4 _ => Finset.sum_congr rfl fun S2 _ => by ring
      rw [heq]; exact hwt_lt (fun _ S3 S4 => g S3 S4)
    have h1 : (1 : ℝ) = ∑ S1, ∑ S2, ∑ S3, ∑ S4, q S1 * q S2 * q S3 * q S4 * 1 := by
      simp_rw [mul_one, ← Finset.mul_sum, hq_sum, mul_one]
      simp_rw [← Finset.mul_sum, hq_sum, mul_one]
      simp_rw [← Finset.mul_sum, hq_sum, mul_one]
      exact hq_sum.symm
    have hle : (∑ S1, ∑ S2, ∑ S3, ∑ S4, q S1 * q S2 * q S3 * q S4 * 1) ≤
        (∑ S1, ∑ S2, ∑ S3, ∑ S4, q S1 * q S2 * q S3 * q S4 * ind (c1 S1 ∈ S2.val)) +
        (∑ S1, ∑ S2, ∑ S3, ∑ S4, q S1 * q S2 * q S3 * q S4 * ind (c1 S1 ∈ S3.val)) +
        (∑ S1, ∑ S2, ∑ S3, ∑ S4, q S1 * q S2 * q S3 * q S4 * ind (c1 S1 ∈ S4.val)) +
        (∑ S1, ∑ S2, ∑ S3, ∑ S4, q S1 * q S2 * q S3 * q S4 * ind (g S1 S2 ∈ S3.val)) +
        (∑ S1, ∑ S2, ∑ S3, ∑ S4, q S1 * q S2 * q S3 * q S4 * ind (g S1 S2 ∈ S4.val)) +
        (∑ S1, ∑ S2, ∑ S3, ∑ S4, q S1 * q S2 * q S3 * q S4 * ind (g S2 S3 ∈ S1.val)) +
        (∑ S1, ∑ S2, ∑ S3, ∑ S4, q S1 * q S2 * q S3 * q S4 * ind (g S2 S3 ∈ S4.val)) +
        (∑ S1, ∑ S2, ∑ S3, ∑ S4, q S1 * q S2 * q S3 * q S4 * ind (g S3 S4 ∈ S1.val)) +
        (∑ S1, ∑ S2, ∑ S3, ∑ S4, q S1 * q S2 * q S3 * q S4 * ind (g S3 S4 ∈ S2.val)) := by
      simp only [← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun S1 _ => Finset.sum_le_sum fun S2 _ =>
        Finset.sum_le_sum fun S3 _ => Finset.sum_le_sum fun S4 _ => ?_
      have hprod_nn : 0 ≤ q S1 * q S2 * q S3 * q S4 :=
        mul_nonneg (mul_nonneg (mul_nonneg (hq_nn S1) (hq_nn S2)) (hq_nn S3)) (hq_nn S4)
      have h9 := hind_sum S1 S2 S3 S4
      nlinarith
    linarith
  let Delta : Set (C → ℝ) := {w | (∀ c, 0 ≤ w c) ∧ ∑ c : C, w c = 1}
  let L : (C → ℝ) → ({S // S ∈ F} → ℝ) := fun w S => ∑ c ∈ S.val, w c
  let K : Set ({S // S ∈ F} → ℝ) := L '' Delta
  let Q : Set ({S // S ∈ F} → ℝ) := {v | ∀ S, (1 / 9 : ℝ) ≤ v S}
  have hDelta_compact : IsCompact Delta := by
    have hsub : Delta ⊆ Set.pi Set.univ (fun _ : C => Set.Icc (0 : ℝ) 1) := by
      intro w ⟨hw_nn, hw_sum⟩ c _
      refine ⟨hw_nn c, ?_⟩
      calc w c ≤ ∑ c' : C, w c' := Finset.single_le_sum (fun c' _ => hw_nn c') (Finset.mem_univ c)
        _ = 1 := hw_sum
    have hDelta_closed : IsClosed Delta := by
      have h1 : IsClosed {w : C → ℝ | ∀ c, 0 ≤ w c} := by
        rw [Set.ofPred_forall]
        exact isClosed_iInter fun c => isClosed_le continuous_const (continuous_apply c)
      have h2 : IsClosed {w : C → ℝ | ∑ c : C, w c = 1} :=
        isClosed_eq (by fun_prop) continuous_const
      exact h1.inter h2
    exact (isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset hDelta_closed hsub
  have hL_cont : Continuous L := by fun_prop
  have hK_compact : IsCompact K := hDelta_compact.image hL_cont
  have hK_convex : Convex ℝ K := by
    have hDelta_conv : Convex ℝ Delta := by
      intro w₁ ⟨h1nn, h1s⟩ w₂ ⟨h2nn, h2s⟩ a b ha hb hab
      refine ⟨fun c => by dsimp; nlinarith [h1nn c, h2nn c], ?_⟩
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
        h1s, h2s, mul_one, hab]
    rintro _ ⟨w₁, hw₁, rfl⟩ _ ⟨w₂, hw₂, rfl⟩ a b ha hb hab
    refine ⟨a • w₁ + b • w₂, hDelta_conv hw₁ hw₂ ha hb hab, ?_⟩
    ext S
    simp only [L, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hQ_closed : IsClosed Q := by
    dsimp only [Q]
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun S => isClosed_le continuous_const (continuous_apply S)
  have hQ_convex : Convex ℝ Q := by
    intro v₁ hv₁ v₂ hv₂ a b ha hb hab S
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    nlinarith [hv₁ S, hv₂ S]
  by_contra hno_w
  have hdisj : Disjoint K Q := by
    rw [Set.disjoint_left]
    rintro _ ⟨w, ⟨hwnn, hws⟩, rfl⟩ hQ
    exact hno_w ⟨w, hwnn, hws, fun S hSF => hQ ⟨S, hSF⟩⟩
  obtain ⟨f, u, v, hfu, huv, hfv⟩ :=
    geometric_hahn_banach_compact_closed hK_convex hK_compact hQ_convex hQ_closed hdisj
  let p : {S // S ∈ F} → ℝ := fun S => f (Pi.single S 1)
  have hf_eq : ∀ x : {S // S ∈ F} → ℝ, f x = ∑ S, p S * x S := by
    intro x
    have hx : x = ∑ S : {S // S ∈ F}, x S • Pi.single S (1 : ℝ) := by
      ext S
      simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hx]
    rw [map_sum]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [map_smul, smul_eq_mul, mul_comm]
  have hp_nn : ∀ S, 0 ≤ p S := by
    intro S
    by_contra hlt
    push Not at hlt
    let t : ℝ := max 0 (((∑ S', p S' * (1 / 9 : ℝ)) - v) / (- p S) + 1)
    have ht_nn : 0 ≤ t := le_max_left _ _
    let y : {S // S ∈ F} → ℝ := fun S' => (1 / 9 : ℝ) + if S' = S then t else 0
    have hyQ : y ∈ Q := by
      intro S'; dsimp [y]; split_ifs <;> linarith
    have hfy := hfv y hyQ
    rw [hf_eq y] at hfy
    have hcalc : ∑ S', p S' * y S' = (∑ S', p S' * (1 / 9 : ℝ)) + p S * t := by
      simp only [y, mul_add, Finset.sum_add_distrib]
      congr 1
      simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [hcalc] at hfy
    have ht_ge : ((∑ S', p S' * (1 / 9 : ℝ)) - v) / (- p S) + 1 ≤ t := le_max_right _ _
    have hneg : 0 < - p S := by linarith
    have hmul : (∑ S', p S' * (1 / 9 : ℝ)) - v + (- p S) ≤ (- p S) * t := by
      have := (div_le_iff₀ hneg).mp (by linarith : ((∑ S', p S' * (1 / 9 : ℝ)) - v) / (- p S) ≤ t - 1)
      linarith
    linarith
  have hp_sum_pos : 0 < ∑ S, p S := by
    by_contra hle
    push Not at hle
    have hp0 : ∀ S, p S = 0 := fun S =>
      le_antisymm (le_trans (Finset.single_le_sum (fun S' _ => hp_nn S') (Finset.mem_univ S)) hle) (hp_nn S)
    have hC_ne : Nonempty C := by
      obtain ⟨S0, hS0⟩ := hFne
      obtain ⟨c, hc⟩ := hinter S0 hS0 S0 hS0
      exact ⟨c⟩
    obtain ⟨c0⟩ := hC_ne
    have h1 := hfu (L (Pi.single c0 1)) ⟨Pi.single c0 1, ⟨fun c => by
      by_cases h : c = c0 <;> simp [h], by simp [Pi.single_apply]⟩, rfl⟩
    have h2 := hfv (fun _ => 1 / 9) (fun _ => le_rfl)
    rw [hf_eq] at h1 h2
    simp [hp0] at h1 h2
    linarith
  let q : {S // S ∈ F} → ℝ := fun S => p S / ∑ S', p S'
  have hq_nn : ∀ S, 0 ≤ q S := fun S => div_nonneg (hp_nn S) (le_of_lt hp_sum_pos)
  have hq_sum : ∑ S, q S = 1 := by
    simp only [q, ← Finset.sum_div]
    exact div_self (ne_of_gt hp_sum_pos)
  obtain ⟨c, hc⟩ := hdual q hq_nn hq_sum
  have he_mem : Pi.single c (1 : ℝ) ∈ Delta :=
    ⟨fun c' => by by_cases h : c' = c <;> simp [h], by simp [Pi.single_apply]⟩
  have h1 := hfu (L (Pi.single c 1)) ⟨Pi.single c 1, he_mem, rfl⟩
  have h2 := hfv (fun _ => 1 / 9) (fun _ => le_rfl)
  rw [hf_eq] at h1 h2
  have hL_single : ∀ S : {S // S ∈ F}, L (Pi.single c 1) S = if c ∈ S.val then 1 else 0 := by
    intro S
    simp only [L, Pi.single_apply, Finset.sum_ite_eq']
  simp only [hL_single, mul_ite, mul_one, mul_zero] at h1
  have h1' : (∑ S : {S // S ∈ F}, if c ∈ S.val then p S else 0) < (∑ S, p S) * (1 / 9 : ℝ) := by
    rw [Finset.sum_mul]
    linarith
  have hq_eq : (∑ S : {S // S ∈ F}, if c ∈ S.val then q S else 0) =
      (∑ S : {S // S ∈ F}, if c ∈ S.val then p S else 0) / ∑ S, p S := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun S _ => ?_
    dsimp [q]; split_ifs <;> simp
  rw [hq_eq, le_div_iff₀ hp_sum_pos] at hc
  linarith

end FractionalHitting

section HausslerWelzl

private lemma chebyshev_hits {C : Type*} [Fintype C] [DecidableEq C]
    (m k : ℕ) (hm : 1 ≤ m)
    (w : C → ℝ) (hw_nn : ∀ c, 0 ≤ w c) (hw_sum : ∑ c : C, w c = 1)
    (S : Finset C)
    (hdom : (k : ℝ) < (m : ℝ) * (∑ c ∈ S, w c) ∧
      2 * ((m : ℝ) * (∑ c ∈ S, w c) * (1 - ∑ c ∈ S, w c)) ≤ ((m : ℝ) * (∑ c ∈ S, w c) - k) ^ 2) :
    let W : (Fin m → C) → ℝ := fun y => ∏ i : Fin m, w (y i)
    (1 / 2 : ℝ) ≤ ∑ y : Fin m → C,
      if k ≤ (Finset.univ.filter fun i : Fin m => y i ∈ S).card then W y else 0 := by
  classical
  intro W
  set p : ℝ := ∑ c ∈ S, w c with hp_def
  have hW_nn : ∀ y, 0 ≤ W y := fun y => Finset.prod_nonneg fun i _ => hw_nn (y i)
  have hW_sum : ∑ y : Fin m → C, W y = 1 := by
    have := (Fintype.prod_sum (fun (_ : Fin m) (c : C) => w c)).symm
    simp only [hw_sum, Finset.prod_const_one] at this
    exact this
  let X (i : Fin m) (y : Fin m → C) : ℝ := if y i ∈ S then 1 else 0
  have hN_eq : ∀ y : Fin m → C,
      ((Finset.univ.filter fun i : Fin m => y i ∈ S).card : ℝ) = ∑ i : Fin m, X i y := by
    intro y
    simp only [X, Finset.sum_boole]
  have hmarg1 : ∀ i : Fin m, ∑ y : Fin m → C, W y * X i y = p := by
    intro i
    have h1 : (∑ y : Fin m → C, W y * X i y) =
        ∑ y : Fin m → C, ∏ j : Fin m, (if j = i then w (y j) * (if y j ∈ S then 1 else 0) else w (y j)) := by
      refine Finset.sum_congr rfl fun y _ => ?_
      dsimp only [W, X]
      rw [← Finset.mul_prod_erase Finset.univ (fun j => w (y j)) (Finset.mem_univ i)]
      rw [← Finset.mul_prod_erase Finset.univ
        (fun j => if j = i then w (y j) * (if y j ∈ S then 1 else 0) else w (y j)) (Finset.mem_univ i)]
      simp only [ite_true]
      have hrest : ∏ j ∈ Finset.univ.erase i,
          (if j = i then w (y j) * (if y j ∈ S then 1 else 0) else w (y j)) =
          ∏ j ∈ Finset.univ.erase i, w (y j) :=
        Finset.prod_congr rfl fun j hj => by simp [Finset.ne_of_mem_erase hj]
      rw [hrest]; ring
    rw [h1]
    have h2 : (∑ y : Fin m → C, ∏ j : Fin m, (if j = i then w (y j) * (if y j ∈ S then 1 else 0) else w (y j))) =
        ∏ j : Fin m, ∑ c : C, (if j = i then w c * (if c ∈ S then 1 else 0) else w c) :=
      (Fintype.prod_sum (fun j c => if j = i then w c * (if c ∈ S then 1 else 0) else w c)).symm
    rw [h2, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    have hother : ∏ j ∈ Finset.univ.erase i, ∑ c : C, (if j = i then w c * (if c ∈ S then 1 else 0) else w c) = 1 := by
      refine Finset.prod_eq_one fun j hj => ?_
      simp [Finset.ne_of_mem_erase hj, hw_sum]
    rw [hother, mul_one]
    simp only [ite_true, mul_ite, mul_one, mul_zero, Finset.sum_ite_mem, Finset.univ_inter, ← hp_def]
  have hmarg2 : ∀ i j : Fin m, i ≠ j → ∑ y : Fin m → C, W y * (X i y * X j y) = p * p := by
    intro i j hij
    have hi_mem : i ∈ (Finset.univ : Finset (Fin m)) := Finset.mem_univ i
    have hj_mem : j ∈ (Finset.univ : Finset (Fin m)).erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
    have h1 : (∑ y : Fin m → C, W y * (X i y * X j y)) =
        ∑ y : Fin m → C, ∏ l : Fin m,
          (if l = i ∨ l = j then w (y l) * (if y l ∈ S then 1 else 0) else w (y l)) := by
      refine Finset.sum_congr rfl fun y _ => ?_
      dsimp only [W, X]
      rw [← Finset.mul_prod_erase Finset.univ (fun l => w (y l)) hi_mem,
          ← Finset.mul_prod_erase (Finset.univ.erase i) (fun l => w (y l)) hj_mem]
      rw [← Finset.mul_prod_erase Finset.univ
          (fun l => if l = i ∨ l = j then w (y l) * (if y l ∈ S then 1 else 0) else w (y l)) hi_mem,
          ← Finset.mul_prod_erase (Finset.univ.erase i)
          (fun l => if l = i ∨ l = j then w (y l) * (if y l ∈ S then 1 else 0) else w (y l)) hj_mem]
      have hrest : ∏ l ∈ (Finset.univ.erase i).erase j,
          (if l = i ∨ l = j then w (y l) * (if y l ∈ S then 1 else 0) else w (y l)) =
          ∏ l ∈ (Finset.univ.erase i).erase j, w (y l) := by
        refine Finset.prod_congr rfl fun l hl => ?_
        have hlj : l ≠ j := (Finset.mem_erase.mp hl).1
        have hli : l ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).1
        simp [hli, hlj]
      rw [hrest]
      simp only [true_or, or_true, ite_true]
      ring
    rw [h1]
    have h2 : (∑ y : Fin m → C, ∏ l : Fin m,
          (if l = i ∨ l = j then w (y l) * (if y l ∈ S then 1 else 0) else w (y l))) =
        ∏ l : Fin m, ∑ c : C,
          (if l = i ∨ l = j then w c * (if c ∈ S then 1 else 0) else w c) :=
      (Fintype.prod_sum (fun l c => if l = i ∨ l = j then w c * (if c ∈ S then 1 else 0) else w c)).symm
    rw [h2, ← Finset.mul_prod_erase _ _ hi_mem, ← Finset.mul_prod_erase _ _ hj_mem]
    have hother : ∏ l ∈ (Finset.univ.erase i).erase j,
        ∑ c : C, (if l = i ∨ l = j then w c * (if c ∈ S then 1 else 0) else w c) = 1 := by
      refine Finset.prod_eq_one fun l hl => ?_
      have hlj : l ≠ j := (Finset.mem_erase.mp hl).1
      have hli : l ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).1
      simp [hli, hlj, hw_sum]
    rw [hother, mul_one]
    simp only [true_or, or_true, ite_true, mul_ite, mul_one, mul_zero, Finset.sum_ite_mem,
      Finset.univ_inter, ← hp_def]
  have hvar : ∑ y : Fin m → C, W y * (∑ i : Fin m, X i y - (m : ℝ) * p) ^ 2 = (m : ℝ) * p * (1 - p) := by
    have hmean : ∑ y : Fin m → C, W y * (∑ i : Fin m, X i y) = (m : ℝ) * p := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      simp [hmarg1]
    have hsq : ∑ y : Fin m → C, W y * (∑ i : Fin m, X i y) ^ 2 =
        (m : ℝ) * p + (m : ℝ) * ((m : ℝ) - 1) * (p * p) := by
      have hexp : ∀ y, W y * (∑ i : Fin m, X i y) ^ 2 =
          ∑ i : Fin m, ∑ j : Fin m, W y * (X i y * X j y) := by
        intro y
        rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
      simp_rw [hexp]
      rw [Finset.sum_comm]
      have hinner : ∀ i : Fin m,
          (∑ y : Fin m → C, ∑ j : Fin m, W y * (X i y * X j y)) = p + ((m : ℝ) - 1) * (p * p) := by
        intro i
        rw [Finset.sum_comm, ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
        have hdiag : (∑ y : Fin m → C, W y * (X i y * X i y)) = p := by
          have : ∀ y, X i y * X i y = X i y := fun y => by dsimp [X]; split_ifs <;> norm_num
          simp_rw [this]; exact hmarg1 i
        have hoff : (∑ j ∈ Finset.univ.erase i, ∑ y : Fin m → C, W y * (X i y * X j y)) =
            ((m : ℝ) - 1) * (p * p) := by
          have : ∀ j ∈ Finset.univ.erase i,
              (∑ y : Fin m → C, W y * (X i y * X j y)) = p * p :=
            fun j hj => hmarg2 i j (Finset.ne_of_mem_erase hj).symm
          rw [Finset.sum_congr rfl this, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i),
            Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub hm, Nat.cast_one]
        rw [hdiag, hoff]
      simp [hinner]; ring
    have hexpand : ∀ y, W y * (∑ i : Fin m, X i y - (m : ℝ) * p) ^ 2 =
        W y * (∑ i : Fin m, X i y) ^ 2 - 2 * ((m : ℝ) * p) * (W y * ∑ i : Fin m, X i y) +
        ((m : ℝ) * p) ^ 2 * W y := fun y => by ring
    simp_rw [hexpand, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [hsq, hmean, hW_sum]
    ring
  have hbad_le : ∑ y : Fin m → C,
      (if ¬ (k ≤ (Finset.univ.filter fun i : Fin m => y i ∈ S).card) then W y else 0) ≤ 1 / 2 := by
    have hcoeff : 0 < ((m : ℝ) * p - k) ^ 2 := by
      have : 0 < (m : ℝ) * p - k := by linarith [hdom.1]
      positivity
    have hineq : ((m : ℝ) * p - k) ^ 2 *
        (∑ y : Fin m → C, if ¬ (k ≤ (Finset.univ.filter fun i : Fin m => y i ∈ S).card) then W y else 0) ≤
        ∑ y : Fin m → C, W y * (∑ i : Fin m, X i y - (m : ℝ) * p) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun y _ => ?_
      by_cases hge : k ≤ (Finset.univ.filter fun i : Fin m => y i ∈ S).card
      · simp only [hge, not_true_eq_false, ↓reduceIte, mul_zero]
        exact mul_nonneg (hW_nn y) (sq_nonneg _)
      · simp only [hge, not_false_eq_true, ↓reduceIte]
        have hlt : (Finset.univ.filter fun i : Fin m => y i ∈ S).card < k := Nat.lt_of_not_le hge
        have hNy : (∑ i : Fin m, X i y) < (k : ℝ) := by
          rw [← hN_eq y]; exact_mod_cast hlt
        have hsq_le : ((m : ℝ) * p - k) ^ 2 ≤ (∑ i : Fin m, X i y - (m : ℝ) * p) ^ 2 := by
          nlinarith [hdom.1]
        have hW := hW_nn y
        nlinarith
    rw [hvar] at hineq
    nlinarith [hdom.2]
  have hsplit_sum :
      (∑ y : Fin m → C, if k ≤ (Finset.univ.filter fun i : Fin m => y i ∈ S).card then W y else 0) +
      (∑ y : Fin m → C, if ¬ (k ≤ (Finset.univ.filter fun i : Fin m => y i ∈ S).card) then W y else 0) = 1 := by
    rw [← Finset.sum_add_distrib]
    have : ∀ y, (if k ≤ (Finset.univ.filter fun i : Fin m => y i ∈ S).card then W y else 0) +
        (if ¬ (k ≤ (Finset.univ.filter fun i : Fin m => y i ∈ S).card) then W y else 0) = W y := by
      intro y; split_ifs <;> ring
    simp_rw [this]; exact hW_sum
  linarith

private lemma swap_count_bound {C : Type*} [DecidableEq C]
    (m k : ℕ) (x y : Fin m → C) (X : Finset C) :
    (Finset.univ.filter fun σ : Fin m → Bool =>
      (∀ i : Fin m, (if σ i then y i else x i) ∉ X) ∧
      k ≤ (Finset.univ.filter fun i : Fin m => (if σ i then x i else y i) ∈ X).card).card ≤
    2 ^ (m - k) := by
  classical
  set G := Finset.univ.filter fun σ : Fin m → Bool =>
    (∀ i : Fin m, (if σ i then y i else x i) ∉ X) ∧
    k ≤ (Finset.univ.filter fun i : Fin m => (if σ i then x i else y i) ∈ X).card
  by_cases hG : G.Nonempty
  · obtain ⟨σ₀, hσ₀⟩ := hG
    obtain ⟨hmiss₀, hhit₀⟩ := (Finset.mem_filter.mp hσ₀).2
    set A := Finset.univ.filter fun i : Fin m => x i ∈ X ∨ y i ∈ X
    have hA_card : k ≤ A.card := by
      refine hhit₀.trans (Finset.card_le_card ?_)
      intro i hi
      have h1 := (Finset.mem_filter.mp hi).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ i, ?_⟩
      cases hσ : σ₀ i <;> simp [hσ] at h1 <;> [exact Or.inr h1; exact Or.inl h1]
    have hagree : ∀ σ ∈ G, ∀ i ∈ A, σ i = σ₀ i := by
      intro σ hσ i hi
      obtain ⟨hmiss, _⟩ := (Finset.mem_filter.mp hσ).2
      have hxy := (Finset.mem_filter.mp hi).2
      cases h1 : σ i <;> cases h2 : σ₀ i
      · rfl
      · exfalso
        have h1' := hmiss i; simp [h1] at h1'
        have h2' := hmiss₀ i; simp [h2] at h2'
        rcases hxy with hx | hy <;> [exact h1' hx; exact h2' hy]
      · exfalso
        have h1' := hmiss i; simp [h1] at h1'
        have h2' := hmiss₀ i; simp [h2] at h2'
        rcases hxy with hx | hy <;> [exact h2' hx; exact h1' hy]
      · rfl
    have hinj : Set.InjOn (fun (σ : Fin m → Bool) (i : {i // i ∈ Aᶜ}) => σ i.val) G := by
      intro σ₁ hσ₁ σ₂ hσ₂ heq
      ext i
      by_cases hi : i ∈ A
      · rw [hagree σ₁ hσ₁ i hi, hagree σ₂ hσ₂ i hi]
      · exact congrFun heq ⟨i, Finset.mem_compl.mpr hi⟩
    have hle : G.card ≤ Fintype.card ({i // i ∈ Aᶜ} → Bool) := by
      calc G.card = (G.image (fun (σ : Fin m → Bool) (i : {i // i ∈ Aᶜ}) => σ i.val)).card :=
            (Finset.card_image_of_injOn hinj).symm
        _ ≤ Fintype.card ({i // i ∈ Aᶜ} → Bool) := Finset.card_le_univ _
    simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_coe, Finset.card_compl,
      Fintype.card_fin] at hle
    exact hle.trans (Nat.pow_le_pow_right (by norm_num) (by omega))
  · rw [Finset.not_nonempty_iff_eq_empty.mp hG, Finset.card_empty]
    exact Nat.zero_le _

private lemma haussler_welzl_net {C : Type*} [Fintype C] [DecidableEq C]
    (m k d N : ℕ) (hm : 1 ≤ m) (hkm : k ≤ m)
    (F : Finset (Finset C))
    (w : C → ℝ) (hw_nn : ∀ c, 0 ≤ w c) (hw_sum : ∑ c : C, w c = 1)
    (hdom : ∀ S ∈ F, (k : ℝ) < (m : ℝ) * (∑ c ∈ S, w c) ∧
      2 * ((m : ℝ) * (∑ c ∈ S, w c) * (1 - ∑ c ∈ S, w c)) ≤ ((m : ℝ) * (∑ c ∈ S, w c) - k) ^ 2)
    (hno_shat : ∀ B : Finset C, B.card = d + 1 → ¬ Shatters F B)
    (hN : ∑ i ∈ Finset.range (d + 1), (2 * m).choose i ≤ N)
    (hcontra : (N : ℝ) < (2 : ℝ) ^ k / 2) :
    ∃ T : Finset C, T.card ≤ m ∧ ∀ S ∈ F, ∃ a ∈ T, a ∈ S := by
  classical
  by_contra hno_T
  push Not at hno_T
  let W : (Fin m → C) → ℝ := fun x => ∏ i : Fin m, w (x i)
  have hW_nn : ∀ x, 0 ≤ W x := fun x => Finset.prod_nonneg fun i _ => hw_nn (x i)
  have hW_sum : ∑ x : Fin m → C, W x = 1 := by
    have := (Fintype.prod_sum (fun (_ : Fin m) (c : C) => w c)).symm
    simp only [hw_sum, Finset.prod_const_one] at this
    exact this
  let bad (x y : Fin m → C) : Prop :=
    ∃ S ∈ F, (∀ i : Fin m, x i ∉ S) ∧ k ≤ (Finset.univ.filter fun i : Fin m => y i ∈ S).card
  have hlower : (1 / 2 : ℝ) ≤ ∑ x : Fin m → C, ∑ y : Fin m → C,
      if bad x y then W x * W y else 0 := by
    have hper_x : ∀ x : Fin m → C,
        W x * (1 / 2 : ℝ) ≤ ∑ y : Fin m → C, if bad x y then W x * W y else 0 := by
      intro x
      have him_card : (Finset.univ.image x).card ≤ m :=
        (Finset.card_image_le).trans (by simp)
      obtain ⟨S, hSF, hSmiss⟩ := hno_T (Finset.univ.image x) him_card
      have hSmiss' : ∀ i : Fin m, x i ∉ S :=
        fun i => hSmiss (x i) (Finset.mem_image_of_mem x (Finset.mem_univ i))
      have hcheb := chebyshev_hits m k hm w hw_nn hw_sum S (hdom S hSF)
      calc W x * (1 / 2 : ℝ)
          ≤ W x * (∑ y : Fin m → C,
              if k ≤ (Finset.univ.filter fun i : Fin m => y i ∈ S).card then W y else 0) :=
            mul_le_mul_of_nonneg_left hcheb (hW_nn x)
        _ = ∑ y : Fin m → C,
              if k ≤ (Finset.univ.filter fun i : Fin m => y i ∈ S).card then W x * W y else 0 := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun y _ => by split_ifs <;> ring
        _ ≤ ∑ y : Fin m → C, if bad x y then W x * W y else 0 := by
            refine Finset.sum_le_sum fun y _ => ?_
            split_ifs with h1 h2
            · exact le_rfl
            · exact (h2 ⟨S, hSF, hSmiss', h1⟩).elim
            · exact mul_nonneg (hW_nn x) (hW_nn y)
            · exact le_rfl
    calc (1 / 2 : ℝ) = (∑ x : Fin m → C, W x) * (1 / 2 : ℝ) := by rw [hW_sum, one_mul]
      _ = ∑ x : Fin m → C, W x * (1 / 2 : ℝ) := Finset.sum_mul _ _ _
      _ ≤ ∑ x : Fin m → C, ∑ y : Fin m → C, if bad x y then W x * W y else 0 :=
        Finset.sum_le_sum fun x _ => hper_x x
  let swapX (σ : Fin m → Bool) (x y : Fin m → C) : Fin m → C := fun i => if σ i then y i else x i
  let swapY (σ : Fin m → Bool) (x y : Fin m → C) : Fin m → C := fun i => if σ i then x i else y i
  have hswap_W : ∀ σ x y, W (swapX σ x y) * W (swapY σ x y) = W x * W y := by
    intro σ x y
    simp only [W, ← Finset.prod_mul_distrib, swapX, swapY]
    refine Finset.prod_congr rfl fun i _ => ?_
    cases σ i <;> simp [mul_comm]
  have hswap_sum : ∀ σ : Fin m → Bool,
      (∑ x : Fin m → C, ∑ y : Fin m → C, if bad x y then W x * W y else 0) =
      ∑ x : Fin m → C, ∑ y : Fin m → C, if bad (swapX σ x y) (swapY σ x y) then W x * W y else 0 := by
    intro σ
    let e : (Fin m → C) × (Fin m → C) ≃ (Fin m → C) × (Fin m → C) :=
      { toFun := fun p => (swapX σ p.1 p.2, swapY σ p.1 p.2)
        invFun := fun p => (swapX σ p.1 p.2, swapY σ p.1 p.2)
        left_inv := fun ⟨x, y⟩ => by
          ext i <;> simp only [swapX, swapY] <;> cases σ i <;> rfl
        right_inv := fun ⟨x, y⟩ => by
          ext i <;> simp only [swapX, swapY] <;> cases σ i <;> rfl }
    let g : (Fin m → C) × (Fin m → C) → ℝ := fun p => if bad p.1 p.2 then W p.1 * W p.2 else 0
    have h1 : (∑ x : Fin m → C, ∑ y : Fin m → C, g (x, y)) = ∑ p : (Fin m → C) × (Fin m → C), g p :=
      (Fintype.sum_prod_type g).symm
    have h2 : (∑ p : (Fin m → C) × (Fin m → C), g p) = ∑ p : (Fin m → C) × (Fin m → C), g (e p) :=
      (Equiv.sum_comp e g).symm
    have h3 : (∑ p : (Fin m → C) × (Fin m → C), g (e p)) =
        ∑ p : (Fin m → C) × (Fin m → C), if bad (swapX σ p.1 p.2) (swapY σ p.1 p.2) then W p.1 * W p.2 else 0 := by
      refine Finset.sum_congr rfl fun ⟨x, y⟩ _ => ?_
      simp only [g, e, Equiv.coe_fn_mk, hswap_W]
    have h4 : (∑ p : (Fin m → C) × (Fin m → C),
          if bad (swapX σ p.1 p.2) (swapY σ p.1 p.2) then W p.1 * W p.2 else 0) =
        ∑ x : Fin m → C, ∑ y : Fin m → C,
          if bad (swapX σ x y) (swapY σ x y) then W x * W y else 0 :=
      Fintype.sum_prod_type (fun p : (Fin m → C) × (Fin m → C) =>
        if bad (swapX σ p.1 p.2) (swapY σ p.1 p.2) then W p.1 * W p.2 else 0)
    exact h1.trans (h2.trans (h3.trans h4))
  have hcount_xy : ∀ x y : Fin m → C,
      ((Finset.univ.filter fun σ : Fin m → Bool => bad (swapX σ x y) (swapY σ x y)).card : ℝ) ≤
      (N : ℝ) * (2 : ℝ) ^ (m - k) := by
    intro x y
    set U := (Finset.univ.image x) ∪ (Finset.univ.image y)
    have hU_card : U.card ≤ 2 * m := by
      calc U.card ≤ (Finset.univ.image x).card + (Finset.univ.image y).card := Finset.card_union_le _ _
        _ ≤ m + m := add_le_add ((Finset.card_image_le).trans (by simp)) ((Finset.card_image_le).trans (by simp))
        _ = 2 * m := by omega
    set Tr := F.image (fun S => S ∩ U)
    have hTr_card : Tr.card ≤ N := by
      calc Tr.card ≤ ∑ i ∈ Finset.range (d + 1), U.card.choose i :=
            sauer_shelah_aux U d F (fun B _ hBc => hno_shat B hBc)
        _ ≤ ∑ i ∈ Finset.range (d + 1), (2 * m).choose i :=
            Finset.sum_le_sum fun i _ => Nat.choose_le_choose i hU_card
        _ ≤ N := hN
    have hsub : (Finset.univ.filter fun σ : Fin m → Bool => bad (swapX σ x y) (swapY σ x y)) ⊆
        Tr.biUnion (fun X => Finset.univ.filter fun σ : Fin m → Bool =>
          (∀ i : Fin m, (if σ i then y i else x i) ∉ X) ∧
          k ≤ (Finset.univ.filter fun i : Fin m => (if σ i then x i else y i) ∈ X).card) := by
      intro σ hσ
      obtain ⟨S, hSF, hmiss, hhit⟩ := (Finset.mem_filter.mp hσ).2
      refine Finset.mem_biUnion.mpr ⟨S ∩ U, Finset.mem_image_of_mem _ hSF, ?_⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ σ, ?_, ?_⟩
      · intro i hi
        exact hmiss i (Finset.mem_inter.mp hi).1
      · refine hhit.trans (le_of_eq (congrArg Finset.card ?_))
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_inter, swapY]
        have hmemU : (if σ i then x i else y i) ∈ U := by
          cases σ i
          · exact Finset.mem_union_right _ (Finset.mem_image_of_mem y (Finset.mem_univ i))
          · exact Finset.mem_union_left _ (Finset.mem_image_of_mem x (Finset.mem_univ i))
        exact ⟨fun h => ⟨h, hmemU⟩, fun h => h.1⟩
    have hnat : (Finset.univ.filter fun σ : Fin m → Bool => bad (swapX σ x y) (swapY σ x y)).card ≤
        N * 2 ^ (m - k) := by
      calc (Finset.univ.filter fun σ : Fin m → Bool => bad (swapX σ x y) (swapY σ x y)).card
          ≤ (Tr.biUnion _).card := Finset.card_le_card hsub
        _ ≤ ∑ X ∈ Tr, (Finset.univ.filter fun σ : Fin m → Bool =>
              (∀ i : Fin m, (if σ i then y i else x i) ∉ X) ∧
              k ≤ (Finset.univ.filter fun i : Fin m => (if σ i then x i else y i) ∈ X).card).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ _X ∈ Tr, 2 ^ (m - k) := Finset.sum_le_sum fun X _ => swap_count_bound m k x y X
        _ = Tr.card * 2 ^ (m - k) := by simp
        _ ≤ N * 2 ^ (m - k) := Nat.mul_le_mul_right _ hTr_card
    exact_mod_cast hnat
  have hcomb : (2 : ℝ) ^ m * (1 / 2 : ℝ) ≤ (N : ℝ) * (2 : ℝ) ^ (m - k) := by
    have hcard_sig : (Fintype.card (Fin m → Bool) : ℝ) = (2 : ℝ) ^ m := by
      simp
    calc (2 : ℝ) ^ m * (1 / 2 : ℝ)
        ≤ (2 : ℝ) ^ m * (∑ x : Fin m → C, ∑ y : Fin m → C, if bad x y then W x * W y else 0) :=
          mul_le_mul_of_nonneg_left hlower (by positivity)
      _ = ∑ _σ : Fin m → Bool, (∑ x : Fin m → C, ∑ y : Fin m → C, if bad x y then W x * W y else 0) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard_sig]
      _ = ∑ σ : Fin m → Bool, ∑ x : Fin m → C, ∑ y : Fin m → C,
            if bad (swapX σ x y) (swapY σ x y) then W x * W y else 0 :=
          Finset.sum_congr rfl fun σ _ => hswap_sum σ
      _ = ∑ x : Fin m → C, ∑ y : Fin m → C, ∑ σ : Fin m → Bool,
            if bad (swapX σ x y) (swapY σ x y) then W x * W y else 0 := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun x _ => Finset.sum_comm
      _ = ∑ x : Fin m → C, ∑ y : Fin m → C,
            ((Finset.univ.filter fun σ : Fin m → Bool => bad (swapX σ x y) (swapY σ x y)).card : ℝ) * (W x * W y) := by
          refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ x : Fin m → C, ∑ y : Fin m → C,
            ((N : ℝ) * (2 : ℝ) ^ (m - k)) * (W x * W y) :=
          Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ =>
            mul_le_mul_of_nonneg_right (hcount_xy x y) (mul_nonneg (hW_nn x) (hW_nn y))
      _ = (N : ℝ) * (2 : ℝ) ^ (m - k) := by
          simp_rw [← Finset.mul_sum, ← Finset.sum_mul, hW_sum, mul_one]
  have hpow : (2 : ℝ) ^ m = (2 : ℝ) ^ k * (2 : ℝ) ^ (m - k) := by
    rw [← pow_add, Nat.add_sub_of_le hkm]
  rw [hpow] at hcomb
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (m - k) := by positivity
  have hcancel : (2 : ℝ) ^ k * (1 / 2 : ℝ) ≤ (N : ℝ) := by
    nlinarith
  linarith

end HausslerWelzl

end BipartiteP8

theorem t_daab9e6a7238 :
  ∀ {R C : Type} [Fintype C] (E : R → C → Prop),
  let Adj := fun (r s : R) => ∃ a : C, E r a ∧ E s a;
  (¬ ∃ (r₁ r₂ r₃ r₄ : R) (c₁ c₂ c₃ c₄ : C),
    E r₁ c₁ ∧ ¬ E r₂ c₁ ∧ ¬ E r₃ c₁ ∧ ¬ E r₄ c₁ ∧
    E r₁ c₂ ∧ E r₂ c₂ ∧ ¬ E r₃ c₂ ∧ ¬ E r₄ c₂ ∧
    ¬ E r₁ c₃ ∧ E r₂ c₃ ∧ E r₃ c₃ ∧ ¬ E r₄ c₃ ∧
    ¬ E r₁ c₄ ∧ ¬ E r₂ c₄ ∧ E r₃ c₄ ∧ E r₄ c₄) →
  ((∀ r s : R, Adj r s) →
      ∃ T : Finset C, T.card ≤ 512 ∧ ∀ r : R, ∃ a ∈ T, E r a) := by
  classical
  intro R C _ E Adj hforb hadj
  let rowSet : R → Finset C := fun r => Finset.univ.filter (fun c => E r c)
  let F : Finset (Finset C) := Finset.univ.filter (fun S => ∃ r : R, rowSet r = S)
  by_cases hFne : F.Nonempty
  · have hinter : ∀ S ∈ F, ∀ T ∈ F, (S ∩ T).Nonempty := by
      intro S hS T hT
      obtain ⟨r, rfl⟩ := (Finset.mem_filter.mp hS).2
      obtain ⟨s, rfl⟩ := (Finset.mem_filter.mp hT).2
      obtain ⟨a, har, has⟩ := hadj r s
      exact ⟨a, Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ a, har⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ a, has⟩⟩⟩
    have hforbF : ¬ ∃ (S₁ S₂ S₃ S₄ : Finset C), S₁ ∈ F ∧ S₂ ∈ F ∧ S₃ ∈ F ∧ S₄ ∈ F ∧
        ∃ (c₁ c₂ c₃ c₄ : C),
          c₁ ∈ S₁ ∧ c₁ ∉ S₂ ∧ c₁ ∉ S₃ ∧ c₁ ∉ S₄ ∧
          c₂ ∈ S₁ ∧ c₂ ∈ S₂ ∧ c₂ ∉ S₃ ∧ c₂ ∉ S₄ ∧
          c₃ ∉ S₁ ∧ c₃ ∈ S₂ ∧ c₃ ∈ S₃ ∧ c₃ ∉ S₄ ∧
          c₄ ∉ S₁ ∧ c₄ ∉ S₂ ∧ c₄ ∈ S₃ ∧ c₄ ∈ S₄ := by
      rintro ⟨S₁, S₂, S₃, S₄, h1, h2, h3, h4, c₁, c₂, c₃, c₄, h⟩
      obtain ⟨r₁, rfl⟩ := (Finset.mem_filter.mp h1).2
      obtain ⟨r₂, rfl⟩ := (Finset.mem_filter.mp h2).2
      obtain ⟨r₃, rfl⟩ := (Finset.mem_filter.mp h3).2
      obtain ⟨r₄, rfl⟩ := (Finset.mem_filter.mp h4).2
      simp only [rowSet, Finset.mem_filter, Finset.mem_univ, true_and] at h
      exact hforb ⟨r₁, r₂, r₃, r₄, c₁, c₂, c₃, c₄, h⟩
    have hno4 : ∀ B : Finset C, B.card = 3 + 1 → ¬ BipartiteP8.Shatters F B := by
      intro B hBcard hshat
      obtain ⟨c₁, c₂, c₃, c₄, h12, h13, h14, h23, h24, h34, rfl⟩ :
          ∃ c₁ c₂ c₃ c₄ : C, c₁ ≠ c₂ ∧ c₁ ≠ c₃ ∧ c₁ ≠ c₄ ∧ c₂ ≠ c₃ ∧ c₂ ≠ c₄ ∧ c₃ ≠ c₄ ∧
            B = {c₁, c₂, c₃, c₄} := by
        rcases Finset.card_eq_succ.mp hBcard with ⟨c₁, B₁, hc₁, rfl, hB₁⟩
        rcases Finset.card_eq_succ.mp hB₁ with ⟨c₂, B₂, hc₂, rfl, hB₂⟩
        rcases Finset.card_eq_succ.mp hB₂ with ⟨c₃, B₃, hc₃, rfl, hB₃⟩
        rcases Finset.card_eq_one.mp hB₃ with ⟨c₄, rfl⟩
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hc₁ hc₂ hc₃
        exact ⟨c₁, c₂, c₃, c₄, hc₁.1, hc₁.2.1, hc₁.2.2, hc₂.1, hc₂.2, hc₃, rfl⟩
      obtain ⟨S₁, hS₁, hI₁⟩ := hshat {c₁, c₂} (by intro x hx; simp at hx ⊢; tauto)
      obtain ⟨S₂, hS₂, hI₂⟩ := hshat {c₂, c₃} (by intro x hx; simp at hx ⊢; tauto)
      obtain ⟨S₃, hS₃, hI₃⟩ := hshat {c₃, c₄} (by intro x hx; simp at hx ⊢; tauto)
      obtain ⟨S₄, hS₄, hI₄⟩ := hshat {c₄} (by intro x hx; simp at hx ⊢; tauto)
      have mem_of : ∀ {S T : Finset C} {c : C}, S ∩ {c₁, c₂, c₃, c₄} = T →
          c ∈ ({c₁, c₂, c₃, c₄} : Finset C) → (c ∈ S ↔ c ∈ T) := by
        intro S T c hI hcB
        rw [← hI, Finset.mem_inter]
        exact ⟨fun h => ⟨h, hcB⟩, fun h => h.1⟩
      have hB1 : c₁ ∈ ({c₁, c₂, c₃, c₄} : Finset C) := by simp
      have hB2 : c₂ ∈ ({c₁, c₂, c₃, c₄} : Finset C) := by simp
      have hB3 : c₃ ∈ ({c₁, c₂, c₃, c₄} : Finset C) := by simp
      have hB4 : c₄ ∈ ({c₁, c₂, c₃, c₄} : Finset C) := by simp
      apply hforbF
      refine ⟨S₁, S₂, S₃, S₄, hS₁, hS₂, hS₃, hS₄, c₁, c₂, c₃, c₄, ?_⟩
      simp only [mem_of hI₁ hB1, mem_of hI₂ hB1, mem_of hI₃ hB1, mem_of hI₄ hB1,
        mem_of hI₁ hB2, mem_of hI₂ hB2, mem_of hI₃ hB2, mem_of hI₄ hB2,
        mem_of hI₁ hB3, mem_of hI₂ hB3, mem_of hI₃ hB3, mem_of hI₄ hB3,
        mem_of hI₁ hB4, mem_of hI₂ hB4, mem_of hI₃ hB4, mem_of hI₄ hB4,
        Finset.mem_insert, Finset.mem_singleton, true_or, or_true, not_or]
      refine ⟨trivial, ⟨h12, h13⟩, ⟨h13, h14⟩, h14,
        trivial, trivial, ⟨h23, h24⟩, h24,
        ⟨h13.symm, h23.symm⟩, trivial, trivial, h34,
        ⟨h14.symm, h24.symm⟩, ⟨h24.symm, h34.symm⟩, trivial, trivial⟩
    obtain ⟨w, hw_nn, hw_sum, hw_hit⟩ := BipartiteP8.exists_good_weight F hFne hinter hforbF
    have hdom : ∀ S ∈ F, ((40 : ℕ) : ℝ) < ((512 : ℕ) : ℝ) * (∑ c ∈ S, w c) ∧
        2 * (((512 : ℕ) : ℝ) * (∑ c ∈ S, w c) * (1 - ∑ c ∈ S, w c)) ≤
          (((512 : ℕ) : ℝ) * (∑ c ∈ S, w c) - (40 : ℕ)) ^ 2 := by
      intro S hSF
      have hp := hw_hit S hSF
      have hp_le1 : ∑ c ∈ S, w c ≤ 1 := by
        rw [← hw_sum]
        exact Finset.sum_le_univ_sum_of_nonneg hw_nn
      norm_num
      constructor
      · linarith
      · nlinarith
    have hN : ∑ i ∈ Finset.range (3 + 1), (2 * 512).choose i ≤ 178957825 := by
      have h0 : (1024 : ℕ).choose 0 = 1 := Nat.choose_zero_right 1024
      have h1 : (1024 : ℕ).choose 1 = 1024 := Nat.choose_one_right 1024
      have h2 : (1024 : ℕ).choose 2 = 1024 * 1023 / 2 := Nat.choose_two_right 1024
      have h3 : (1024 : ℕ).choose 3 = 1024 * 1023 * 1022 / 6 := by
        rw [Nat.choose_eq_descFactorial_div_factorial]
        norm_num [Nat.descFactorial, Nat.factorial]
      rw [show 2 * 512 = 1024 by norm_num]
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, h0, h1, h2, h3]
      norm_num
    have hcontra : ((178957825 : ℕ) : ℝ) < (2 : ℝ) ^ 40 / 2 := by norm_num
    obtain ⟨T, hTcard, hThit⟩ :=
      BipartiteP8.haussler_welzl_net 512 40 3 178957825 (by norm_num) (by norm_num)
        F w hw_nn hw_sum hdom hno4 hN hcontra
    refine ⟨T, hTcard, fun r => ?_⟩
    obtain ⟨a, haT, haS⟩ := hThit (rowSet r) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨r, rfl⟩⟩)
    exact ⟨a, haT, (Finset.mem_filter.mp haS).2⟩
  · refine ⟨∅, by simp, fun r => ?_⟩
    exfalso
    exact hFne ⟨rowSet r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨r, rfl⟩⟩⟩
