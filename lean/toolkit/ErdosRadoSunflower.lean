import Mathlib

/-!
# Erdős–Rado Sunflower Lemma (ErdosRadoSunflower.lean)

DMP / PDL IM frame (kbl docs/HOWTO-VERBOSE-IM.md):
- SAY: For any finite type α with decidable equality, any k, p : ℕ with 1 ≤ p, and any
  family F : Finset (Finset α) of k-element sets with k! * (p - 1)^k < F.card, there exist
  a p-element subfamily S ⊆ F and a core C : Finset α such that C ⊆ A for all A ∈ S
  and A ∩ B = C for all distinct A, B ∈ S.
- COUNT: Induction on k. Base k = 0 forces F ⊆ {∅} so F.card ≤ 1 = 0! * (p - 1)^0,
  contradicting 1 < F.card. Step k → k + 1: for p = 1 pick any A ∈ F with C = A; for
  p ≥ 2 take a maximal pairwise-disjoint subfamily M ⊆ F. If p ≤ M.card, any p-subset of
  M is a sunflower with C = ∅. Otherwise M.card ≤ p - 1, so U = M.biUnion id has
  U.card ≤ (p - 1) * (k + 1), every A ∈ F meets U, and averaging yields x ∈ U lying in
  > k! * (p - 1)^k sets of F; erasing x gives a k-uniform family of the same cardinality,
  and re-inserting x lifts the inductive sunflower and core.
- WHY-LINKS: (1) Maximality of M in F.powerset.filter PairwiseDisjoint gives the covering
  F ⊆ U.biUnion (fun x => F.filter (x ∈ ·)) because k + 1 > 0 prevents ∅ ∈ F;
  (2) Pigeonhole over U with U.card ≤ (p - 1) * (k + 1) and (k + 1) * k! = (k + 1)!;
  (3) erase x / insert x is a bijection between Fx and G preserving pairwise intersections
  with (insert x B₁) ∩ (insert x B₂) = insert x (B₁ ∩ B₂).
- TICKS: 1 induction on k, 1 finite maximality extraction, 1 pigeonhole sum bound, 1 erase/insert lift.
- BREAK: Trying k = 0, p = 1 gives 1 < F.card (impossible since F ⊆ {∅}); trying p = 1, k ≥ 1
  gives 0 < F.card so S = {A}, C = A works without entering the p - 1 = 0 branch; trying
  F.card = k! * (p - 1)^k is tight for k = 1 (p - 1 singletons have no p-sunflower) and
  strict < is needed.
- GG PARTS / RELATIONS: Brick erdos_rado_sunflower (self-contained, defs it uses: none,
  target row f5ddd44e2095, Erdős–Rado 1960).
-/

namespace ErdosRadoSunflower

/-- Helper: every family of 0-element sets has cardinality at most 1. -/
private lemma card_le_one_of_card_eq_zero {α : Type*} [DecidableEq α]
    (F : Finset (Finset α)) (h0 : ∀ A ∈ F, A.card = 0) : F.card ≤ 1 := by
  have hsub : F ⊆ {∅} := by
    intro A hA
    rw [Finset.mem_singleton]
    exact Finset.card_eq_zero.mp (h0 A hA)
  exact (Finset.card_le_card hsub).trans (by simp)

/-- Helper: existence of a maximal pairwise-disjoint subfamily M ⊆ F. -/
private lemma exists_maximal_pairwise_disjoint {α : Type*} [DecidableEq α]
    (F : Finset (Finset α)) :
    ∃ M ⊆ F,
      (∀ A ∈ M, ∀ B ∈ M, A ≠ B → Disjoint A B) ∧
      ∀ A ∈ F, A ∉ M → ∃ B ∈ M, ¬ Disjoint A B := by
  let P : Finset (Finset (Finset α)) :=
    F.powerset.filter (fun M => ∀ A ∈ M, ∀ B ∈ M, A ≠ B → Disjoint A B)
  have hP : P.Nonempty := by
    refine ⟨∅, Finset.mem_filter.mpr ⟨Finset.empty_mem_powerset F, ?_⟩⟩
    intro A hA
    simp at hA
  obtain ⟨M, hMP, hMmax⟩ := Finset.exists_max_image P Finset.card hP
  rcases Finset.mem_filter.mp hMP with ⟨hMsub, hMdisj⟩
  refine ⟨M, Finset.mem_powerset.mp hMsub, hMdisj, ?_⟩
  intro A hAF hAM
  by_contra hnone
  push Not at hnone
  have hinsP : insert A M ∈ P := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, ?_⟩
    · intro X hX
      rcases Finset.mem_insert.mp hX with rfl | hXM
      · exact hAF
      · exact Finset.mem_powerset.mp hMsub hXM
    · intro X hX Y hY hXY
      rcases Finset.mem_insert.mp hX with rfl | hXM <;>
        rcases Finset.mem_insert.mp hY with rfl | hYM
      · exact (hXY rfl).elim
      · exact hnone Y hYM
      · exact (hnone X hXM).symm
      · exact hMdisj X hXM Y hYM hXY
  have hle := hMmax (insert A M) hinsP
  rw [Finset.card_insert_of_notMem hAM] at hle
  omega

/-- Erdős–Rado Sunflower Lemma: for 1 ≤ p and k ≥ 0, any k-uniform family of more than
k! * (p - 1)^k finite sets contains a p-sunflower. -/
theorem erdos_rado_sunflower :
    ∀ (α : Type) [DecidableEq α] (k p : ℕ) (F : Finset (Finset α)),
      1 ≤ p →
      (∀ A ∈ F, A.card = k) →
      Nat.factorial k * (p - 1) ^ k < F.card →
      ∃ (S : Finset (Finset α)) (C : Finset α),
        S ⊆ F ∧ S.card = p ∧ (∀ A ∈ S, C ⊆ A) ∧
        ∀ A ∈ S, ∀ B ∈ S, A ≠ B → A ∩ B = C := by
  intro α _ k
  induction k with
  | zero =>
    intro p F _ hcard hbig
    have hle := card_le_one_of_card_eq_zero F hcard
    simp at hbig
    omega
  | succ k ih =>
    intro p F hp hcard hbig
    by_cases hp1 : p = 1
    · subst hp1
      have hne : F.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨A, hAF⟩ := hne
      refine ⟨{A}, A, Finset.singleton_subset_iff.mpr hAF, by simp, ?_, ?_⟩
      · intro X hX
        rw [Finset.mem_singleton.mp hX]
      · intro X hX Y hY hXY
        rw [Finset.mem_singleton.mp hX, Finset.mem_singleton.mp hY] at hXY
        exact (hXY rfl).elim
    · have hp2 : 2 ≤ p := by omega
      obtain ⟨M, hMF, hMdisj, hMmax⟩ := exists_maximal_pairwise_disjoint F
      by_cases hMp : p ≤ M.card
      · obtain ⟨S, hSM, hScard⟩ := Finset.exists_subset_card_eq hMp
        refine ⟨S, ∅, hSM.trans hMF, hScard, fun _ _ => Finset.empty_subset _, ?_⟩
        intro A hAS B hBS hAB
        exact Finset.disjoint_iff_inter_eq_empty.mp (hMdisj A (hSM hAS) B (hSM hBS) hAB)
      · have hMlt : M.card ≤ p - 1 := by omega
        let U : Finset α := M.biUnion id
        have hUcard : U.card ≤ (p - 1) * (k + 1) := by
          calc
            U.card ≤ ∑ A ∈ M, A.card := Finset.card_biUnion_le
            _ = ∑ _A ∈ M, (k + 1) := Finset.sum_congr rfl (fun A hA => hcard A (hMF hA))
            _ = M.card * (k + 1) := by simp
            _ ≤ (p - 1) * (k + 1) := Nat.mul_le_mul_right (k + 1) hMlt
        have hcover : F ⊆ U.biUnion (fun x => F.filter (fun A => x ∈ A)) := by
          intro A hAF
          have hmeet : ∃ B ∈ M, ¬ Disjoint A B := by
            by_cases hAM : A ∈ M
            · refine ⟨A, hAM, ?_⟩
              intro hdisj
              have hAempty : A = ∅ := by simpa using disjoint_self.mp hdisj
              have hAc := hcard A hAF
              rw [hAempty] at hAc
              simp at hAc
            · exact hMmax A hAF hAM
          obtain ⟨B, hBM, hnotd⟩ := hmeet
          rw [Finset.not_disjoint_iff] at hnotd
          obtain ⟨x, hxA, hxB⟩ := hnotd
          exact Finset.mem_biUnion.mpr
            ⟨x, Finset.mem_biUnion.mpr ⟨B, hBM, hxB⟩, Finset.mem_filter.mpr ⟨hAF, hxA⟩⟩
        have hFsum : F.card ≤ ∑ x ∈ U, (F.filter (fun A => x ∈ A)).card :=
          (Finset.card_le_card hcover).trans Finset.card_biUnion_le
        have hex : ∃ x ∈ U, Nat.factorial k * (p - 1) ^ k < (F.filter (fun A => x ∈ A)).card := by
          by_contra hall
          push Not at hall
          have hbound : F.card ≤ U.card * (Nat.factorial k * (p - 1) ^ k) := by
            calc
              F.card ≤ ∑ x ∈ U, (F.filter (fun A => x ∈ A)).card := hFsum
              _ ≤ ∑ _x ∈ U, (Nat.factorial k * (p - 1) ^ k) :=
                Finset.sum_le_sum (fun x hx => hall x hx)
              _ = U.card * (Nat.factorial k * (p - 1) ^ k) := by simp
          have hbound2 :
              U.card * (Nat.factorial k * (p - 1) ^ k) ≤
                Nat.factorial (k + 1) * (p - 1) ^ (k + 1) := by
            calc
              U.card * (Nat.factorial k * (p - 1) ^ k)
                  ≤ ((p - 1) * (k + 1)) * (Nat.factorial k * (p - 1) ^ k) :=
                    Nat.mul_le_mul_right _ hUcard
              _ = ((k + 1) * Nat.factorial k) * ((p - 1) ^ k * (p - 1)) := by ring
              _ = Nat.factorial (k + 1) * (p - 1) ^ (k + 1) := by
                    rw [Nat.factorial_succ, pow_succ]
          omega
        obtain ⟨x, _, hxbig⟩ := hex
        let Fx : Finset (Finset α) := F.filter (fun A => x ∈ A)
        let G : Finset (Finset α) := Fx.image (fun A => A.erase x)
        have hinj_erase : Set.InjOn (fun A : Finset α => A.erase x) (Fx : Set (Finset α)) := by
          intro A₁ hA₁ A₂ hA₂ heq
          have hx₁ : x ∈ A₁ := (Finset.mem_filter.mp hA₁).2
          have hx₂ : x ∈ A₂ := (Finset.mem_filter.mp hA₂).2
          calc
            A₁ = insert x (A₁.erase x) := (Finset.insert_erase hx₁).symm
            _ = insert x (A₂.erase x) := by dsimp only at heq; rw [heq]
            _ = A₂ := Finset.insert_erase hx₂
        have hGcard : G.card = Fx.card := Finset.card_image_of_injOn hinj_erase
        have hGsize : ∀ B ∈ G, B.card = k := by
          intro B hBG
          obtain ⟨A, hAFx, rfl⟩ := Finset.mem_image.mp hBG
          have hAF : A ∈ F := (Finset.mem_filter.mp hAFx).1
          have hxA : x ∈ A := (Finset.mem_filter.mp hAFx).2
          have hAc := hcard A hAF
          rw [Finset.card_erase_of_mem hxA, hAc]
          omega
        have hGbig : Nat.factorial k * (p - 1) ^ k < G.card := by
          rw [hGcard]
          exact hxbig
        obtain ⟨S', C', hS'G, hS'card, hC'sub, hS'inter⟩ := ih p G hp hGsize hGbig
        have hxnotS' : ∀ B ∈ S', x ∉ B := by
          intro B hBS'
          obtain ⟨A, _, rfl⟩ := Finset.mem_image.mp (hS'G hBS')
          exact Finset.notMem_erase x A
        let S : Finset (Finset α) := S'.image (insert x)
        let C : Finset α := insert x C'
        have hinj_ins : Set.InjOn (insert x) (S' : Set (Finset α)) := by
          intro B₁ hB₁ B₂ hB₂ heq
          have hx₁ : x ∉ B₁ := hxnotS' B₁ hB₁
          have hx₂ : x ∉ B₂ := hxnotS' B₂ hB₂
          calc
            B₁ = (insert x B₁).erase x := (Finset.erase_insert hx₁).symm
            _ = (insert x B₂).erase x := by rw [heq]
            _ = B₂ := Finset.erase_insert hx₂
        refine ⟨S, C, ?_, ?_, ?_, ?_⟩
        · intro A hAS
          obtain ⟨B, hBS', rfl⟩ := Finset.mem_image.mp hAS
          obtain ⟨A₀, hA₀Fx, rfl⟩ := Finset.mem_image.mp (hS'G hBS')
          have hA₀F : A₀ ∈ F := (Finset.mem_filter.mp hA₀Fx).1
          have hxA₀ : x ∈ A₀ := (Finset.mem_filter.mp hA₀Fx).2
          rw [Finset.insert_erase hxA₀]
          exact hA₀F
        · rw [Finset.card_image_of_injOn hinj_ins, hS'card]
        · intro A hAS
          obtain ⟨B, hBS', rfl⟩ := Finset.mem_image.mp hAS
          exact Finset.insert_subset_insert x (hC'sub B hBS')
        · intro A₁ hA₁ A₂ hA₂ hne
          obtain ⟨B₁, hB₁, rfl⟩ := Finset.mem_image.mp hA₁
          obtain ⟨B₂, hB₂, rfl⟩ := Finset.mem_image.mp hA₂
          have hBne : B₁ ≠ B₂ := fun h => hne (by rw [h])
          dsimp only [C]; rw [← hS'inter B₁ hB₁ B₂ hB₂ hBne]; ext y; simp only [Finset.mem_inter, Finset.mem_insert]; tauto

end ErdosRadoSunflower
