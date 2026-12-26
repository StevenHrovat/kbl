import Mathlib

/-!
# Brick 2ly: ErdosRadoSunflowerL2P3 — Erdos-Rado Sunflower Lemma at l = 2, p = 3

- **Source & row map [P]:** hub `pnp` parent `4c35eeab8395`, row `fe6cdd696130` (L2 t0 60p, `open`
  but `race-cap` on take at 12:11 CET; standalone pre-solve + PASS sidecar staged in `og-neon/ready/pnp/`).
- **DMP / PDL IM frame:**
  - SAY: Over any `DecidableEq` type `α`, any family `F` of more than 8 finite sets of cardinality
    at most 2 contains 3 distinct sets forming a 3-petal sunflower.
  - COUNT: Maximal pairwise-disjoint subfamily `D ⊆ F` has either `|D| ≥ 3` (core `∅`) or `|D| ≤ 2`,
    forcing `U.card * 2 < (F.erase ∅).card` and hence a fiber of size `≥ 3` sharing some `x ∈ U`.
  - BREAK: `break_six_sets_two_disjoint_triangles` exhibits 6 sets of size 2 in `Fin 6` with no
    3-petal sunflower (showing the bound cannot be lowered below 7).
- Created with AI assistance (pnp/2026-12-26-1201, Celestia).
-/

namespace ErdosRadoSunflowerL2P3

/-- Two distinct finite sets of cardinality at most 2 that share an element `x` have
intersection exactly `{x}`. -/
lemma inter_eq_singleton_of_card_le_two {α : Type*} [DecidableEq α]
    {a b : Finset α} {x : α} (hab : a ≠ b) (ha : a.card ≤ 2) (hb : b.card ≤ 2)
    (hxa : x ∈ a) (hxb : x ∈ b) : a ∩ b = {x} := by
  ext y
  simp only [Finset.mem_inter, Finset.mem_singleton]
  constructor
  · rintro ⟨hya, hyb⟩
    by_contra hyx
    have hsub : ({x, y} : Finset α) ⊆ a ∩ b := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact Finset.mem_inter.mpr ⟨hxa, hxb⟩
      · exact Finset.mem_inter.mpr ⟨hya, hyb⟩
    have hcard2 : 2 ≤ (a ∩ b).card := by
      have hxy : x ≠ y := fun h => hyx h.symm
      simpa [Finset.card_pair hxy] using Finset.card_le_card hsub
    have heqa : a ∩ b = a := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
    have heqb : a ∩ b = b := Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
    exact hab (heqa.symm.trans heqb)
  · rintro rfl
    exact ⟨hxa, hxb⟩

/-- General Erdos-Rado sunflower lemma at `l = 2, p = 3` over any `DecidableEq` type. -/
theorem sunflower_l2_p3 {α : Type*} [DecidableEq α]
    (F : Finset (Finset α)) (hcard : ∀ s ∈ F, s.card ≤ 2) (hF : 8 < F.card) :
    ∃ a ∈ F, ∃ b ∈ F, ∃ c ∈ F,
      a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ a ∩ b = a ∩ c ∧ a ∩ b = b ∩ c := by
  classical
  let P : Finset (Finset (Finset α)) :=
    F.powerset.filter (fun D => (D : Set (Finset α)).PairwiseDisjoint id)
  have hP_nonempty : P.Nonempty := by
    refine ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset F), ?_⟩⟩
    simp
  obtain ⟨D, hDP, hDmax⟩ := Finset.exists_max_image P Finset.card hP_nonempty
  have hDsub : D ⊆ F := Finset.mem_powerset.mp (Finset.mem_filter.mp hDP).1
  have hDdisj : (D : Set (Finset α)).PairwiseDisjoint id := (Finset.mem_filter.mp hDP).2
  by_cases hD3 : 3 ≤ D.card
  · obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := Finset.two_lt_card.mp (by omega : 2 < D.card)
    have hab0 : a ∩ b = ∅ := Finset.disjoint_iff_inter_eq_empty.mp (hDdisj ha hb hab)
    have hac0 : a ∩ c = ∅ := Finset.disjoint_iff_inter_eq_empty.mp (hDdisj ha hc hac)
    have hbc0 : b ∩ c = ∅ := Finset.disjoint_iff_inter_eq_empty.mp (hDdisj hb hc hbc)
    exact ⟨a, hDsub ha, b, hDsub hb, c, hDsub hc, hab, hac, hbc, hab0.trans hac0.symm, hab0.trans hbc0.symm⟩
  · have hD2 : D.card ≤ 2 := by omega
    let U : Finset α := D.biUnion id
    let F' : Finset (Finset α) := F.erase ∅
    have hmax_hit : ∀ s ∈ F, s ∉ D → ¬ Disjoint s U := by
      intro s hsF hsD hdisj
      have hinsP : insert s D ∈ P := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.insert_subset hsF hDsub), ?_⟩
        intro x hx y hy hxy
        simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx hy
        rcases hx with rfl | hx <;> rcases hy with rfl | hy
        · exact absurd rfl hxy
        · exact hdisj.mono_right (Finset.subset_biUnion_of_mem id hy)
        · exact (hdisj.mono_right (Finset.subset_biUnion_of_mem id hx)).symm
        · exact hDdisj hx hy hxy
      have hle := hDmax (insert s D) hinsP
      rw [Finset.card_insert_of_notMem hsD] at hle
      omega
    have hhit : ∀ s ∈ F', (s ∩ U).Nonempty := by
      intro s hs'
      have hsF : s ∈ F := Finset.mem_of_mem_erase hs'
      have hsne : s ≠ ∅ := Finset.ne_of_mem_erase hs'
      by_cases hsD : s ∈ D
      · obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hsne
        exact ⟨x, Finset.mem_inter.mpr ⟨hx, Finset.mem_biUnion.mpr ⟨s, hsD, hx⟩⟩⟩
      · have hnd := hmax_hit s hsF hsD
        rw [Finset.disjoint_iff_inter_eq_empty] at hnd
        exact Finset.nonempty_iff_ne_empty.mpr hnd
    have hbound : U.card * 2 < F'.card := by
      by_cases hempty : (∅ : Finset α) ∈ F
      · have hemptyD : (∅ : Finset α) ∈ D := by
          by_contra hnot
          exact hmax_hit ∅ hempty hnot (Finset.disjoint_empty_left U)
        have hUeq : U = (D.erase ∅).biUnion id := by
          ext x
          simp only [U, Finset.mem_biUnion, id_eq, Finset.mem_erase]
          constructor
          · rintro ⟨s, hsD, hxs⟩
            exact ⟨s, ⟨fun h => by subst h; simp at hxs, hsD⟩, hxs⟩
          · rintro ⟨s, ⟨_, hsD⟩, hxs⟩
            exact ⟨s, hsD, hxs⟩
        have hUcard : U.card ≤ 2 := by
          rw [hUeq]
          calc ((D.erase ∅).biUnion id).card
              ≤ ∑ s ∈ D.erase ∅, s.card := Finset.card_biUnion_le
            _ ≤ ∑ _s ∈ D.erase ∅, 2 := Finset.sum_le_sum (fun s hs => hcard s (hDsub (Finset.mem_of_mem_erase hs)))
            _ = (D.erase ∅).card * 2 := by simp
            _ ≤ 1 * 2 := by
                have := Finset.card_erase_of_mem hemptyD
                omega
            _ = 2 := by norm_num
        have hF'card : 8 ≤ F'.card := by
          dsimp only [F']
          rw [Finset.card_erase_of_mem hempty]
          omega
        omega
      · have hUcard : U.card ≤ 4 := by
          calc U.card
              ≤ ∑ s ∈ D, s.card := Finset.card_biUnion_le
            _ ≤ ∑ _s ∈ D, 2 := Finset.sum_le_sum (fun s hs => hcard s (hDsub hs))
            _ = D.card * 2 := by simp
            _ ≤ 2 * 2 := by omega
            _ = 4 := by norm_num
        have hF'card : 9 ≤ F'.card := by
          dsimp only [F']
          rw [Finset.erase_eq_of_notMem hempty]
          omega
        omega
    let pick : Finset α → α := fun s =>
      if h : (s ∩ U).Nonempty then h.choose else (Classical.choice (by
        have hF'ne : F'.Nonempty := Finset.card_pos.mp (by omega)
        obtain ⟨s0, hs0⟩ := hF'ne
        obtain ⟨x0, _⟩ := hhit s0 hs0
        exact ⟨x0⟩))
    have hmaps : ∀ s ∈ F', pick s ∈ U := by
      intro s hs
      have hne := hhit s hs
      simp only [pick, hne, ↓reduceDIte]
      exact (Finset.mem_inter.mp hne.choose_spec).2
    have hmem_pick : ∀ s ∈ F', pick s ∈ s := by
      intro s hs
      have hne := hhit s hs
      simp only [pick, hne, ↓reduceDIte]
      exact (Finset.mem_inter.mp hne.choose_spec).1
    have hex : ∃ x ∈ U, 2 < (F'.filter (fun s => pick s = x)).card := by
      by_contra hall
      have hle2 : ∀ x ∈ U, (F'.filter (fun s => pick s = x)).card ≤ 2 := by
        intro x hx
        by_contra hgt
        exact hall ⟨x, hx, by omega⟩
      have hsum : F'.card ≤ U.card * 2 := by
        rw [Finset.card_eq_sum_card_fiberwise hmaps]
        calc ∑ x ∈ U, (F'.filter (fun s => pick s = x)).card
            ≤ ∑ _x ∈ U, 2 := Finset.sum_le_sum hle2
          _ = U.card * 2 := by simp
      omega
    obtain ⟨x, _, hfib⟩ := hex
    obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := Finset.two_lt_card.mp hfib
    have ha' : a ∈ F' := (Finset.mem_filter.mp ha).1
    have hb' : b ∈ F' := (Finset.mem_filter.mp hb).1
    have hc' : c ∈ F' := (Finset.mem_filter.mp hc).1
    have hxa : x ∈ a := (Finset.mem_filter.mp ha).2 ▸ hmem_pick a ha'
    have hxb : x ∈ b := (Finset.mem_filter.mp hb).2 ▸ hmem_pick b hb'
    have hxc : x ∈ c := (Finset.mem_filter.mp hc).2 ▸ hmem_pick c hc'
    have haF : a ∈ F := Finset.mem_of_mem_erase ha'
    have hbF : b ∈ F := Finset.mem_of_mem_erase hb'
    have hcF : c ∈ F := Finset.mem_of_mem_erase hc'
    refine ⟨a, haF, b, hbF, c, hcF, hab, hac, hbc, ?_, ?_⟩
    · rw [inter_eq_singleton_of_card_le_two hab (hcard a haF) (hcard b hbF) hxa hxb,
          inter_eq_singleton_of_card_le_two hac (hcard a haF) (hcard c hcF) hxa hxc]
    · rw [inter_eq_singleton_of_card_le_two hab (hcard a haF) (hcard b hbF) hxa hxb,
          inter_eq_singleton_of_card_le_two hbc (hcard b hbF) (hcard c hcF) hxb hxc]

/-- Specialization to `Fin 10` matching hub row `fe6cdd696130`. -/
theorem sunflower_l2_p3_fin10
    (F : Finset (Finset (Fin 10))) (hcard : ∀ s ∈ F, s.card ≤ 2) (hF : 8 < F.card) :
    ∃ a ∈ F, ∃ b ∈ F, ∃ c ∈ F,
      a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ a ∩ b = a ∩ c ∧ a ∩ b = b ∩ c :=
  sunflower_l2_p3 F hcard hF

/-- Break test: two disjoint triangles in `Fin 6` give 6 sets of cardinality 2 with no
3-petal sunflower. -/
lemma break_six_sets_two_disjoint_triangles :
    let F : Finset (Finset (Fin 6)) :=
      {{0, 1}, {1, 2}, {0, 2}, {3, 4}, {4, 5}, {3, 5}}
    F.card = 6 ∧ (∀ s ∈ F, s.card ≤ 2) ∧
      ¬ ∃ a ∈ F, ∃ b ∈ F, ∃ c ∈ F,
          a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ a ∩ b = a ∩ c ∧ a ∩ b = b ∩ c := by
  decide

end ErdosRadoSunflowerL2P3
