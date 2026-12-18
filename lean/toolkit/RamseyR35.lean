import Mathlib

/-!
# Ramsey Bound R(3, 5) ≤ 14 (Greenwood–Gleason 1955) — Row a584390da4df

DMP / PDL IM frame:
- COUNT: 4 stages (degree-partition helper on S.erase v; R(3, 3) ≤ 6;
  R(3, 4) ≤ 9 via a 9-subset reduction and the handshaking parity lemma
  Even (∑ v ∈ S, |T_S(v)|) ruling out 3-regularity on 9 vertices;
  R(3, 5) ≤ 14 by fixing v = 0 with |T| + |F| = 13, giving |T| ≥ 5 or |F| ≥ 9).
- WHY-LINKS: Symmetry c i j = c j i makes the true-edge relation symmetric, so the
  ordered true pairs (u, v) with u ≠ v split into two equal-sized halves u < v and
  v < u, forcing the degree sum to be even (27 is odd). Every vertex in T(v) has
  c v u = true, so a true edge inside T(v) closes a true triangle with v; every
  vertex in F(v) has c v u = false, so a false K_k inside F(v) extends to a false
  K_{k+1} with v.
- TICKS: 4.
- BREAK FIRST: Checked S.card > 9 in ramsey_3_4 (reduced first to a 9-subset via
  Finset.exists_subset_card_eq so the 3-regular sum is always 9 * 3 = 27, never an
  even |S|); checked self-edges (u ≠ v excluded by S.erase v, so diagonal values
  c v v never enter the proof).
-/

namespace RamseyR35

private abbrev HasTrue3 (c : Fin 14 → Fin 14 → Bool) (S : Finset (Fin 14)) : Prop :=
  ∃ a ∈ S, ∃ b ∈ S, ∃ d ∈ S,
    a ≠ b ∧ a ≠ d ∧ b ≠ d ∧ c a b = true ∧ c a d = true ∧ c b d = true

private abbrev HasFalse3 (c : Fin 14 → Fin 14 → Bool) (S : Finset (Fin 14)) : Prop :=
  ∃ a ∈ S, ∃ b ∈ S, ∃ d ∈ S,
    a ≠ b ∧ a ≠ d ∧ b ≠ d ∧ c a b = false ∧ c a d = false ∧ c b d = false

private abbrev HasFalse4 (c : Fin 14 → Fin 14 → Bool) (S : Finset (Fin 14)) : Prop :=
  ∃ a ∈ S, ∃ b ∈ S, ∃ d ∈ S, ∃ e ∈ S,
    a ≠ b ∧ a ≠ d ∧ a ≠ e ∧ b ≠ d ∧ b ≠ e ∧ d ≠ e ∧
    c a b = false ∧ c a d = false ∧ c a e = false ∧
    c b d = false ∧ c b e = false ∧ c d e = false

private lemma exists_three {S : Finset (Fin 14)} (h : 3 ≤ S.card) :
    ∃ a ∈ S, ∃ b ∈ S, ∃ d ∈ S, a ≠ b ∧ a ≠ d ∧ b ≠ d := by
  obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
  have h1 : 0 < (S.erase a).card := by rw [Finset.card_erase_of_mem ha]; omega
  obtain ⟨b, hb⟩ := Finset.card_pos.mp h1
  have h2 : 0 < ((S.erase a).erase b).card := by
    rw [Finset.card_erase_of_mem hb, Finset.card_erase_of_mem ha]; omega
  obtain ⟨d, hd⟩ := Finset.card_pos.mp h2
  simp only [Finset.mem_erase] at hb hd
  exact ⟨a, ha, b, hb.2, d, hd.2.2, hb.1.symm, hd.2.1.symm, hd.1.symm⟩

private lemma exists_four {S : Finset (Fin 14)} (h : 4 ≤ S.card) :
    ∃ a ∈ S, ∃ b ∈ S, ∃ d ∈ S, ∃ e ∈ S,
      a ≠ b ∧ a ≠ d ∧ a ≠ e ∧ b ≠ d ∧ b ≠ e ∧ d ≠ e := by
  obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
  have h1 : 3 ≤ (S.erase a).card := by rw [Finset.card_erase_of_mem ha]; omega
  obtain ⟨b, hb, d, hd, e, he, hbd, hbe, hde⟩ := exists_three h1
  simp only [Finset.mem_erase] at hb hd he
  exact ⟨a, ha, b, hb.2, d, hd.2, e, he.2, hb.1.symm, hd.1.symm, he.1.symm, hbd, hbe, hde⟩

private lemma exists_five {S : Finset (Fin 14)} (h : 5 ≤ S.card) :
    ∃ a ∈ S, ∃ b ∈ S, ∃ d ∈ S, ∃ e ∈ S, ∃ f ∈ S,
      a ≠ b ∧ a ≠ d ∧ a ≠ e ∧ a ≠ f ∧ b ≠ d ∧ b ≠ e ∧ b ≠ f ∧ d ≠ e ∧ d ≠ f ∧ e ≠ f := by
  obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
  have h1 : 4 ≤ (S.erase a).card := by rw [Finset.card_erase_of_mem ha]; omega
  obtain ⟨b, hb, d, hd, e, he, f, hf, hbd, hbe, hbf, hde, hdf, hef⟩ := exists_four h1
  simp only [Finset.mem_erase] at hb hd he hf
  exact ⟨a, ha, b, hb.2, d, hd.2, e, he.2, f, hf.2,
    hb.1.symm, hd.1.symm, he.1.symm, hf.1.symm, hbd, hbe, hbf, hde, hdf, hef⟩

private lemma card_nbr_add (c : Fin 14 → Fin 14 → Bool) (S : Finset (Fin 14))
    {v : Fin 14} (hv : v ∈ S) :
    ((S.erase v).filter (fun u => c v u = true)).card +
    ((S.erase v).filter (fun u => c v u = false)).card = S.card - 1 := by
  have hdisj : Disjoint ((S.erase v).filter (fun u => c v u = true))
      ((S.erase v).filter (fun u => c v u = false)) := by
    rw [Finset.disjoint_left]
    intro u h1 h2
    simp only [Finset.mem_filter] at h1 h2
    rw [h1.2] at h2
    exact Bool.noConfusion h2.2
  have hunion : ((S.erase v).filter (fun u => c v u = true)) ∪
      ((S.erase v).filter (fun u => c v u = false)) = S.erase v := by
    ext u
    simp only [Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro h
      cases hc : c v u
      · exact Or.inr ⟨h, rfl⟩
      · exact Or.inl ⟨h, rfl⟩
  rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_erase_of_mem hv]

private lemma handshaking_even (c : Fin 14 → Fin 14 → Bool) (hc : ∀ i j, c i j = c j i)
    (S : Finset (Fin 14)) :
    Even (∑ v ∈ S, ((S.erase v).filter (fun u => c v u = true)).card) := by
  let E := (S ×ˢ S).filter (fun p => p.1 ≠ p.2 ∧ c p.1 p.2 = true)
  have hsum : ∑ v ∈ S, ((S.erase v).filter (fun u => c v u = true)).card = E.card := by
    have hE : E = S.biUnion (fun v => ((S.erase v).filter (fun u => c v u = true)).image (fun u => (v, u))) := by
      ext ⟨v, u⟩
      simp only [E, Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion, Finset.mem_image,
        Finset.mem_erase, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨hv, hu⟩, hne, hcvu⟩
        exact ⟨v, hv, u, ⟨⟨hne.symm, hu⟩, hcvu⟩, rfl, rfl⟩
      · rintro ⟨w, hw, x, ⟨⟨hne, hx⟩, hcw⟩, rfl, rfl⟩
        exact ⟨⟨hw, hx⟩, hne.symm, hcw⟩
    rw [hE, Finset.card_biUnion]
    · apply Finset.sum_congr rfl
      intro v _
      rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)]
    · intro v₁ _ v₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro p hp₁ hp₂
      simp only [Finset.mem_image] at hp₁ hp₂
      obtain ⟨_, _, rfl⟩ := hp₁
      obtain ⟨_, _, h⟩ := hp₂
      exact hne (Prod.mk.inj h).1.symm
  rw [hsum]
  let E₁ := E.filter (fun p => p.1 < p.2)
  let E₂ := E.filter (fun p => p.2 < p.1)
  have hpart : E.card = E₁.card + E₂.card := by
    have hdisj : Disjoint E₁ E₂ := by
      rw [Finset.disjoint_left]
      intro p h1 h2
      simp only [E₁, E₂, Finset.mem_filter] at h1 h2
      exact lt_asymm h1.2 h2.2
    have hunion : E₁ ∪ E₂ = E := by
      ext p
      simp only [E₁, E₂, E, Finset.mem_union, Finset.mem_filter, Finset.mem_product]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro h
        rcases lt_trichotomy p.1 p.2 with hlt | heq | hgt
        · exact Or.inl ⟨h, hlt⟩
        · exact absurd heq h.2.1
        · exact Or.inr ⟨h, hgt⟩
    rw [← hunion, Finset.card_union_of_disjoint hdisj]
  have heq : E₁.card = E₂.card := by
    apply Finset.card_bij (fun p _ => (p.2, p.1))
    · intro p hp
      simp only [E₁, E₂, E, Finset.mem_filter, Finset.mem_product] at hp ⊢
      exact ⟨⟨⟨hp.1.1.2, hp.1.1.1⟩, hp.1.2.1.symm, by rw [hc]; exact hp.1.2.2⟩, hp.2⟩
    · intro p₁ _ p₂ _ h
      exact Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1
    · intro p hp
      refine ⟨(p.2, p.1), ?_, by simp⟩
      simp only [E₁, E₂, E, Finset.mem_filter, Finset.mem_product] at hp ⊢
      exact ⟨⟨⟨hp.1.1.2, hp.1.1.1⟩, hp.1.2.1.symm, by rw [hc]; exact hp.1.2.2⟩, hp.2⟩
  rw [hpart, heq]
  exact ⟨E₂.card, rfl⟩

private lemma ramsey_3_3 (c : Fin 14 → Fin 14 → Bool)
    (S : Finset (Fin 14)) (hS : 6 ≤ S.card) :
    HasTrue3 c S ∨ HasFalse3 c S := by
  obtain ⟨v, hv⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
  let T := (S.erase v).filter (fun u => c v u = true)
  let F := (S.erase v).filter (fun u => c v u = false)
  have hsum : T.card + F.card = S.card - 1 := card_nbr_add c S hv
  by_cases hT : 3 ≤ T.card
  · obtain ⟨a, ha, b, hb, d, hd, hab, had, hbd⟩ := exists_three hT
    simp only [T, Finset.mem_filter, Finset.mem_erase] at ha hb hd
    cases h1 : c a b
    · cases h2 : c a d
      · cases h3 : c b d
        · exact Or.inr ⟨a, ha.1.2, b, hb.1.2, d, hd.1.2, hab, had, hbd, h1, h2, h3⟩
        · exact Or.inl ⟨v, hv, b, hb.1.2, d, hd.1.2, hb.1.1.symm, hd.1.1.symm, hbd, hb.2, hd.2, h3⟩
      · exact Or.inl ⟨v, hv, a, ha.1.2, d, hd.1.2, ha.1.1.symm, hd.1.1.symm, had, ha.2, hd.2, h2⟩
    · exact Or.inl ⟨v, hv, a, ha.1.2, b, hb.1.2, ha.1.1.symm, hb.1.1.symm, hab, ha.2, hb.2, h1⟩
  · have hF : 3 ≤ F.card := by omega
    obtain ⟨a, ha, b, hb, d, hd, hab, had, hbd⟩ := exists_three hF
    simp only [F, Finset.mem_filter, Finset.mem_erase] at ha hb hd
    cases h1 : c a b
    · exact Or.inr ⟨v, hv, a, ha.1.2, b, hb.1.2, ha.1.1.symm, hb.1.1.symm, hab, ha.2, hb.2, h1⟩
    · cases h2 : c a d
      · exact Or.inr ⟨v, hv, a, ha.1.2, d, hd.1.2, ha.1.1.symm, hd.1.1.symm, had, ha.2, hd.2, h2⟩
      · cases h3 : c b d
        · exact Or.inr ⟨v, hv, b, hb.1.2, d, hd.1.2, hb.1.1.symm, hd.1.1.symm, hbd, hb.2, hd.2, h3⟩
        · exact Or.inl ⟨a, ha.1.2, b, hb.1.2, d, hd.1.2, hab, had, hbd, h1, h2, h3⟩

private lemma ramsey_3_4 (c : Fin 14 → Fin 14 → Bool) (hc : ∀ i j, c i j = c j i)
    (S₀ : Finset (Fin 14)) (hS₀ : 9 ≤ S₀.card) :
    HasTrue3 c S₀ ∨ HasFalse4 c S₀ := by
  obtain ⟨S, hsub, hScard⟩ := Finset.exists_subset_card_eq hS₀
  suffices h : HasTrue3 c S ∨ HasFalse4 c S by
    rcases h with ⟨a, ha, b, hb, d, hd, rest⟩ | ⟨a, ha, b, hb, d, hd, e, he, rest⟩
    · exact Or.inl ⟨a, hsub ha, b, hsub hb, d, hsub hd, rest⟩
    · exact Or.inr ⟨a, hsub ha, b, hsub hb, d, hsub hd, e, hsub he, rest⟩
  by_cases hT : ∃ v ∈ S, 4 ≤ ((S.erase v).filter (fun u => c v u = true)).card
  · obtain ⟨v, hv, hTv⟩ := hT
    obtain ⟨a, ha, b, hb, d, hd, e, he, hab, had, hae, hbd, hbe, hde⟩ := exists_four hTv
    simp only [Finset.mem_filter, Finset.mem_erase] at ha hb hd he
    cases h1 : c a b
    · cases h2 : c a d
      · cases h3 : c a e
        · cases h4 : c b d
          · cases h5 : c b e
            · cases h6 : c d e
              · exact Or.inr ⟨a, ha.1.2, b, hb.1.2, d, hd.1.2, e, he.1.2,
                  hab, had, hae, hbd, hbe, hde, h1, h2, h3, h4, h5, h6⟩
              · exact Or.inl ⟨v, hv, d, hd.1.2, e, he.1.2, hd.1.1.symm, he.1.1.symm, hde, hd.2, he.2, h6⟩
            · exact Or.inl ⟨v, hv, b, hb.1.2, e, he.1.2, hb.1.1.symm, he.1.1.symm, hbe, hb.2, he.2, h5⟩
          · exact Or.inl ⟨v, hv, b, hb.1.2, d, hd.1.2, hb.1.1.symm, hd.1.1.symm, hbd, hb.2, hd.2, h4⟩
        · exact Or.inl ⟨v, hv, a, ha.1.2, e, he.1.2, ha.1.1.symm, he.1.1.symm, hae, ha.2, he.2, h3⟩
      · exact Or.inl ⟨v, hv, a, ha.1.2, d, hd.1.2, ha.1.1.symm, hd.1.1.symm, had, ha.2, hd.2, h2⟩
    · exact Or.inl ⟨v, hv, a, ha.1.2, b, hb.1.2, ha.1.1.symm, hb.1.1.symm, hab, ha.2, hb.2, h1⟩
  · by_cases hF : ∃ v ∈ S, 6 ≤ ((S.erase v).filter (fun u => c v u = false)).card
    · obtain ⟨v, hv, hFv⟩ := hF
      let F := (S.erase v).filter (fun u => c v u = false)
      rcases ramsey_3_3 c F hFv with ⟨a, ha, b, hb, d, hd, rest⟩ | ⟨a, ha, b, hb, d, hd, hab, had, hbd, h1, h2, h3⟩
      · simp only [F, Finset.mem_filter, Finset.mem_erase] at ha hb hd
        exact Or.inl ⟨a, ha.1.2, b, hb.1.2, d, hd.1.2, rest⟩
      · simp only [F, Finset.mem_filter, Finset.mem_erase] at ha hb hd
        exact Or.inr ⟨v, hv, a, ha.1.2, b, hb.1.2, d, hd.1.2,
          ha.1.1.symm, hb.1.1.symm, hd.1.1.symm, hab, had, hbd,
          ha.2, hb.2, hd.2, h1, h2, h3⟩
    · exfalso
      have hreg : ∀ v ∈ S, ((S.erase v).filter (fun u => c v u = true)).card = 3 := by
        intro v hv
        have hsum := card_nbr_add c S hv
        have h1 : ¬ (4 ≤ ((S.erase v).filter (fun u => c v u = true)).card) := fun h => hT ⟨v, hv, h⟩
        have h2 : ¬ (6 ≤ ((S.erase v).filter (fun u => c v u = false)).card) := fun h => hF ⟨v, hv, h⟩
        omega
      have heven := handshaking_even c hc S
      rw [Finset.sum_congr rfl hreg, Finset.sum_const, hScard] at heven
      norm_num at heven

theorem t_a584390da4df :
    ∀ c : Fin 14 → Fin 14 → Bool, (∀ i j, c i j = c j i) →
      (∃ a b d : Fin 14, a ≠ b ∧ a ≠ d ∧ b ≠ d ∧
        c a b = true ∧ c a d = true ∧ c b d = true) ∨
      (∃ a b d e f : Fin 14,
        a ≠ b ∧ a ≠ d ∧ a ≠ e ∧ a ≠ f ∧ b ≠ d ∧ b ≠ e ∧ b ≠ f ∧ d ≠ e ∧ d ≠ f ∧ e ≠ f ∧
        c a b = false ∧ c a d = false ∧ c a e = false ∧ c a f = false ∧
        c b d = false ∧ c b e = false ∧ c b f = false ∧
        c d e = false ∧ c d f = false ∧ c e f = false) := by
  intro c hc
  let v : Fin 14 := 0
  let S : Finset (Fin 14) := Finset.univ
  have hv : v ∈ S := Finset.mem_univ v
  let T := (S.erase v).filter (fun u => c v u = true)
  let F := (S.erase v).filter (fun u => c v u = false)
  have hsum : T.card + F.card = 13 := by
    have h := card_nbr_add c S hv
    simpa [S] using h
  by_cases hT : 5 ≤ T.card
  · obtain ⟨a, ha, b, hb, d, hd, e, he, f, hf,
      hab, had, hae, haf, hbd, hbe, hbf, hde, hdf, hef⟩ := exists_five hT
    simp only [T, Finset.mem_filter, Finset.mem_erase] at ha hb hd he hf
    cases h1 : c a b
    · cases h2 : c a d
      · cases h3 : c a e
        · cases h4 : c a f
          · cases h5 : c b d
            · cases h6 : c b e
              · cases h7 : c b f
                · cases h8 : c d e
                  · cases h9 : c d f
                    · cases h10 : c e f
                      · exact Or.inr ⟨a, b, d, e, f,
                          hab, had, hae, haf, hbd, hbe, hbf, hde, hdf, hef,
                          h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
                      · exact Or.inl ⟨v, e, f, he.1.1.symm, hf.1.1.symm, hef, he.2, hf.2, h10⟩
                    · exact Or.inl ⟨v, d, f, hd.1.1.symm, hf.1.1.symm, hdf, hd.2, hf.2, h9⟩
                  · exact Or.inl ⟨v, d, e, hd.1.1.symm, he.1.1.symm, hde, hd.2, he.2, h8⟩
                · exact Or.inl ⟨v, b, f, hb.1.1.symm, hf.1.1.symm, hbf, hb.2, hf.2, h7⟩
              · exact Or.inl ⟨v, b, e, hb.1.1.symm, he.1.1.symm, hbe, hb.2, he.2, h6⟩
            · exact Or.inl ⟨v, b, d, hb.1.1.symm, hd.1.1.symm, hbd, hb.2, hd.2, h5⟩
          · exact Or.inl ⟨v, a, f, ha.1.1.symm, hf.1.1.symm, haf, ha.2, hf.2, h4⟩
        · exact Or.inl ⟨v, a, e, ha.1.1.symm, he.1.1.symm, hae, ha.2, he.2, h3⟩
      · exact Or.inl ⟨v, a, d, ha.1.1.symm, hd.1.1.symm, had, ha.2, hd.2, h2⟩
    · exact Or.inl ⟨v, a, b, ha.1.1.symm, hb.1.1.symm, hab, ha.2, hb.2, h1⟩
  · have hF : 9 ≤ F.card := by omega
    rcases ramsey_3_4 c hc F hF with
      ⟨a, _, b, _, d, _, rest⟩ |
      ⟨a, ha, b, hb, d, hd, e, he, hab, had, hae, hbd, hbe, hde, h1, h2, h3, h4, h5, h6⟩
    · exact Or.inl ⟨a, b, d, rest⟩
    · simp only [F, Finset.mem_filter, Finset.mem_erase] at ha hb hd he
      exact Or.inr ⟨v, a, b, d, e,
        ha.1.1.symm, hb.1.1.symm, hd.1.1.symm, he.1.1.symm,
        hab, had, hae, hbd, hbe, hde,
        ha.2, hb.2, hd.2, he.2, h1, h2, h3, h4, h5, h6⟩

end RamseyR35

#print axioms RamseyR35.t_a584390da4df
