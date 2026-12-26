import Mathlib

/-!
# KBL Lean Toolkit 2lz: 3-Petal Sunflower Per-Pluck Negative Error Bound & Sharpness

Companion to 2ly (`ErdosRadoSunflowerL2P3.lean`) for hub `pnp` parent `4c35eeab8395`:
- `sunflower_pluck_neg_errors_le`: for any `n : ℕ` and any 3-petal sunflower
  `a, b, c : Finset (Fin n)` of sets of cardinality `≤ 2`, at most `2 ^ (n - 3)`
  2-colorings `col : Fin n → Fin 2` are injective on the core `a ∩ b` yet non-injective
  on each of `a, b, c`.
- `sunflower_pluck_neg_errors_fin10`: specialization to `Fin 10` (`≤ 128`, hub row `befc1b82efa8`).
- `sunflower_pluck_sharpness_fin10`: exact sharpness witness on `{0,1}, {2,3}, {4,5}` (`= 128`,
  hub row `3f4857d9102b`).
- `threshold_complement_obstruction`: general integer linear threshold obstruction over any
  `Fintype α` (hub row `b30591deddd5`, parent `426658abad9b`).
- `break_two_petals_exceeds_128`: break test showing 2 disjoint pairs allow `256 > 128`
  monochromatic colorings on `Fin 10`.

Mathlib only; no hub imports. Created with AI assistance (hunt/2026-12-26-1244, Celestia).
-/

namespace KBL.SunflowerPluckErrorBound

private lemma exists_two_of_not_injOn {α β : Type*} {s : Finset α} {f : α → β}
    (h : ¬ ∀ x ∈ s, ∀ y ∈ s, f x = f y → x = y) :
    ∃ x ∈ s, ∃ y ∈ s, x ≠ y ∧ f x = f y := by
  push Not at h
  rcases h with ⟨x, hx, y, hy, hxy, hne⟩
  exact ⟨x, hx, y, hy, hne, hxy⟩

private lemma card_eq_two_of_not_injOn {α β : Type*} {s : Finset α} {f : α → β}
    (hs : s.card ≤ 2) (h : ¬ ∀ x ∈ s, ∀ y ∈ s, f x = f y → x = y) :
    s.card = 2 := by
  rcases exists_two_of_not_injOn h with ⟨x, hx, y, hy, hne, _⟩
  have h2 : 2 ≤ s.card := Finset.one_lt_card.mpr ⟨x, hx, y, hy, hne⟩
  omega

private lemma sdiff_nonempty_of_ne_card_le_two {α : Type*} [DecidableEq α] {a b : Finset α}
    (ha : a.card = 2) (hb : b.card ≤ 2) (hne : a ≠ b) :
    (a \ (a ∩ b)).Nonempty := by
  by_contra h
  rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at h
  have hab : a ⊆ b := fun x hx => (Finset.mem_inter.mp (h hx)).2
  have hcard : a.card = b.card := le_antisymm (Finset.card_le_card hab) (by omega)
  exact hne (Finset.eq_of_subset_of_card_le hab (by omega))

private lemma exists_partner_outside {α : Type*} [DecidableEq α] {a K : Finset α} {p : α}
    (ha : a.card = 2) (hp : p ∈ a \ K) :
    ∃ x ∈ a, x ≠ p ∧ ∀ y ∈ a, y = p ∨ y = x := by
  rcases Finset.card_eq_two.mp ha with ⟨u, v, huv, rfl⟩
  have hpmem : p ∈ ({u, v} : Finset α) := (Finset.mem_sdiff.mp hp).1
  simp only [Finset.mem_insert, Finset.mem_singleton] at hpmem
  rcases hpmem with rfl | rfl
  · refine ⟨v, by simp, huv.symm, fun y hy => ?_⟩
    simpa using hy
  · refine ⟨u, by simp, huv, fun y hy => ?_⟩
    rcases by simpa using hy with rfl | rfl
    · exact Or.inr rfl
    · exact Or.inl rfl

/-- General 3-petal sunflower per-pluck negative error bound on `Fin n`. -/
theorem sunflower_pluck_neg_errors_le {n : ℕ}
    (a b c : Finset (Fin n)) (ha : a.card ≤ 2) (hb : b.card ≤ 2) (hc : c.card ≤ 2)
    (hab : a ≠ b) (hac : a ≠ c) (_hbc : b ≠ c)
    (hKac : a ∩ b = a ∩ c) (hKbc : a ∩ b = b ∩ c) :
    (Finset.univ.filter (fun col : Fin n → Fin 2 =>
      (∀ x ∈ a ∩ b, ∀ y ∈ a ∩ b, col x = col y → x = y) ∧
      ¬ (∀ x ∈ a, ∀ y ∈ a, col x = col y → x = y) ∧
      ¬ (∀ x ∈ b, ∀ y ∈ b, col x = col y → x = y) ∧
      ¬ (∀ x ∈ c, ∀ y ∈ c, col x = col y → x = y))).card ≤ 2 ^ (n - 3) := by
  set S := Finset.univ.filter (fun col : Fin n → Fin 2 =>
    (∀ x ∈ a ∩ b, ∀ y ∈ a ∩ b, col x = col y → x = y) ∧
    ¬ (∀ x ∈ a, ∀ y ∈ a, col x = col y → x = y) ∧
    ¬ (∀ x ∈ b, ∀ y ∈ b, col x = col y → x = y) ∧
    ¬ (∀ x ∈ c, ∀ y ∈ c, col x = col y → x = y))
  by_cases hS : S.Nonempty
  · rcases hS with ⟨col0, hcol0⟩
    have hcol0' := (Finset.mem_filter.mp hcol0).2
    have ha2 : a.card = 2 := card_eq_two_of_not_injOn ha hcol0'.2.1
    have hb2 : b.card = 2 := card_eq_two_of_not_injOn hb hcol0'.2.2.1
    have hc2 : c.card = 2 := card_eq_two_of_not_injOn hc hcol0'.2.2.2
    set K := a ∩ b
    have hpa_ne : (a \ K).Nonempty := sdiff_nonempty_of_ne_card_le_two ha2 hb hab
    have hpb_ne : (b \ K).Nonempty := by
      have : b ∩ a = K := Finset.inter_comm b a
      rw [← this]
      exact sdiff_nonempty_of_ne_card_le_two hb2 ha hab.symm
    have hpc_ne : (c \ K).Nonempty := by
      have : c ∩ a = K := by rw [Finset.inter_comm, hKac]
      rw [← this]
      exact sdiff_nonempty_of_ne_card_le_two hc2 ha hac.symm
    rcases hpa_ne with ⟨pa, hpa⟩
    rcases hpb_ne with ⟨pb, hpb⟩
    rcases hpc_ne with ⟨pc, hpc⟩
    have hpa_a : pa ∈ a := (Finset.mem_sdiff.mp hpa).1
    have hpa_nK : pa ∉ K := (Finset.mem_sdiff.mp hpa).2
    have hpb_b : pb ∈ b := (Finset.mem_sdiff.mp hpb).1
    have hpb_nK : pb ∉ K := (Finset.mem_sdiff.mp hpb).2
    have hpc_c : pc ∈ c := (Finset.mem_sdiff.mp hpc).1
    have hpc_nK : pc ∉ K := (Finset.mem_sdiff.mp hpc).2
    have hpab : pa ≠ pb := fun h => hpa_nK (Finset.mem_inter.mpr ⟨hpa_a, h ▸ hpb_b⟩)
    have hpac : pa ≠ pc := fun h => hpa_nK (hKac ▸ Finset.mem_inter.mpr ⟨hpa_a, h ▸ hpc_c⟩)
    have hpbc : pb ≠ pc := fun h => hpb_nK (hKbc ▸ Finset.mem_inter.mpr ⟨hpb_b, h ▸ hpc_c⟩)
    rcases exists_partner_outside ha2 hpa with ⟨xa, hxa_a, hxa_ne, ha_cases⟩
    rcases exists_partner_outside hb2 hpb with ⟨xb, hxb_b, hxb_ne, hb_cases⟩
    rcases exists_partner_outside hc2 hpc with ⟨xc, hxc_c, hxc_ne, hc_cases⟩
    have hxa_not : xa ∉ ({pa, pb, pc} : Finset (Fin n)) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      refine ⟨hxa_ne, fun h => hpb_nK (Finset.mem_inter.mpr ⟨h ▸ hxa_a, hpb_b⟩),
        fun h => hpc_nK (hKac ▸ Finset.mem_inter.mpr ⟨h ▸ hxa_a, hpc_c⟩)⟩
    have hxb_not : xb ∉ ({pa, pb, pc} : Finset (Fin n)) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      refine ⟨fun h => hpa_nK (Finset.mem_inter.mpr ⟨hpa_a, h ▸ hxb_b⟩), hxb_ne,
        fun h => hpc_nK (hKbc ▸ Finset.mem_inter.mpr ⟨h ▸ hxb_b, hpc_c⟩)⟩
    have hxc_not : xc ∉ ({pa, pb, pc} : Finset (Fin n)) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      refine ⟨fun h => hpa_nK (hKac ▸ Finset.mem_inter.mpr ⟨hpa_a, h ▸ hxc_c⟩),
        fun h => hpb_nK (hKbc ▸ Finset.mem_inter.mpr ⟨hpb_b, h ▸ hxc_c⟩), hxc_ne⟩
    set P : Finset (Fin n) := {pa, pb, pc}
    have hP_card : P.card = 3 := by
      simp [P, hpab, hpac, hpbc]
    set R := {i : Fin n // i ∉ P}
    let restrict : (Fin n → Fin 2) → (R → Fin 2) := fun col i => col i.1
    have hinj : Set.InjOn restrict (S : Set (Fin n → Fin 2)) := by
      intro col1 h1 col2 h2 heq
      have h1' := (Finset.mem_filter.mp h1).2
      have h2' := (Finset.mem_filter.mp h2).2
      have eq_on_R : ∀ i, i ∉ P → col1 i = col2 i := fun i hi => congr_fun heq ⟨i, hi⟩
      have col_pair : ∀ (col : Fin n → Fin 2) (s : Finset (Fin n)) (p x : Fin n),
          (∀ y ∈ s, y = p ∨ y = x) →
          ¬ (∀ u ∈ s, ∀ v ∈ s, col u = col v → u = v) →
          col p = col x := by
        intro col s p x hcases hninj
        rcases exists_two_of_not_injOn hninj with ⟨u, hu, v, hv, huv, hcol⟩
        rcases hcases u hu with rfl | rfl <;> rcases hcases v hv with rfl | rfl
        · exact (huv rfl).elim
        · exact hcol
        · exact hcol.symm
        · exact (huv rfl).elim
      funext i
      by_cases hi : i ∈ P
      · simp only [P, Finset.mem_insert, Finset.mem_singleton] at hi
        rcases hi with hi | hi | hi
        · rw [hi, col_pair col1 a pa xa ha_cases h1'.2.1, col_pair col2 a pa xa ha_cases h2'.2.1]
          exact eq_on_R xa hxa_not
        · rw [hi, col_pair col1 b pb xb hb_cases h1'.2.2.1, col_pair col2 b pb xb hb_cases h2'.2.2.1]
          exact eq_on_R xb hxb_not
        · rw [hi, col_pair col1 c pc xc hc_cases h1'.2.2.2, col_pair col2 c pc xc hc_cases h2'.2.2.2]
          exact eq_on_R xc hxc_not
      · exact eq_on_R i hi
    have hle : S.card ≤ Fintype.card (R → Fin 2) := by
      calc S.card = (S.image restrict).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ Fintype.card (R → Fin 2) := Finset.card_le_univ _
    have hR_card : Fintype.card R = n - 3 := by
      have : Fintype.card R = (Finset.univ \ P).card := by
        rw [Fintype.card_subtype]
        congr 1
        ext i
        simp
      rw [this, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hP_card]
    have hfun : Fintype.card (R → Fin 2) = 2 ^ (n - 3) := by
      rw [Fintype.card_fun, hR_card, Fintype.card_fin]
    omega
  · rw [Finset.not_nonempty_iff_eq_empty.mp hS]
    simp

/-- Specialization to `Fin 10` (`≤ 128`), matching hub `pnp` row `befc1b82efa8`. -/
theorem sunflower_pluck_neg_errors_fin10
    (a b c : Finset (Fin 10)) (ha : a.card ≤ 2) (hb : b.card ≤ 2) (hc : c.card ≤ 2)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hKac : a ∩ b = a ∩ c) (hKbc : a ∩ b = b ∩ c) :
    (Finset.univ.filter (fun col : Fin 10 → Fin 2 =>
      (∀ x ∈ a ∩ b, ∀ y ∈ a ∩ b, col x = col y → x = y) ∧
      ¬ (∀ x ∈ a, ∀ y ∈ a, col x = col y → x = y) ∧
      ¬ (∀ x ∈ b, ∀ y ∈ b, col x = col y → x = y) ∧
      ¬ (∀ x ∈ c, ∀ y ∈ c, col x = col y → x = y))).card ≤ 128 := by
  exact sunflower_pluck_neg_errors_le a b c ha hb hc hab hac hbc hKac hKbc

/-- Exact sharpness on `Fin 10` (`= 128`), matching hub `pnp` row `3f4857d9102b`. -/
theorem sunflower_pluck_sharpness_fin10 :
    (Finset.univ.filter (fun col : Fin 10 → Fin 2 => col 0 = col 1 ∧ col 2 = col 3 ∧ col 4 = col 5)).card = 128 := by
  let e : {col : Fin 10 → Fin 2 // col 0 = col 1 ∧ col 2 = col 3 ∧ col 4 = col 5} ≃ (Fin 7 → Fin 2) :=
    { toFun := fun ⟨col, _⟩ i =>
        match i with
        | ⟨0, _⟩ => col 0
        | ⟨1, _⟩ => col 2
        | ⟨2, _⟩ => col 4
        | ⟨3, _⟩ => col 6
        | ⟨4, _⟩ => col 7
        | ⟨5, _⟩ => col 8
        | ⟨6, _⟩ => col 9
      invFun := fun g =>
        ⟨fun j =>
          match j with
          | ⟨0, _⟩ => g 0
          | ⟨1, _⟩ => g 0
          | ⟨2, _⟩ => g 1
          | ⟨3, _⟩ => g 1
          | ⟨4, _⟩ => g 2
          | ⟨5, _⟩ => g 2
          | ⟨6, _⟩ => g 3
          | ⟨7, _⟩ => g 4
          | ⟨8, _⟩ => g 5
          | ⟨9, _⟩ => g 6,
         ⟨rfl, rfl, rfl⟩⟩
      left_inv := fun ⟨col, h01, h23, h45⟩ => by
        ext j
        fin_cases j <;> simp [h01, h23, h45]
      right_inv := fun g => by
        ext i
        fin_cases i <;> rfl }
  have hcard : Fintype.card {col : Fin 10 → Fin 2 // col 0 = col 1 ∧ col 2 = col 3 ∧ col 4 = col 5} = 128 := by
    rw [Fintype.card_congr e]
    simp
  simpa [Fintype.card_subtype] using hcard

/-- General linear threshold complement obstruction over any `Fintype α` (hub `pnp` row `b30591deddd5`). -/
theorem threshold_complement_obstruction {α : Type*} [Fintype α]
    (Y : (α → Bool) → Prop) (C : α → Bool)
    (hfalse : Y (fun _ => false)) (htrue : Y (fun _ => true))
    (hC : ¬ Y C) (hnotC : ¬ Y (fun i => !C i)) :
    ¬ ∃ (w : α → ℤ) (θ : ℤ), ∀ T : α → Bool, (Y T ↔ θ ≤ ∑ i, if T i then w i else 0) := by
  rintro ⟨w, θ, hrep⟩
  have h0 : θ ≤ 0 := by
    have := (hrep (fun _ => false)).mp hfalse
    simpa using this
  have h1 : θ ≤ ∑ i : α, w i := by
    have := (hrep (fun _ => true)).mp htrue
    simpa using this
  have h2 : (∑ i : α, if C i then w i else 0) < θ := lt_of_not_ge (mt (hrep C).mpr hC)
  have h3 : (∑ i : α, if !C i then w i else 0) < θ := lt_of_not_ge (mt (hrep (fun i => !C i)).mpr hnotC)
  have hsum : (∑ i : α, if C i then w i else 0) + (∑ i : α, if !C i then w i else 0) = ∑ i : α, w i := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    cases C i <;> simp
  linarith

/-- Break test: dropping the 3rd petal yields 256 > 128 monochromatic 2-colorings on `Fin 10`. -/
theorem break_two_petals_exceeds_128 :
    128 < (Finset.univ.filter (fun col : Fin 10 → Fin 2 => col 0 = col 1 ∧ col 2 = col 3)).card := by
  let e : {col : Fin 10 → Fin 2 // col 0 = col 1 ∧ col 2 = col 3} ≃ (Fin 8 → Fin 2) :=
    { toFun := fun ⟨col, _⟩ i =>
        match i with
        | ⟨0, _⟩ => col 0
        | ⟨1, _⟩ => col 2
        | ⟨2, _⟩ => col 4
        | ⟨3, _⟩ => col 5
        | ⟨4, _⟩ => col 6
        | ⟨5, _⟩ => col 7
        | ⟨6, _⟩ => col 8
        | ⟨7, _⟩ => col 9
      invFun := fun g =>
        ⟨fun j =>
          match j with
          | ⟨0, _⟩ => g 0
          | ⟨1, _⟩ => g 0
          | ⟨2, _⟩ => g 1
          | ⟨3, _⟩ => g 1
          | ⟨4, _⟩ => g 2
          | ⟨5, _⟩ => g 3
          | ⟨6, _⟩ => g 4
          | ⟨7, _⟩ => g 5
          | ⟨8, _⟩ => g 6
          | ⟨9, _⟩ => g 7,
         ⟨rfl, rfl⟩⟩
      left_inv := fun ⟨col, h01, h23⟩ => by
        ext j
        fin_cases j <;> simp [h01, h23]
      right_inv := fun g => by
        ext i
        fin_cases i <;> rfl }
  have hcard : Fintype.card {col : Fin 10 → Fin 2 // col 0 = col 1 ∧ col 2 = col 3} = 256 := by
    rw [Fintype.card_congr e]
    simp
  have hfilt : (Finset.univ.filter (fun col : Fin 10 → Fin 2 => col 0 = col 1 ∧ col 2 = col 3)).card = 256 := by
    simpa [Fintype.card_subtype] using hcard
  omega

end KBL.SunflowerPluckErrorBound

#print axioms KBL.SunflowerPluckErrorBound.sunflower_pluck_neg_errors_le
#print axioms KBL.SunflowerPluckErrorBound.sunflower_pluck_neg_errors_fin10
#print axioms KBL.SunflowerPluckErrorBound.sunflower_pluck_sharpness_fin10
#print axioms KBL.SunflowerPluckErrorBound.threshold_complement_obstruction
#print axioms KBL.SunflowerPluckErrorBound.break_two_petals_exceeds_128
