import Mathlib

/-!
# Ramsey Bound R(C_4, C_18) ≤ 19 (Faudree–Schelp 1974) — Row b923b15eda64

DMP / PDL IM frame:
- COUNT: 3 stages:
  1. Ore's Theorem (1960) on \`Fin n\` (\`n ≥ 3\`): a loopless symmetric graph where
     every non-adjacent pair \`u ≠ w\` satisfies \`deg u + deg w ≥ n\` has a Hamiltonian
     cycle (proved by strong induction on the number of non-edges + path-reversal
     crossing via pigeonhole on \`Fin (n - 1)\`).
  2. Common-neighbor bound: no \`true\` 4-cycle implies any two distinct vertices
     share at most 1 \`true\` neighbor.
  3. Maximum-red-degree deletion on \`Fin 19\`: delete a vertex \`v₀\` of maximum
     \`true\`-degree \`d\`. On the remaining 18 vertices \`V'\`, split \`V' = S ∪ T\`
     where \`S = N_red(v₀)\` (\`|S| = d\`) and \`T = V' \ S\` (\`|T| = 18 - d\`).
     - If \`d ≤ 8\`: every vertex in \`V'\` has red degree ≤ 8, so \`deg_red'(u) + deg_red'(w) ≤ 16\`.
     - If \`d ≥ 9\`: every vertex in \`V'\` has ≤ 1 red neighbor in \`S\` (common with \`v₀\`),
       and any two distinct \`u, w ∈ V'\` share ≤ 1 common red neighbor in \`T\`, so
       \`deg_red'(u) + deg_red'(w) ≤ 1 + 1 + (|T| + 1) = 21 - d ≤ 12 ≤ 16\`.
     Hence \`deg_blue'(u) + deg_blue'(w) ≥ 18\` for every non-edge \`u w\` of the \`false\`
     graph on \`V' ≃ Fin 18\`, and Ore's theorem yields a \`false\` \`C_18\`.
- WHY-LINKS: Removing \`v₀\` turns \`C_18\` in \`K_19\` into a Hamiltonian cycle in an
  18-vertex graph. The \`C_4\`-free property caps every vertex's red neighbors inside
  \`S\` at 1 and any pair's common red neighbors inside \`T\` at 1, closing all \`d ≥ 5\`
  simultaneously without case splits.
- TICKS: 3.
- BREAK FIRST: Checked diagonal \`c x x\` (never queried by injective cycles; Ore's
  theorem uses \`adj x y := decide (x ≠ y ∧ c x y = false)\` which is explicitly
  loopless); checked \`NeZero n\` for \`Fin n\` arithmetic and \`n ≥ 3\` for \`1 ≠ 0\` and \`2 ≠ 0\`.
-/

namespace RamseyC4C18

section Ore

variable {n : ℕ}

private def deg (adj : Fin n → Fin n → Bool) (x : Fin n) : ℕ :=
  (Finset.univ.filter (fun y => adj x y = true)).card

private def nonEdges (adj : Fin n → Fin n → Bool) : ℕ :=
  (Finset.univ.filter (fun p : Fin n × Fin n => p.1 ≠ p.2 ∧ adj p.1 p.2 = false)).card

private def HasHamCycle [NeZero n] (adj : Fin n → Fin n → Bool) : Prop :=
  ∃ v : Fin n → Fin n, Function.Injective v ∧ ∀ i : Fin n, adj (v i) (v (i + 1)) = true

private lemma fin_one_val {n : ℕ} [NeZero n] (hn : 3 ≤ n) : (1 : Fin n).val = 1 := by
  change 1 % n = 1
  exact Nat.mod_eq_of_lt (by omega)

private lemma fin_add_one_ne {n : ℕ} [NeZero n] (hn : 3 ≤ n) (i : Fin n) : i ≠ i + 1 := by
  intro h
  have h1 : (1 : Fin n) = 0 := by
    have := congrArg (fun x => x - i) h
    simpa using this.symm
  have hv : (1 : Fin n).val = (0 : Fin n).val := congrArg Fin.val h1
  rw [fin_one_val hn] at hv
  simp at hv

private lemma fin_add_two_ne {n : ℕ} [NeZero n] (hn : 3 ≤ n) (i : Fin n) : i + 1 + 1 ≠ i := by
  intro h
  have h2 : (1 : Fin n) + 1 = 0 := by
    have := congrArg (fun x => x - i) h
    simpa [add_assoc] using this
  have hv : ((1 : Fin n) + 1).val = (0 : Fin n).val := congrArg Fin.val h2
  have h11 : ((1 : Fin n) + 1).val = 2 := by
    rw [Fin.val_add, fin_one_val hn]
    exact Nat.mod_eq_of_lt (by omega)
  rw [h11] at hv
  simp at hv

private lemma deg_eq_card_fin_succ {n : ℕ} (hn : 3 ≤ n)
    (adj : Fin n → Fin n → Bool) (hloop : ∀ x, adj x x = false)
    (p : Fin n → Fin n) (hp : Function.Injective p) :
    (Finset.univ.filter (fun i : Fin (n - 1) =>
      adj (p ⟨0, by omega⟩) (p ⟨i.val + 1, by omega⟩) = true)).card =
    deg adj (p ⟨0, by omega⟩) := by
  unfold deg
  refine Finset.card_bij (fun i _ => p ⟨i.val + 1, by omega⟩) ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact hi
  · intro i₁ _ i₂ _ h
    have h' := hp h
    exact Fin.ext (by have := congrArg Fin.val h'; dsimp at this; omega)
  · intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
    have hsurj : Function.Surjective p := Finite.injective_iff_surjective.mp hp
    obtain ⟨k, rfl⟩ := hsurj y
    have hk0 : k.val ≠ 0 := by
      intro h0
      have hk : k = ⟨0, by omega⟩ := Fin.ext h0
      rw [hk, hloop] at hy
      exact Bool.false_ne_true hy
    refine ⟨⟨k.val - 1, by omega⟩, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have : (⟨k.val - 1 + 1, by omega⟩ : Fin n) = k := Fin.ext (by dsimp; omega)
      rwa [this]
    · congr 1
      exact Fin.ext (by dsimp; omega)

private lemma deg_eq_card_fin_pred {n : ℕ} (hn : 3 ≤ n)
    (adj : Fin n → Fin n → Bool) (hsym : ∀ x y, adj x y = adj y x)
    (hloop : ∀ x, adj x x = false)
    (p : Fin n → Fin n) (hp : Function.Injective p) :
    (Finset.univ.filter (fun i : Fin (n - 1) =>
      adj (p ⟨i.val, by omega⟩) (p ⟨n - 1, by omega⟩) = true)).card =
    deg adj (p ⟨n - 1, by omega⟩) := by
  unfold deg
  refine Finset.card_bij (fun i _ => p ⟨i.val, by omega⟩) ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    rw [hsym]; exact hi
  · intro i₁ _ i₂ _ h
    have h' := hp h
    exact Fin.ext (by have := congrArg Fin.val h'; dsimp at this; omega)
  · intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
    have hsurj : Function.Surjective p := Finite.injective_iff_surjective.mp hp
    obtain ⟨k, rfl⟩ := hsurj y
    have hklast : k.val ≠ n - 1 := by
      intro hlast
      have hk : k = ⟨n - 1, by omega⟩ := Fin.ext hlast
      rw [hk, hloop] at hy
      exact Bool.false_ne_true hy
    refine ⟨⟨k.val, by omega⟩, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hsym]; exact hy
    · congr 1

private lemma ore_aux (n : ℕ) [NeZero n] (hn : 3 ≤ n) :
    ∀ k : ℕ, ∀ adj : Fin n → Fin n → Bool,
      nonEdges adj = k →
      (∀ x y, adj x y = adj y x) →
      (∀ x, adj x x = false) →
      (∀ x y, x ≠ y → adj x y = false → n ≤ deg adj x + deg adj y) →
      HasHamCycle adj := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro adj hk hsym hloop hore
    by_cases hk0 : k = 0
    · subst hk0
      refine ⟨id, Function.injective_id, fun i => ?_⟩
      by_contra hfalse
      have hff : adj i (i + 1) = false := Bool.eq_false_iff.mpr hfalse
      have hmem : (i, i + 1) ∈ Finset.univ.filter (fun p : Fin n × Fin n => p.1 ≠ p.2 ∧ adj p.1 p.2 = false) := by
        simp [fin_add_one_ne hn i, hff]
      have hpos : 0 < nonEdges adj := Finset.card_pos.mpr ⟨(i, i + 1), hmem⟩
      omega
    · have hpos : 0 < nonEdges adj := by omega
      obtain ⟨⟨u, w⟩, huw⟩ := Finset.card_pos.mp hpos
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at huw
      rcases huw with ⟨hune, huw_false⟩
      let adj' : Fin n → Fin n → Bool := fun x y =>
        if (x = u ∧ y = w) ∨ (x = w ∧ y = u) then true else adj x y
      have hsym' : ∀ x y, adj' x y = adj' y x := by
        intro x y
        dsimp [adj']
        by_cases h1 : (x = u ∧ y = w) ∨ (x = w ∧ y = u)
        · have h2 : (y = u ∧ x = w) ∨ (y = w ∧ x = u) := by tauto
          simp [h1, h2]
        · have h2 : ¬((y = u ∧ x = w) ∨ (y = w ∧ x = u)) := by tauto
          simp [h1, h2, hsym x y]
      have hloop' : ∀ x, adj' x x = false := by
        intro x
        dsimp [adj']
        have h1 : ¬((x = u ∧ x = w) ∨ (x = w ∧ x = u)) := by
          rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> exact hune rfl
        simp [h1, hloop x]
      have hmono : ∀ x y, adj x y = true → adj' x y = true := by
        intro x y hxy
        dsimp [adj']
        split_ifs <;> simp [hxy]
      have hdeg_le : ∀ x, deg adj x ≤ deg adj' x := by
        intro x
        unfold deg
        exact Finset.card_le_card (fun y hy => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
          exact hmono x y hy)
      have hore' : ∀ x y, x ≠ y → adj' x y = false → n ≤ deg adj' x + deg adj' y := by
        intro x y hxy hfalse'
        have hfalse : adj x y = false := by
          by_contra htrue
          have : adj x y = true := Bool.eq_true_of_not_eq_false htrue
          have := hmono x y this
          rw [this] at hfalse'
          exact Bool.false_ne_true hfalse'.symm
        have := hore x y hxy hfalse
        have hx := hdeg_le x
        have hy := hdeg_le y
        omega
      have hlt : nonEdges adj' < k := by
        rw [← hk]
        unfold nonEdges
        refine Finset.card_lt_card ?_
        rw [Finset.ssubset_iff_of_subset]
        · refine ⟨(u, w), ?_, ?_⟩
          · simp [hune, huw_false]
          · simp [adj']
        · intro p hp
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
          refine ⟨hp.1, ?_⟩
          by_contra htrue
          have := hmono p.1 p.2 (Bool.eq_true_of_not_eq_false htrue)
          rw [this] at hp
          exact Bool.false_ne_true hp.2.symm
      obtain ⟨v, hv_inj, hv_adj⟩ := ih (nonEdges adj') hlt adj' rfl hsym' hloop' hore'
      by_cases hall : ∀ i : Fin n, adj (v i) (v (i + 1)) = true
      · exact ⟨v, hv_inj, hall⟩
      · push Not at hall
        obtain ⟨i₀, hi₀⟩ := hall
        have hi₀_false : adj (v i₀) (v (i₀ + 1)) = false := Bool.eq_false_iff.mpr hi₀
        have hi₀_true' : adj' (v i₀) (v (i₀ + 1)) = true := hv_adj i₀
        have huv : (v i₀ = u ∧ v (i₀ + 1) = w) ∨ (v i₀ = w ∧ v (i₀ + 1) = u) := by
          dsimp [adj'] at hi₀_true'
          by_contra hnot
          simp only [hnot, ↓reduceIte] at hi₀_true'
          rw [hi₀_false] at hi₀_true'
          exact Bool.false_ne_true hi₀_true'
        let p : Fin n → Fin n := fun j => v (i₀ + 1 + j)
        have hp_inj : Function.Injective p := by
          intro j₁ j₂ h
          have := hv_inj h
          exact add_left_cancel this
        have hp0 : p ⟨0, by omega⟩ = v (i₀ + 1) := by
          simp [p]
        have hplast : p ⟨n - 1, by omega⟩ = v i₀ := by
          dsimp [p]
          congr 1
          have h1n : (1 : Fin n) + ⟨n - 1, by omega⟩ = 0 := by
            apply Fin.ext
            rw [Fin.val_add, fin_one_val hn]
            have : 1 + (n - 1) = n := by omega
            simp [this]
          rw [add_assoc, h1n, add_zero]
        have hp_path : ∀ j : Fin n, (hj : j.val + 1 < n) →
            adj (p j) (p ⟨j.val + 1, hj⟩) = true := by
          intro j hj
          have hj_succ : (⟨j.val + 1, hj⟩ : Fin n) = j + 1 := by
            apply Fin.ext
            rw [Fin.val_add, fin_one_val hn]
            exact (Nat.mod_eq_of_lt hj).symm
          have hnext : i₀ + 1 + ⟨j.val + 1, hj⟩ = (i₀ + 1 + j) + 1 := by
            rw [hj_succ]; abel
          have hadj' : adj' (v (i₀ + 1 + j)) (v ((i₀ + 1 + j) + 1)) = true := hv_adj (i₀ + 1 + j)
          have hnot_uw : ¬((v (i₀ + 1 + j) = u ∧ v ((i₀ + 1 + j) + 1) = w) ∨
              (v (i₀ + 1 + j) = w ∧ v ((i₀ + 1 + j) + 1) = u)) := by
            intro hcase
            have hcases : (i₀ + 1 + j = i₀ ∧ (i₀ + 1 + j) + 1 = i₀ + 1) ∨
                (i₀ + 1 + j = i₀ + 1 ∧ (i₀ + 1 + j) + 1 = i₀) := by
              rcases huv with ⟨hu1, hw1⟩ | ⟨hw1, hu1⟩ <;> rcases hcase with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · left; exact ⟨hv_inj (h1.trans hu1.symm), hv_inj (h2.trans hw1.symm)⟩
              · right; exact ⟨hv_inj (h1.trans hw1.symm), hv_inj (h2.trans hu1.symm)⟩
              · right; exact ⟨hv_inj (h1.trans hu1.symm), hv_inj (h2.trans hw1.symm)⟩
              · left; exact ⟨hv_inj (h1.trans hw1.symm), hv_inj (h2.trans hu1.symm)⟩
            rcases hcases with ⟨hA, _⟩ | ⟨hA, hB⟩
            · have h1j : (1 : Fin n) + j = 0 := by
                have := congrArg (fun x => x - i₀) hA
                simpa [add_assoc] using this
              have hv : ((1 : Fin n) + j).val = (0 : Fin n).val := congrArg Fin.val h1j
              rw [Fin.val_add, fin_one_val hn, Nat.mod_eq_of_lt (by omega : 1 + j.val < n)] at hv
              simp at hv
            · rw [hA] at hB
              exact fin_add_two_ne hn i₀ hB
          dsimp [adj'] at hadj'
          simp only [hnot_uw, ↓reduceIte] at hadj'
          dsimp [p]
          rw [hnext]
          exact hadj'
        have hp_ends_ne : p ⟨0, by omega⟩ ≠ p ⟨n - 1, by omega⟩ := by
          rw [hp0, hplast]
          intro heq
          exact fin_add_one_ne hn i₀ (hv_inj heq).symm
        have hp_ends_false : adj (p ⟨0, by omega⟩) (p ⟨n - 1, by omega⟩) = false := by
          rw [hp0, hplast, hsym]
          exact hi₀_false
        have hdeg_sum : n ≤ deg adj (p ⟨0, by omega⟩) + deg adj (p ⟨n - 1, by omega⟩) :=
          hore _ _ hp_ends_ne hp_ends_false
        let A : Finset (Fin (n - 1)) := Finset.univ.filter (fun i =>
          adj (p ⟨0, by omega⟩) (p ⟨i.val + 1, by omega⟩) = true)
        let B : Finset (Fin (n - 1)) := Finset.univ.filter (fun i =>
          adj (p ⟨i.val, by omega⟩) (p ⟨n - 1, by omega⟩) = true)
        have hA : A.card = deg adj (p ⟨0, by omega⟩) :=
          deg_eq_card_fin_succ hn adj hloop p hp_inj
        have hB : B.card = deg adj (p ⟨n - 1, by omega⟩) :=
          deg_eq_card_fin_pred hn adj hsym hloop p hp_inj
        have hunion : (A ∪ B).card ≤ n - 1 := by
          have := Finset.card_le_univ (A ∪ B)
          simpa using this
        have hinter_pos : 0 < (A ∩ B).card := by
          have := Finset.card_union_add_card_inter A B
          omega
        obtain ⟨m, hm⟩ := Finset.card_pos.mp hinter_pos
        have hmA : adj (p ⟨0, by omega⟩) (p ⟨m.val + 1, by omega⟩) = true := by
          have := (Finset.mem_inter.mp hm).1
          simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at this
          exact this
        have hmB : adj (p ⟨m.val, by omega⟩) (p ⟨n - 1, by omega⟩) = true := by
          have := (Finset.mem_inter.mp hm).2
          simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at this
          exact this
        let q : Fin n → Fin n := fun j =>
          if hj : j.val ≤ m.val then p j
          else p ⟨n - 1 - (j.val - (m.val + 1)), by omega⟩
        have hq_inj : Function.Injective q := by
          intro j₁ j₂ h
          dsimp [q] at h
          split_ifs at h with h1 h2 h2
          · exact hp_inj h
          · have h' := congrArg Fin.val (hp_inj h)
            dsimp at h'; omega
          · have h' := congrArg Fin.val (hp_inj h)
            dsimp at h'; omega
          · have h' := congrArg Fin.val (hp_inj h)
            dsimp at h'
            exact Fin.ext (by omega)
        refine ⟨q, hq_inj, fun j => ?_⟩
        have h1 : (1 : Fin n).val = 1 := fin_one_val hn
        by_cases hj1 : j.val < m.val
        · have hj_le : j.val ≤ m.val := by omega
          have hj1_val : (j + 1).val = j.val + 1 := by
            simp only [Fin.val_add, h1]; exact Nat.mod_eq_of_lt (by omega)
          have hj1_le : (j + 1).val ≤ m.val := by omega
          dsimp [q]
          simp only [hj_le, hj1_le, ↓reduceDIte]
          have hjeq : j + 1 = ⟨j.val + 1, by omega⟩ := Fin.ext hj1_val
          rw [hjeq]
          exact hp_path j (by omega)
        · by_cases hj2 : j.val = m.val
          · have hj_le : j.val ≤ m.val := by omega
            have hj1_val : (j + 1).val = j.val + 1 := by
              simp only [Fin.val_add, h1]; exact Nat.mod_eq_of_lt (by omega)
            have hj1_nle : ¬((j + 1).val ≤ m.val) := by omega
            dsimp [q]
            simp only [hj_le, hj1_nle, ↓reduceDIte]
            have hright : (⟨n - 1 - ((j + 1).val - (m.val + 1)), by omega⟩ : Fin n) = ⟨n - 1, by omega⟩ :=
              Fin.ext (by dsimp; omega)
            have hleft : j = ⟨m.val, by omega⟩ := Fin.ext hj2
            rw [hright, hleft]
            exact hmB
          · by_cases hj3 : j.val + 1 < n
            · have hj_nle : ¬(j.val ≤ m.val) := by omega
              have hj1_val : (j + 1).val = j.val + 1 := by
                simp only [Fin.val_add, h1]; exact Nat.mod_eq_of_lt (by omega)
              have hj1_nle : ¬((j + 1).val ≤ m.val) := by omega
              dsimp [q]
              simp only [hj_nle, hj1_nle, ↓reduceDIte]
              rw [hsym]
              let idx : Fin n := ⟨n - 1 - ((j + 1).val - (m.val + 1)), by omega⟩
              have hidx_succ : (⟨n - 1 - (j.val - (m.val + 1)), by omega⟩ : Fin n) =
                  ⟨idx.val + 1, by dsimp [idx]; omega⟩ :=
                Fin.ext (by dsimp [idx]; omega)
              rw [hidx_succ]
              exact hp_path idx (by dsimp [idx]; omega)
            · have hj_last : j.val = n - 1 := by omega
              have hj_nle : ¬(j.val ≤ m.val) := by omega
              have hj1_val : (j + 1).val = 0 := by
                simp only [Fin.val_add, h1, hj_last]
                have : n - 1 + 1 = n := by omega
                rw [this, Nat.mod_self]
              have hj1_le : (j + 1).val ≤ m.val := by omega
              dsimp [q]
              simp only [hj_nle, hj1_le, ↓reduceDIte]
              have hleft : (⟨n - 1 - (j.val - (m.val + 1)), by omega⟩ : Fin n) = ⟨m.val + 1, by omega⟩ :=
                Fin.ext (by dsimp; omega)
              have hright : j + 1 = ⟨0, by omega⟩ := Fin.ext hj1_val
              rw [hleft, hright, hsym]
              exact hmA

private theorem ore_theorem {n : ℕ} [NeZero n] (hn : 3 ≤ n)
    (adj : Fin n → Fin n → Bool)
    (hsym : ∀ x y, adj x y = adj y x)
    (hloop : ∀ x, adj x x = false)
    (hore : ∀ x y, x ≠ y → adj x y = false → n ≤ deg adj x + deg adj y) :
    HasHamCycle adj :=
  ore_aux n hn (nonEdges adj) adj rfl hsym hloop hore

end Ore

section Ramsey

private def redNbrs (c : Fin 19 → Fin 19 → Bool) (x : Fin 19) : Finset (Fin 19) :=
  Finset.univ.filter (fun y => y ≠ x ∧ c x y = true)

private lemma no_c4_common_le_one (c : Fin 19 → Fin 19 → Bool)
    (hsym : ∀ i j, c i j = c j i)
    (hno4 : ¬∃ v : Fin 4 → Fin 19, Function.Injective v ∧ ∀ i : Fin 4, c (v i) (v (i + 1)) = true)
    {a b : Fin 19} (hab : a ≠ b) :
    (redNbrs c a ∩ redNbrs c b).card ≤ 1 := by
  by_contra hgt
  push Not at hgt
  obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp hgt
  simp only [Finset.mem_inter, redNbrs, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
  apply hno4
  let v : Fin 4 → Fin 19 := fun k =>
    match k with
    | ⟨0, _⟩ => a
    | ⟨1, _⟩ => x
    | ⟨2, _⟩ => b
    | ⟨3, _⟩ => y
  refine ⟨v, ?_, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> dsimp [v] at hij
    all_goals first
      | rfl
      | exact absurd hij hab
      | exact absurd hij hab.symm
      | exact absurd hij hx.1.1.symm
      | exact absurd hij hx.1.1
      | exact absurd hij hx.2.1.symm
      | exact absurd hij hx.2.1
      | exact absurd hij hy.1.1.symm
      | exact absurd hij hy.1.1
      | exact absurd hij hy.2.1.symm
      | exact absurd hij hy.2.1
      | exact absurd hij hxy
      | exact absurd hij hxy.symm
  · intro i
    fin_cases i <;> dsimp [v]
    · exact hx.1.2
    · rw [hsym]; exact hx.2.2
    · exact hy.2.2
    · rw [hsym]; exact hy.1.2

private lemma red_deg_sum_le_16 (c : Fin 19 → Fin 19 → Bool)
    (hcommon : ∀ a b : Fin 19, a ≠ b → (redNbrs c a ∩ redNbrs c b).card ≤ 1)
    (v₀ : Fin 19)
    (hmax : ∀ x : Fin 19, (redNbrs c x).card ≤ (redNbrs c v₀).card) :
    ∀ u w : Fin 19, u ≠ v₀ → w ≠ v₀ → u ≠ w →
      ((redNbrs c u).erase v₀).card + ((redNbrs c w).erase v₀).card ≤ 16 := by
  let S : Finset (Fin 19) := redNbrs c v₀
  let V' : Finset (Fin 19) := Finset.univ.erase v₀
  let T : Finset (Fin 19) := V' \ S
  have hS_sub : S ⊆ V' := by
    intro x hx
    simp only [S, redNbrs, V', Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_erase, and_true] at hx ⊢
    exact hx.1
  have hV'_card : V'.card = 18 := by simp [V']
  have hT_card : T.card + S.card = 18 := by
    have h1 := Finset.card_sdiff_add_card_eq_card hS_sub
    change T.card + S.card = V'.card at h1
    omega
  have h_in_S : ∀ x : Fin 19, x ≠ v₀ → ((redNbrs c x).erase v₀ ∩ S).card ≤ 1 := by
    intro x hx
    have hsub : (redNbrs c x).erase v₀ ∩ S ⊆ redNbrs c x ∩ redNbrs c v₀ := by
      intro y hy
      simp only [Finset.mem_inter, Finset.mem_erase] at hy ⊢
      exact ⟨hy.1.2, hy.2⟩
    exact (Finset.card_le_card hsub).trans (hcommon x v₀ hx)
  have h_decomp : ∀ x : Fin 19,
      ((redNbrs c x).erase v₀).card =
        ((redNbrs c x).erase v₀ ∩ S).card + ((redNbrs c x).erase v₀ ∩ T).card := by
    intro x
    have hdisj : Disjoint ((redNbrs c x).erase v₀ ∩ S) ((redNbrs c x).erase v₀ ∩ T) := by
      rw [Finset.disjoint_left]
      intro y hy1 hy2
      simp only [Finset.mem_inter, T, Finset.mem_sdiff] at hy1 hy2
      exact hy2.2.2 hy1.2
    rw [← Finset.card_union_of_disjoint hdisj]
    congr 1
    ext y
    simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_erase, T, Finset.mem_sdiff, V',
      Finset.mem_univ, and_true]
    by_cases hyS : y ∈ S <;> tauto
  have h_common_T : ∀ a b : Fin 19, a ≠ b →
      ((redNbrs c a).erase v₀ ∩ T).card + ((redNbrs c b).erase v₀ ∩ T).card ≤ T.card + 1 := by
    intro a b hab
    have hsub : ((redNbrs c a).erase v₀ ∩ T) ∩ ((redNbrs c b).erase v₀ ∩ T) ⊆
        redNbrs c a ∩ redNbrs c b := by
      intro y hy
      simp only [Finset.mem_inter, Finset.mem_erase] at hy ⊢
      exact ⟨hy.1.1.2, hy.2.1.2⟩
    have hinter : (((redNbrs c a).erase v₀ ∩ T) ∩ ((redNbrs c b).erase v₀ ∩ T)).card ≤ 1 :=
      (Finset.card_le_card hsub).trans (hcommon a b hab)
    have hunion : (((redNbrs c a).erase v₀ ∩ T) ∪ ((redNbrs c b).erase v₀ ∩ T)).card ≤ T.card :=
      Finset.card_le_card (Finset.union_subset Finset.inter_subset_right Finset.inter_subset_right)
    have := Finset.card_union_add_card_inter ((redNbrs c a).erase v₀ ∩ T) ((redNbrs c b).erase v₀ ∩ T)
    omega
  intro u w huv hwv huw
  by_cases hd8 : S.card ≤ 8
  · have hu : ((redNbrs c u).erase v₀).card ≤ 8 :=
      (Finset.card_erase_le).trans ((hmax u).trans hd8)
    have hw : ((redNbrs c w).erase v₀).card ≤ 8 :=
      (Finset.card_erase_le).trans ((hmax w).trans hd8)
    omega
  · have h1 := h_decomp u
    have h2 := h_decomp w
    have h3 := h_in_S u huv
    have h4 := h_in_S w hwv
    have h5 := h_common_T u w huw
    omega

theorem t_b923b15eda64 :
    ∀ c : Fin 19 → Fin 19 → Bool,
      (∀ i j, c i j = c j i) →
      (∃ v : Fin 4 → Fin 19, Function.Injective v ∧ ∀ i : Fin 4, c (v i) (v (i + 1)) = true) ∨
      ∃ v : Fin 18 → Fin 19, Function.Injective v ∧ ∀ i : Fin 18, c (v i) (v (i + 1)) = false := by
  intro c hsym
  by_cases h4 : ∃ v : Fin 4 → Fin 19, Function.Injective v ∧ ∀ i : Fin 4, c (v i) (v (i + 1)) = true
  · exact Or.inl h4
  · right
    have hcommon : ∀ a b : Fin 19, a ≠ b → (redNbrs c a ∩ redNbrs c b).card ≤ 1 :=
      fun a b hab => no_c4_common_le_one c hsym h4 hab
    obtain ⟨v₀, _, hmax⟩ := Finset.exists_max_image Finset.univ (fun x => (redNbrs c x).card)
      Finset.univ_nonempty
    have hmax' : ∀ x : Fin 19, (redNbrs c x).card ≤ (redNbrs c v₀).card := fun x =>
      hmax x (Finset.mem_univ x)
    let emb : Fin 18 → Fin 19 := v₀.succAbove
    have hemb_inj : Function.Injective emb := Fin.succAbove_right_injective
    have hemb_ne : ∀ i : Fin 18, emb i ≠ v₀ := fun i => Fin.succAbove_ne v₀ i
    let adj : Fin 18 → Fin 18 → Bool := fun i j =>
      decide (i ≠ j ∧ c (emb i) (emb j) = false)
    have hadj_sym : ∀ i j, adj i j = adj j i := by
      intro i j
      simp only [adj, decide_eq_decide]
      constructor
      · rintro ⟨hne, hc⟩; exact ⟨hne.symm, by rw [hsym]; exact hc⟩
      · rintro ⟨hne, hc⟩; exact ⟨hne.symm, by rw [hsym]; exact hc⟩
    have hadj_loop : ∀ i, adj i i = false := by
      intro i; simp [adj]
    have hdeg_rel : ∀ i : Fin 18, deg adj i + ((redNbrs c (emb i)).erase v₀).card = 17 := by
      intro i
      have hcard_red : (Finset.univ.filter (fun j : Fin 18 => j ≠ i ∧ c (emb i) (emb j) = true)).card =
          ((redNbrs c (emb i)).erase v₀).card := by
        refine Finset.card_bij (fun j _ => emb j) ?_ ?_ ?_
        · intro j hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
          simp only [Finset.mem_erase, redNbrs, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨hemb_ne j, fun h => hj.1 (hemb_inj h), hj.2⟩
        · intro j₁ _ j₂ _ h; exact hemb_inj h
        · intro y hy
          simp only [Finset.mem_erase, redNbrs, Finset.mem_filter, Finset.mem_univ, true_and] at hy
          obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hy.1
          refine ⟨j, ?_, rfl⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun h => hy.2.1 (congrArg emb h), hy.2.2⟩
      rw [← hcard_red]
      unfold deg
      have hdisj : Disjoint
          (Finset.univ.filter (fun j : Fin 18 => adj i j = true))
          (Finset.univ.filter (fun j : Fin 18 => j ≠ i ∧ c (emb i) (emb j) = true)) := by
        rw [Finset.disjoint_left]
        intro j hj1 hj2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, adj, decide_eq_true_eq] at hj1 hj2
        rw [hj1.2] at hj2
        exact Bool.false_ne_true hj2.2
      rw [← Finset.card_union_of_disjoint hdisj]
      have hunion :
          (Finset.univ.filter (fun j : Fin 18 => adj i j = true)) ∪
          (Finset.univ.filter (fun j : Fin 18 => j ≠ i ∧ c (emb i) (emb j) = true)) =
          Finset.univ.erase i := by
        ext j
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, adj,
          decide_eq_true_eq, Finset.mem_erase, and_true]
        by_cases hji : j = i
        · subst hji; simp
        · cases hcij : c (emb i) (emb j) <;> simp [hji, Ne.symm hji]
      rw [hunion]
      simp
    have hore : ∀ i j : Fin 18, i ≠ j → adj i j = false → 18 ≤ deg adj i + deg adj j := by
      intro i j hij _
      have hred := red_deg_sum_le_16 c hcommon v₀ hmax' (emb i) (emb j)
        (hemb_ne i) (hemb_ne j) (fun h => hij (hemb_inj h))
      have hi := hdeg_rel i
      have hj := hdeg_rel j
      omega
    obtain ⟨v, hv_inj, hv_adj⟩ := ore_theorem (by omega : 3 ≤ 18) adj hadj_sym hadj_loop hore
    refine ⟨emb ∘ v, hemb_inj.comp hv_inj, fun i => ?_⟩
    have := hv_adj i
    simp only [adj, decide_eq_true_eq] at this
    exact this.2

end Ramsey

end RamseyC4C18

#print axioms RamseyC4C18.t_b923b15eda64
