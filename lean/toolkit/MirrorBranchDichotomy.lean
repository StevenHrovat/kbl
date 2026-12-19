import Mathlib

/-!
# DMP / PDL Verbose IM Frame (e994b206e183 — MIS Mirror Branch Dichotomy)

- **SAY:** Xiao and Nagamochi (2017) MIS mirror branch dichotomy (OpenGoat `pnp` row
  `e994b206e183`, 60p, `defs: none`): given a symmetric adjacency `A : Fin n → Fin n → Bool`,
  an independent set `I`, a mirror predicate `M`, and a vertex `v`, if selecting any mirror
  `u` in `I` forces `I` to contain at most one neighbor of `v`, then either `I` avoids `v`
  and every mirror in `M`, or there exists an independent set `J` containing `v` and an
  injection `f : Fin n → Fin n` mapping `I` into `J` (so `|J| ≥ |I|`).
- **COUNT:** 4 exhaustive branches on classical truth values of `I v`, `∃ u, M u ∧ I u`, and
  `∃ w, I w ∧ A v w = true`; 1 theorem, 0 `sorry`, 0 custom axioms.
- **WHY-LINKS:**
  - Branch 1 (`I v`): witness `J := I`, `f := id`.
  - Branch 2 (`¬ I v ∧ ∀ u, M u → ¬ I u`): left disjunct holds directly.
  - Branch 3 (`¬ I v`, `∃ u, M u ∧ I u`, no `w ∈ I` adjacent to `v`): witness
    `J := fun x => I x ∨ x = v`, `f := id`.
  - Branch 4 (`¬ I v`, `∃ u, M u ∧ I u`, unique neighbor `w ∈ I` of `v`): witness
    `J := fun x => (I x ∧ x ≠ w) ∨ x = v`, `f := fun x => if x = w then v else x`.
- **TICKS:** 1 theorem (`t_e994b206e183`), standalone zero-rest-import Lean 4 proof.
- **BREAK:** What if `v` were already in `I` and `A v v = true`? Handled cleanly by Branch 1
  (`J := I`, `f := id`), which never invokes `A v v` because `a ≠ b` guards independence.
  What if `w = v` in Branch 4? Impossible because Branch 4 has `¬ I v` and `I w`, which also
  guarantees `f` cannot collide `v` with any `x ∈ I \ {w}`.
- **GG PARTS / RELATIONS:**
  - `A` (symmetric boolean adjacency), `I` (independent selection), `M` (mirror flag),
    `v` (branch vertex), `J` (exchanged independent selection containing `v`), `f` (size-preserving injection `I → J`).
-/

theorem t_e994b206e183 :
    ∀ (n : ℕ) (A : Fin n → Fin n → Bool) (I M : Fin n → Prop) (v : Fin n),
      (∀ a b, A a b = A b a) →
      (∀ a b, I a → I b → a ≠ b → A a b = false) →
      (∀ u, M u → I u → ∀ a b, I a → I b → A v a = true → A v b = true → a = b) →
      (¬ I v ∧ ∀ u, M u → ¬ I u) ∨
      ∃ (J : Fin n → Prop) (f : Fin n → Fin n),
        J v ∧
        (∀ a b, J a → J b → a ≠ b → A a b = false) ∧
        (∀ a, I a → J (f a)) ∧
        (∀ a b, I a → I b → f a = f b → a = b) := by
  intro n A I M v hSym hI hM
  by_cases hiv : I v
  · right
    refine ⟨I, id, hiv, hI, fun a ha => ha, fun a b _ _ hab => hab⟩
  · by_cases hm : ∃ u, M u ∧ I u
    · right
      rcases hm with ⟨u, hMu, hIu⟩
      have hUniq : ∀ a b, I a → I b → A v a = true → A v b = true → a = b := hM u hMu hIu
      by_cases hnbr : ∃ w, I w ∧ A v w = true
      · rcases hnbr with ⟨w, hIw, hAvw⟩
        refine ⟨fun x => (I x ∧ x ≠ w) ∨ x = v, fun x => if x = w then v else x, Or.inr rfl, ?_, ?_, ?_⟩
        · intro a b hJa hJb hab
          rcases hJa with ⟨hIa, haw⟩ | rfl
          · rcases hJb with ⟨hIb, hbw⟩ | rfl
            · exact hI a b hIa hIb hab
            · rw [hSym]
              cases h : A b a with
              | false => rfl
              | true => exact False.elim (haw (hUniq a w hIa hIw h hAvw))
          · rcases hJb with ⟨hIb, hbw⟩ | rfl
            · cases h : A a b with
              | false => rfl
              | true => exact False.elim (hbw (hUniq b w hIb hIw h hAvw))
            · exact False.elim (hab rfl)
        · intro a hIa
          by_cases haw : a = w
          · simp [haw]
          · simp [haw, hIa]
        · intro a b hIa hIb hfab
          by_cases haw : a = w <;> by_cases hbw : b = w
          · exact haw.trans hbw.symm
          · simp [haw, hbw] at hfab
            exact False.elim (hiv (hfab ▸ hIb))
          · simp [haw, hbw] at hfab
            exact False.elim (hiv (hfab.symm ▸ hIa))
          · simpa [haw, hbw] using hfab
      · refine ⟨fun x => I x ∨ x = v, id, Or.inr rfl, ?_, fun a ha => Or.inl ha, fun a b _ _ hab => hab⟩
        intro a b hJa hJb hab
        rcases hJa with hIa | rfl
        · rcases hJb with hIb | rfl
          · exact hI a b hIa hIb hab
          · rw [hSym]
            cases h : A b a with
            | false => rfl
            | true => exact False.elim (hnbr ⟨a, hIa, h⟩)
        · rcases hJb with hIb | rfl
          · cases h : A a b with
            | false => rfl
            | true => exact False.elim (hnbr ⟨b, hIb, h⟩)
          · exact False.elim (hab rfl)
    · left
      refine ⟨hiv, ?_⟩
      intro u hMu hIu
      exact hm ⟨u, hMu, hIu⟩
