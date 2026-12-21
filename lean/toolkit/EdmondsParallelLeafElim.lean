import Mathlib

/-!
# EdmondsParallelLeafElim — Brick 2lt (pnp/2026-12-21-0118, Celestia)

Edmonds (1965) C22 parallel leaf-elimination library over `Fin n` (Mathlib only).

DMP / PDL frame:
- COUNT: vertex set `Fin n`; symmetric edge relation `E : Fin n → Fin n → Prop`;
  active vertex set `A : Fin n → Prop`; selected leaf set `L : Fin n → Prop`;
  leaf-partner prescription `p : Fin n → Fin n`; deleted union `D x ↔ L x ∨ ∃ y, L y ∧ p y = x`;
  total extension `g : Fin n → Fin n`.
- WHY-LINKS:
  1. `edmonds_leaf_mutual_reverse` (`64a1a85d44a5`, t1 30p): if `L x` and `L (p x)`, symmetry gives `E (p x) x`,
     and unique-active-neighbour at `p x` forces `p (p x) = x`. — phase yes (1.0)
  2. `edmonds_matching_implies_leaf_inj` (`67107b087a29`, t1 30p): any perfect matching `f` on `A` must agree with `p`
     on `L` (by uniqueness of active neighbour); since `f` is an involution, `p x = p y → f x = f y → x = y`. — phase yes (1.0)
  3. `edmonds_leaf_extension` (`d60858425194`, t2 30p): injective `p` on `L` extends via `Classical.choose` on non-leaf
     partners (and `edmonds_leaf_mutual_reverse` on leaf partners) to a total `g : Fin n → Fin n` with
     `∀ x, L x → g x = p x ∧ g (p x) = x`. — phase yes (1.0)
  4. `edmonds_parallel_internal_matching` (`40cc2607aa0d`, t2 30p): any such `g` restricts to a valid internal matching
     on the deleted union `D`: `A x ∧ D (g x) ∧ g (g x) = x ∧ g x ≠ x ∧ E x (g x)`. — phase yes (1.0)
  5. `edmonds_deleted_unique_endpoint` (`0b41666a6634`, t1 30p): every `x ∈ D` has a unique-active-neighbour endpoint
     (either `x` itself when `L x`, or `g x = y` when `x = p y` with `L y`). — phase yes (1.0)
  6. `edmonds_parallel_elim_bundle`: composes (2)–(5) into a single forced-block elimination theorem from the existence
     of any perfect matching on `A`. — phase yes (1.0)
- TICKS: `rcases`, `obtain`, `rw`, `simp`, `Classical.choose`, `Classical.choose_spec`, `Ne.symm`.
- BREAK:
  - `break_non_injective_no_extension`: on `Fin 3` with leaves `0, 1` sharing partner `2`, no total `g` satisfies
    `∀ x, L x → g x = p x ∧ g (p x) = x` (injectivity on `L` is tight).
  - `break_asymmetric_edge_fails`: on `Fin 2` with directed edge `0 → 1` only, `E 1 (g 1)` fails at non-leaf partner `1`
    (symmetry of `E` is tight).

Exact hub source [P]: OpenGoat `pnp` Edmonds (1965) C22 parallel leaf-elimination family
(parent `98699a91d6ec`, feeding `84a524f4f694`): rows `40cc2607aa0d` (t2 30p), `d60858425194` (t2 30p),
`64a1a85d44a5` (t1 30p), `0b41666a6634` (t1 30p), `67107b087a29` (t1 30p). Created with AI assistance.
-/

namespace EdmondsParallelLeafElim

/-- Row `64a1a85d44a5` (t1 30p): when two selected leaves are adjacent through `p`, their prescriptions agree in reverse. -/
theorem edmonds_leaf_mutual_reverse :
    ∀ (n : Nat) (E : Fin n → Fin n → Prop) (A L : Fin n → Prop) (p : Fin n → Fin n),
      (∀ x y, E x y → E y x) →
      (∀ x, L x → A x ∧ A (p x) ∧ p x ≠ x ∧ E x (p x) ∧ ∀ y, A y → E x y → y = p x) →
      ∀ x, L x → L (p x) → p (p x) = x := by
  intro n E A L p hSymm hL x hLx hLpx
  obtain ⟨hAx, _, _, hExpx, _⟩ := hL x hLx
  obtain ⟨_, _, _, _, hUniq⟩ := hL (p x) hLpx
  exact (hUniq x hAx (hSymm x (p x) hExpx)).symm

/-- Row `67107b087a29` (t1 30p): any perfect matching on `A` forces `p` to be injective on `L`. -/
theorem edmonds_matching_implies_leaf_inj :
    ∀ (n : Nat) (E : Fin n → Fin n → Prop) (A L : Fin n → Prop) (p : Fin n → Fin n),
      (∀ x, L x → A x ∧ A (p x) ∧ p x ≠ x ∧ E x (p x) ∧ ∀ y, A y → E x y → y = p x) →
      (∃ f : Fin n → Fin n, ∀ x, A x → A (f x) ∧ f (f x) = x ∧ f x ≠ x ∧ E x (f x)) →
      (∀ x y, L x → L y → p x = p y → x = y) := by
  intro n E A L p hL ⟨f, hf⟩ x y hLx hLy hpxpy
  obtain ⟨hAx, _, _, _, hUniqX⟩ := hL x hLx
  obtain ⟨hAy, _, _, _, hUniqY⟩ := hL y hLy
  obtain ⟨hAfx, hffx, _, hExfx⟩ := hf x hAx
  obtain ⟨hAfy, hffy, _, hEyfy⟩ := hf y hAy
  have hfx : f x = p x := hUniqX (f x) hAfx hExfx
  have hfy : f y = p y := hUniqY (f y) hAfy hEyfy
  have hfxy : f x = f y := by rw [hfx, hfy, hpxpy]
  calc
    x = f (f x) := hffx.symm
    _ = f (f y) := by rw [hfxy]
    _ = y := hffy

/-- Row `d60858425194` (t2 30p): extend all leaf prescriptions and their reverses to a single total function `g`. -/
theorem edmonds_leaf_extension :
    ∀ (n : Nat) (E : Fin n → Fin n → Prop) (A L : Fin n → Prop) (p : Fin n → Fin n),
      (∀ x y, E x y → E y x) →
      (∀ x, L x → A x ∧ A (p x) ∧ p x ≠ x ∧ E x (p x) ∧ ∀ y, A y → E x y → y = p x) →
      (∀ x y, L x → L y → p x = p y → x = y) →
      ∃ g : Fin n → Fin n, ∀ x, L x → g x = p x ∧ g (p x) = x := by
  classical
  intro n E A L p hSymm hL hInj
  let g : Fin n → Fin n := fun z =>
    if L z then p z
    else if h : ∃ y, L y ∧ p y = z then Classical.choose h
    else z
  refine ⟨g, fun x hLx => ?_⟩
  constructor
  · simp [g, hLx]
  · by_cases hLpx : L (p x)
    · have hgpx : g (p x) = p (p x) := by simp [g, hLpx]
      rw [hgpx]
      exact edmonds_leaf_mutual_reverse n E A L p hSymm hL x hLx hLpx
    · have hex : ∃ y, L y ∧ p y = p x := ⟨x, hLx, rfl⟩
      have hgpx : g (p x) = Classical.choose hex := by simp [g, hLpx, hex]
      rw [hgpx]
      obtain ⟨hLy, hpy⟩ := Classical.choose_spec hex
      exact hInj (Classical.choose hex) x hLy hLx hpy

/-- Row `40cc2607aa0d` (t2 30p): verify the total function `g` on the deleted union `D` satisfies the internal matching condition. -/
theorem edmonds_parallel_internal_matching :
    ∀ (n : Nat) (E : Fin n → Fin n → Prop) (A L : Fin n → Prop) (p : Fin n → Fin n),
      (∀ x y, E x y → E y x) →
      (∀ x, L x → A x ∧ A (p x) ∧ p x ≠ x ∧ E x (p x) ∧ ∀ y, A y → E x y → y = p x) →
      ∀ (D : Fin n → Prop) (g : Fin n → Fin n),
      (∀ x, D x ↔ L x ∨ ∃ y, L y ∧ p y = x) →
      (∀ x, L x → g x = p x ∧ g (p x) = x) →
      ∀ x, D x → A x ∧ D (g x) ∧ g (g x) = x ∧ g x ≠ x ∧ E x (g x) := by
  intro n E A L p hSymm hL D g hD hg x hx
  rcases (hD x).mp hx with hLx | ⟨y, hLy, rfl⟩
  · obtain ⟨hAx, _, hpxne, hExpx, _⟩ := hL x hLx
    obtain ⟨hgx, hgpx⟩ := hg x hLx
    refine ⟨hAx, ?_, ?_, ?_, ?_⟩
    · rw [hgx]
      exact (hD (p x)).mpr (Or.inr ⟨x, hLx, rfl⟩)
    · rw [hgx, hgpx]
    · rw [hgx]
      exact hpxne
    · rw [hgx]
      exact hExpx
  · obtain ⟨_, hApy, hpyne, hEypy, _⟩ := hL y hLy
    obtain ⟨hgy, hgpy⟩ := hg y hLy
    refine ⟨hApy, ?_, ?_, ?_, ?_⟩
    · rw [hgpy]
      exact (hD y).mpr (Or.inl hLy)
    · rw [hgpy, hgy]
    · rw [hgpy]
      exact hpyne.symm
    · rw [hgpy]
      exact hSymm y (p y) hEypy

/-- Row `0b41666a6634` (t1 30p): recover a unique-active-neighbour endpoint for every deleted vertex. -/
theorem edmonds_deleted_unique_endpoint :
    ∀ (n : Nat) (E : Fin n → Fin n → Prop) (A L : Fin n → Prop) (p : Fin n → Fin n),
      (∀ x, L x → A x ∧ A (p x) ∧ p x ≠ x ∧ E x (p x) ∧ ∀ y, A y → E x y → y = p x) →
      ∀ (D : Fin n → Prop) (g : Fin n → Fin n),
      (∀ x, D x ↔ L x ∨ ∃ y, L y ∧ p y = x) →
      (∀ x, L x → g x = p x ∧ g (p x) = x) →
      ∀ x, D x → (∀ y, A y → E x y → y = g x) ∨ (∀ y, A y → E (g x) y → y = x) := by
  intro n E A L p hL D g hD hg x hx
  rcases (hD x).mp hx with hLx | ⟨y, hLy, rfl⟩
  · left
    obtain ⟨_, _, _, _, hUniq⟩ := hL x hLx
    obtain ⟨hgx, _⟩ := hg x hLx
    intro z hAz hExz
    rw [hgx]
    exact hUniq z hAz hExz
  · right
    obtain ⟨_, _, _, _, hUniq⟩ := hL y hLy
    obtain ⟨_, hgpy⟩ := hg y hLy
    intro z hAz hEgz
    rw [hgpy] at hEgz
    exact hUniq z hAz hEgz

/-- Combined forced-block bundle: from any perfect matching on `A`, extract a total `g` satisfying both the
    internal matching condition and the unique-endpoint property on `D`. -/
theorem edmonds_parallel_elim_bundle
    (n : Nat) (E : Fin n → Fin n → Prop) (A L D : Fin n → Prop) (p : Fin n → Fin n)
    (hSymm : ∀ x y, E x y → E y x)
    (hL : ∀ x, L x → A x ∧ A (p x) ∧ p x ≠ x ∧ E x (p x) ∧ ∀ y, A y → E x y → y = p x)
    (hD : ∀ x, D x ↔ L x ∨ ∃ y, L y ∧ p y = x)
    (hMatch : ∃ f : Fin n → Fin n, ∀ x, A x → A (f x) ∧ f (f x) = x ∧ f x ≠ x ∧ E x (f x)) :
    ∃ g : Fin n → Fin n,
      (∀ x, L x → g x = p x ∧ g (p x) = x) ∧
      (∀ x, D x → A x ∧ D (g x) ∧ g (g x) = x ∧ g x ≠ x ∧ E x (g x)) ∧
      (∀ x, D x → (∀ y, A y → E x y → y = g x) ∨ (∀ y, A y → E (g x) y → y = x)) := by
  have hInj := edmonds_matching_implies_leaf_inj n E A L p hL hMatch
  obtain ⟨g, hg⟩ := edmonds_leaf_extension n E A L p hSymm hL hInj
  exact ⟨g, hg,
    edmonds_parallel_internal_matching n E A L p hSymm hL D g hD hg,
    edmonds_deleted_unique_endpoint n E A L p hL D g hD hg⟩

/-- Break test 1 (tightness of injectivity on `L`): if leaves `0` and `1` share partner `2`, no total `g` extends `p`. -/
theorem break_non_injective_no_extension :
    let L : Fin 3 → Prop := fun x => x = 0 ∨ x = 1
    let p : Fin 3 → Fin 3 := fun _ => 2
    ¬ ∃ g : Fin 3 → Fin 3, ∀ x, L x → g x = p x ∧ g (p x) = x := by
  intro L p ⟨g, hg⟩
  have h0 : g 2 = 0 := (hg 0 (Or.inl rfl)).2
  have h1 : g 2 = 1 := (hg 1 (Or.inr rfl)).2
  have h01 : (0 : Fin 3) = 1 := h0.symm.trans h1
  exact absurd h01 (by decide)

/-- Break test 2 (tightness of edge symmetry): on `Fin 2` with directed edge `0 → 1` only, `E 1 (g 1)` fails at `1 = p 0`. -/
theorem break_asymmetric_edge_fails :
    let E : Fin 2 → Fin 2 → Prop := fun x y => x = 0 ∧ y = 1
    let L : Fin 2 → Prop := fun x => x = 0
    let p : Fin 2 → Fin 2 := fun _ => 1
    let g : Fin 2 → Fin 2 := fun x => if x = 0 then 1 else 0
    (∀ x, L x → g x = p x ∧ g (p x) = x) ∧ ¬ E 1 (g 1) := by
  refine ⟨?_, ?_⟩
  · intro x hx
    subst hx
    simp
  · intro h
    exact absurd h.1 (by decide)

end EdmondsParallelLeafElim
