import Mathlib

/-! Reduction for pnp row c90a9c0667cd (council run-0042-1215, hunt/2026-12-15-0043, Celestia executor, no worker ask).
Created with AI assistance.
English: the row's length-33 cutoff lifts to every legal list, because the hub's verified field bound 2896acdb1ecf
(two opposite linear scans, r products, trim to sublists keeping or exchanging the marked entry) applies over ℚ with
V = W = ℚ³ and r = 2: 2·(2·(3·3)) = 36, so a surviving bad list trims to a bad legal list of length at most 33.
DMP frame. COUNT: one rest applied once (2896acdb1ecf, as the row's FEEDS line names it), one cast ℤ → ℚ.
WHY-LINKS: the integer scan casts to a ℚ-linear scan (cast_run); the score casts to the rest's F; the exchanged entry
is either the marked offender or a kept wrong colour, both offenders (bad stays bad), and neither adds a blank
(legal stays legal).
TICKS: 1 cast lemma by induction on the list, 1 rest application, 2 sublist facts.
BREAK: the rest carries the whole depth; without it the row needs the sandwich-map rank argument. finrank 3 is the
only dimension fact used. -/

/-- The statement of the hub's verified row 2896acdb1ecf, copied from og show. -/
def Rest2896 : Prop :=
  ∀ (K V W : Type) [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [AddCommGroup W] [Module K W] [FiniteDimensional K W] (r : ℕ),
  let I := Fin 3
  let L := Option I × Bool
  let k := fun i : I => (some i,false)
  ∀ (A : L → Module.End K V) (B : L → Module.End K W) (x : V) (y : W)
    (f : I → Fin r → V →ₗ[K] K) (g : I → Fin r → W →ₗ[K] K),
  let F := fun (t : I) (w : List L) => ∑ i, f t i (w.foldl (fun v a => A a v) x) *
    g t i (w.reverse.foldl (fun v a => B a v) y)
  (∀ i j, F i [k j] ≠ 0 ↔ i = j) →
  ∀ (t : I) (p q : List L) (a : L), F t (p ++ a::q) ≠ 0 →
    ∃ (u v : List L) (b : L), u.Sublist p ∧ v.Sublist q ∧
      (b = a ∨ ∃ i, i ≠ t ∧ b = k i) ∧ F t (u ++ b::v) ≠ 0 ∧
      (u ++ b::v).length + r + 1 ≤ 2 * (r * (Module.finrank K W * Module.finrank K V))

/-- Linear functional `v ↦ ∑ j, u j * v j` with integer coefficients. -/
def lfZ (u : Fin 3 → ℤ) : (Fin 3 → ℚ) →ₗ[ℚ] ℚ where
  toFun v := ∑ j, (u j : ℚ) * v j
  map_add' a b := by simp [mul_add, Finset.sum_add_distrib]
  map_smul' c a := by simp [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; ring

/-- Integer matrix as a ℚ-linear endomorphism `v ↦ (i ↦ ∑ j, M i j * v j)`. -/
def endZ (M : Fin 3 → Fin 3 → ℤ) : Module.End ℚ (Fin 3 → ℚ) where
  toFun v i := ∑ j, (M i j : ℚ) * v j
  map_add' a b := by funext i; simp [mul_add, Finset.sum_add_distrib]
  map_smul' c a := by funext i; simp [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _; ring

theorem cast_run {L : Type} (A : L → Fin 3 → Fin 3 → ℤ) (w : List L) (x : Fin 3 → ℤ) :
    (fun i => ((w.foldl (fun z e i => ∑ j, A e i j * z j) x i : ℤ) : ℚ)) =
      w.foldl (fun v a => endZ (A a) v) (fun i => (x i : ℚ)) := by
  induction w generalizing x with
  | nil => rfl
  | cons e w ih =>
    simp only [List.foldl_cons]
    rw [ih]
    congr 1
    funext i
    simp [endZ]

theorem reduce_c90a9c0667cd (hr : Rest2896) :
  let I := Fin 3
  let L := Option I × Bool
  let V := I → ℤ
  let M := I → I → ℤ
  let J := Fin 2 × I × I
  let W := J → ℚ
  let run := fun (A : L → M) (x : V) (w : List L) => w.foldl (fun z e i => ∑ j, A e i j * z j) x
  let dot := fun (u v : V) => ∑ i, u i * v i
  let score := fun (A B : L → M) (x y : V) (P Q : Fin 2 → V) (w : List L) =>
    ∑ k, dot (P k) (run A x w) * dot (Q k) (run B y w.reverse)
  let bad := fun (c : I) (w : List L) => ¬ (∀ e ∈ w, e.2 = true ∨ e.1 = some c)
  let legal := fun w : List L => (w.filter fun e => e.1.isNone).length ≤ 1
  ∀ (A B : L → M) (x y : V) (P Q : I → Fin 2 → V),
    (∀ i j : I, score A B x y (P i) (Q i) [(some j,false)] ≠ 0 ↔ i = j) →
    (∀ (c : I) (w : List L), legal w → w.length ≤ 33 → bad c w → score A B x y (P c) (Q c) w = 0) →
    ∀ (c : I) (w : List L), legal w → bad c w → score A B x y (P c) (Q c) w = 0 := by
  dsimp only
  intro A B x y P Q hsing hshort c w hleg hbad
  by_contra hne
  have h := hr ℚ (Fin 3 → ℚ) (Fin 3 → ℚ) 2
  dsimp only at h
  have h2 := h (fun e => endZ (A e)) (fun e => endZ (B e)) (fun i => (x i : ℚ)) (fun i => (y i : ℚ))
    (fun t k => lfZ (P t k)) (fun t k => lfZ (Q t k))
  simp only [Module.finrank_fin_fun] at h2
  have hF : ∀ (t : Fin 3) (w : List (Option (Fin 3) × Bool)),
      (∑ i : Fin 2, lfZ (P t i) (w.foldl (fun v a => endZ (A a) v) (fun i => (x i : ℚ))) *
        lfZ (Q t i) (w.reverse.foldl (fun v a => endZ (B a) v) (fun i => (y i : ℚ)))) =
      (((∑ k : Fin 2, (∑ i, P t k i * (w.foldl (fun z e i => ∑ j, A e i j * z j) x) i) *
        (∑ i, Q t k i * (w.reverse.foldl (fun z e i => ∑ j, B e i j * z j) y) i) : ℤ)) : ℚ) := by
    intro t w
    rw [← cast_run A w x, ← cast_run B w.reverse y]
    simp [lfZ]
  simp only [hF, ne_eq, Int.cast_eq_zero] at h2
  have hs := h2 (fun i j => by simpa using hsing i j)
  obtain ⟨a, ha, hoff⟩ : ∃ a ∈ w, ¬ (a.2 = true ∨ a.1 = some c) := by
    by_contra hh
    push_neg at hh
    exact hbad (fun e he => by
      by_contra h3
      exact h3 (by have := hh e he; tauto))
  obtain ⟨p, q, rfl⟩ := List.append_of_mem ha
  obtain ⟨u, v, b, hu, hv, hb, hFne, hlen⟩ := hs c p q a hne
  apply hFne
  apply hshort c (u ++ b :: v)
  · rcases hb with rfl | ⟨i, hi, rfl⟩
    · exact le_trans ((hu.append (hv.cons_cons _)).filter _ |>.length_le) hleg
    · refine le_trans ?_ hleg
      have := (hu.append (hv.cons a)).filter (fun e : Option (Fin 3) × Bool => e.1.isNone)
      simpa [List.filter_append, List.filter_cons] using this.length_le
  · omega
  · intro hall
    rcases hb with rfl | ⟨i, hi, rfl⟩
    · exact hoff (hall b (by simp))
    · rcases hall (some i, false) (by simp) with h5 | h5
      · simp at h5
      · simp at h5; exact hi h5
