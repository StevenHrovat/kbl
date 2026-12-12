import Mathlib

/-!
# MonoRect: a monochromatic (a+1) x (b+1) rectangle in a q-coloured r x c grid, by double pigeonhole

KBL toolkit brick (council run-1536, pnp/2026-12-12-1536, Entropy). Created with AI assistance.
Needed by: OpenGoat pnp rows of the 8c416ed2b21f family (owner lead-equal), whose asks read
"Specialize the rectangle bound for two zero sides on mixed pairs. Use 9 rows of one colour against 673 of
the other." (458ae32494cc, open, og show 15:37 CET 2026-12-12) and "... for one zero side on mixed pairs.
Use 5 rows of one colour against 41 of the other." (2b1ee3028197, verified on another account's proof).
Both statements are proved unchanged below as instances of `mono_rect`.

Plainly: in each column some colour sits on a+1 rows (q*a < r); the column's (row set, colour) label lies in
a set of C(r, a+1) * q labels; if that times b is < c, some label is shared by b+1 columns.
Break (hit): the counting bound is not sharp for the statement; it only says where this argument stops.
-/

namespace MonoRect

/-- One column: some colour sits on an (a+1)-set of rows, when `q * a < r`. -/
theorem col_set {r c q a : ℕ} (E : Fin r → Fin c → Fin q) (h1 : q * a < r) (j : Fin c) :
    ∃ p : Finset (Fin r) × Fin q, p.1.card = a + 1 ∧ ∀ i ∈ p.1, E i j = p.2 := by
  have h : (Finset.univ : Finset (Fin q)).card * a < (Finset.univ : Finset (Fin r)).card := by
    simpa using h1
  obtain ⟨x, -, hx⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (f := fun i => E i j) (fun i _ => Finset.mem_univ _) h
  obtain ⟨A, hA, hAc⟩ := Finset.exists_subset_card_eq (n := a + 1) hx
  exact ⟨(A, x), hAc, fun i hi => by simpa using hA hi⟩

/-- Double pigeonhole: `q * a < r` and `C(r, a+1) * q * b < c` force a monochromatic
(a+1) x (b+1) rectangle. -/
theorem mono_rect {r c q a b : ℕ} (E : Fin r → Fin c → Fin q) (h1 : q * a < r)
    (h2 : r.choose (a + 1) * q * b < c) :
    ∃ A : Finset (Fin r), A.card = a + 1 ∧ ∃ B : Finset (Fin c), B.card = b + 1 ∧
      ∃ x, ∀ i ∈ A, ∀ j ∈ B, E i j = x := by
  choose f hf1 hf2 using col_set E h1
  obtain ⟨t, ht⟩ : ∃ t : Finset (Finset (Fin r) × Fin q),
      t = (Finset.univ.powersetCard (a + 1)) ×ˢ Finset.univ := ⟨_, rfl⟩
  have hmaps : ∀ j ∈ (Finset.univ : Finset (Fin c)), f j ∈ t := by
    intro j _
    simp [ht, Finset.mem_powersetCard, hf1 j]
  have hcard : t.card * b < (Finset.univ : Finset (Fin c)).card := by
    rw [ht, Finset.card_product, Finset.card_powersetCard, Finset.card_univ, Finset.card_univ,
      Finset.card_univ, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]
    exact h2
  obtain ⟨y, -, hy⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to (n := b) hmaps hcard
  obtain ⟨B, hB, hBc⟩ := Finset.exists_subset_card_eq (n := b + 1) hy
  refine ⟨y.1, ?_, B, hBc, y.2, fun i hi j hj => ?_⟩
  · obtain ⟨j0, hj0⟩ : B.Nonempty := by rw [← Finset.card_pos, hBc]; omega
    have h0 : f j0 = y := by simpa using hB hj0
    rw [← h0]; exact hf1 j0
  · have hfj : f j = y := by simpa using hB hj
    have := hf2 j i (by rw [hfj]; exact hi)
    rw [this, hfj]

/-- Row 458ae32494cc, statement unchanged: 9 x 673, 4 colours (4*2 < 9; 84*4*2 = 672 < 673). -/
theorem rect_9_673 : ∀ (E : Fin 9 → Fin 673 → Fin 4), ∃ A : Finset (Fin 9), A.card = 3 ∧ ∃ B : Finset (Fin 673), B.card = 3 ∧ ∃ b, ∀ i ∈ A, ∀ j ∈ B, E i j = b := by
  intro E
  have h93 : Nat.choose 9 3 = 84 := by decide
  exact mono_rect (a := 2) (b := 2) E (by norm_num) (by rw [h93]; norm_num)

/-- Row 2b1ee3028197, statement unchanged: 5 x 41, 2 colours (2*2 < 5; 10*2*2 = 40 < 41). -/
theorem rect_5_41 : ∀ (E : Fin 5 → Fin 41 → Fin 2), ∃ A : Finset (Fin 5), A.card = 3 ∧ ∃ B : Finset (Fin 41), B.card = 3 ∧ ∃ b, ∀ i ∈ A, ∀ j ∈ B, E i j = b := by
  intro E
  have h53 : Nat.choose 5 3 = 10 := by decide
  exact mono_rect (a := 2) (b := 2) E (by norm_num) (by rw [h53]; norm_num)

end MonoRect

#print axioms MonoRect.mono_rect
#print axioms MonoRect.rect_9_673
#print axioms MonoRect.rect_5_41
