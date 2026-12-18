import Mathlib

/-!
DMP / PDL IM Frame (fac392faf12f — All-field dynamic degree-four B_K(G)-PC palette indicator
centrality and idempotency, char K ≠ 3):
- COUNT: field K with (3 : K) ≠ 0, simple graph G on V, K-submodule I ⊆ FreeAlgebra K V closed
  under left/right multiplication by generators X_v := FreeAlgebra.ι K v on degree-≤3 elements,
  containing (R1) X_v^2 - 1, (R2) X_u X_v + X_v X_u + 1 for G.Adj u v, and (R3) X_a X_b X_c - X_c X_b X_a;
  palette triangle (T, F, B), vertex a adjacent to B, arbitrary vertex w; indicator Y = (X_F - X_T)(X_a - X_T).
- Brick: BKPalettePC (dynamic degree-4 S_3-reflection / B_K(G)-PC palette algebra over any field with 3 ≠ 0).
- Quoted source: hub task fac392faf12f statement ("All-field dynamic degree-four B_K(G)-PC palette
  indicator centrality and idempotency (char not 3): for a palette triangle (T, F, B), vertex a adjacent
  to B, and any vertex w, prove Y = (X_F - X_T)*(X_a - X_T) commutes with X_w modulo I and satisfies
  Y^2 - 3*Y in I.").
- WHY-LINKS:
  (1) Palette sum S := X_T + X_F + X_B ∈ I: S anticommutes with X_T, X_F, X_B mod I (deg 2);
      with R3 this forces (X_T X_F - X_F X_T) S ∈ I (deg 3); one deg-4 step using X_T X_F X_T + X_T + X_F ∈ I
      drops to (X_T + 2 X_F) S ∈ I (deg 2); combining with T ↔ F gives 3 S ∈ I, hence S ∈ I since 3 ≠ 0.
  (2) Reversal symmetry Y - Y^rev ∈ I (integer coeffs): U := X_F - X_T and V := X_a - X_T both
      anticommute with X_B mod I (deg 2); R3 gives (U V - V U) X_B ∈ I (deg 3); multiplying on the right
      by X_B and reducing X_B^2 - 1 yields Y - Y^rev ∈ I.
  (3) Centrality X_w Y - Y X_w ∈ I: R3 directly gives X_w Y - Y^rev X_w ∈ I, and (Y - Y^rev) X_w ∈ I
      since deg(Y - Y^rev) ≤ 2 ≤ 3.
  (4) Idempotency Y^2 - 3 Y ∈ I: using Y - Y^rev ∈ I and U^2 - 3 ∈ I reduces Y^2 - 3 Y to
      3 * (X_a - X_F)(X_a - X_T) mod I; an explicit all-integer (denom 1, valid in char 2 as well)
      degree-4 combination of S, Y - Y^rev, R1, R2, R3 places 3 * (X_a - X_F)(X_a - X_T) in I.
- TICKS: (1) -> S ∈ I; (2) -> Y - Y^rev ∈ I -> (3) centrality; (1)+(2)+(4) -> Y^2 - 3 Y ∈ I.
- BREAK: if (3 : K) = 0 (char 3), then X_v ↦ 1 satisfies X_v^2 - 1 = 0, X_u X_v + X_v X_u + 1 = 3 = 0,
  and R3, while S = 3 = 0 fails to eliminate palette degeneracy; (3 : K) ≠ 0 is used at step (1).
-/

namespace BKPalettePC

private def DegLE3 {K : Type} [Field K] {V : Type} (p : FreeAlgebra K V) : Prop :=
  ∃ (k : ℕ) (c : Fin k → K) (l : Fin k → List V),
    (∀ i, (l i).length ≤ 3) ∧ p = ∑ i : Fin k, c i • ((l i).map (FreeAlgebra.ι K)).prod

private lemma degLE3_zero {K : Type} [Field K] {V : Type} : DegLE3 (0 : FreeAlgebra K V) :=
  ⟨0, Fin.elim0, Fin.elim0, fun i => i.elim0, by simp⟩

private lemma degLE3_word {K : Type} [Field K] {V : Type} (xs : List V) (h : xs.length ≤ 3) :
    DegLE3 ((xs.map (FreeAlgebra.ι K)).prod) :=
  ⟨1, fun _ => 1, fun _ => xs, fun _ => h, by simp⟩

private lemma degLE3_one {K : Type} [Field K] {V : Type} : DegLE3 (1 : FreeAlgebra K V) := by
  simpa using degLE3_word (K := K) ([] : List V) (by simp)

private lemma degLE3_var {K : Type} [Field K] {V : Type} (v : V) :
    DegLE3 (FreeAlgebra.ι K v) := by
  simpa using degLE3_word (K := K) [v] (by simp)

private lemma degLE3_mul2 {K : Type} [Field K] {V : Type} (u v : V) :
    DegLE3 (FreeAlgebra.ι K u * FreeAlgebra.ι K v) := by
  simpa using degLE3_word (K := K) [u, v] (by simp)

private lemma degLE3_mul3 {K : Type} [Field K] {V : Type} (u v w : V) :
    DegLE3 (FreeAlgebra.ι K u * FreeAlgebra.ι K v * FreeAlgebra.ι K w) := by
  simpa [mul_assoc] using degLE3_word (K := K) [u, v, w] (by simp)

private lemma degLE3_smul {K : Type} [Field K] {V : Type} (a : K) {p : FreeAlgebra K V}
    (hp : DegLE3 p) : DegLE3 (a • p) := by
  rcases hp with ⟨k, c, l, hl, rfl⟩
  refine ⟨k, fun i => a * c i, l, hl, ?_⟩
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_smul]

private lemma degLE3_neg {K : Type} [Field K] {V : Type} {p : FreeAlgebra K V}
    (hp : DegLE3 p) : DegLE3 (-p) := by
  simpa using degLE3_smul (-1 : K) hp

private lemma degLE3_add {K : Type} [Field K] {V : Type} {p q : FreeAlgebra K V}
    (hp : DegLE3 p) (hq : DegLE3 q) : DegLE3 (p + q) := by
  rcases hp with ⟨k1, c1, l1, hl1, rfl⟩
  rcases hq with ⟨k2, c2, l2, hl2, rfl⟩
  refine ⟨k1 + k2, Fin.addCases c1 c2, Fin.addCases l1 l2, ?_, ?_⟩
  · intro i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simpa using hl1 j
    · simpa using hl2 j
  · rw [Fin.sum_univ_add]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => by simp
    · refine Finset.sum_congr rfl fun i _ => by simp

private lemma degLE3_sub {K : Type} [Field K] {V : Type} {p q : FreeAlgebra K V}
    (hp : DegLE3 p) (hq : DegLE3 q) : DegLE3 (p - q) := by
  rw [sub_eq_add_neg]
  exact degLE3_add hp (degLE3_neg hq)

private lemma degLE3_of_eq {K : Type} [Field K] {V : Type} {p q : FreeAlgebra K V}
    (h : p = q) (hq : DegLE3 q) : DegLE3 p := h ▸ hq

private lemma mem_palette_sum {K : Type} [Field K] (h3 : (3 : K) ≠ 0) {V : Type}
    (G : SimpleGraph V) (I : Submodule K (FreeAlgebra K V))
    (hR1 : ∀ v, FreeAlgebra.ι K v * FreeAlgebra.ι K v - 1 ∈ I)
    (hR2 : ∀ u v, G.Adj u v → FreeAlgebra.ι K u * FreeAlgebra.ι K v + FreeAlgebra.ι K v * FreeAlgebra.ι K u + 1 ∈ I)
    (hR3 : ∀ a b c, FreeAlgebra.ι K a * FreeAlgebra.ι K b * FreeAlgebra.ι K c - FreeAlgebra.ι K c * FreeAlgebra.ι K b * FreeAlgebra.ι K a ∈ I)
    (hR4 : ∀ (p : FreeAlgebra K V), p ∈ I → DegLE3 p → ∀ v : V, FreeAlgebra.ι K v * p ∈ I ∧ p * FreeAlgebra.ι K v ∈ I)
    (T F B : V) (hTF : G.Adj T F) (hFB : G.Adj F B) (hTB : G.Adj T B) :
    FreeAlgebra.ι K T + FreeAlgebra.ι K F + FreeAlgebra.ι K B ∈ I := by
  let xT := FreeAlgebra.ι K T
  let xF := FreeAlgebra.ι K F
  let xB := FreeAlgebra.ι K B
  let S := xT + xF + xB
  have hL : ∀ {p : FreeAlgebra K V}, p ∈ I → DegLE3 p → ∀ v : V, FreeAlgebra.ι K v * p ∈ I :=
    fun {p} hp hd v => (hR4 p hp hd v).1
  have hR : ∀ {p : FreeAlgebra K V}, p ∈ I → DegLE3 p → ∀ v : V, p * FreeAlgebra.ι K v ∈ I :=
    fun {p} hp hd v => (hR4 p hp hd v).2
  -- Helper: R1 and R2 have DegLE3
  have hdR1 : ∀ v : V, DegLE3 (FreeAlgebra.ι K v * FreeAlgebra.ι K v - 1) := fun v =>
    degLE3_sub (degLE3_mul2 v v) degLE3_one
  have hdR2 : ∀ u v : V, DegLE3 (FreeAlgebra.ι K u * FreeAlgebra.ι K v + FreeAlgebra.ι K v * FreeAlgebra.ι K u + 1) := fun u v =>
    degLE3_add (degLE3_add (degLE3_mul2 u v) (degLE3_mul2 v u)) degLE3_one
  -- Step 1: S * xT + xT * S ∈ I and S * xF + xF * S ∈ I
  have hST : S * xT + xT * S ∈ I := by
    have heq : S * xT + xT * S =
        (2 : K) • (xT * xT - 1) + (xF * xT + xT * xF + 1) + (xB * xT + xT * xB + 1) := by
      dsimp only [S]; rw [two_smul]; noncomm_ring
    rw [heq]
    exact I.add_mem (I.add_mem (I.smul_mem 2 (hR1 T)) (hR2 F T hTF.symm)) (hR2 B T hTB.symm)
  have hdST : DegLE3 (S * xT + xT * S) := by
    refine degLE3_of_eq (q := (xT * xT + xF * xT + xB * xT) + (xT * xT + xT * xF + xT * xB))
      (by dsimp only [S]; noncomm_ring) ?_
    exact degLE3_add
      (degLE3_add (degLE3_add (degLE3_mul2 T T) (degLE3_mul2 F T)) (degLE3_mul2 B T))
      (degLE3_add (degLE3_add (degLE3_mul2 T T) (degLE3_mul2 T F)) (degLE3_mul2 T B))
  have hSF : S * xF + xF * S ∈ I := by
    have heq : S * xF + xF * S =
        (2 : K) • (xF * xF - 1) + (xT * xF + xF * xT + 1) + (xB * xF + xF * xB + 1) := by
      dsimp only [S]; rw [two_smul]; noncomm_ring
    rw [heq]
    exact I.add_mem (I.add_mem (I.smul_mem 2 (hR1 F)) (hR2 T F hTF)) (hR2 B F hFB.symm)
  have hdSF : DegLE3 (S * xF + xF * S) := by
    refine degLE3_of_eq (q := (xT * xF + xF * xF + xB * xF) + (xF * xT + xF * xF + xF * xB))
      (by dsimp only [S]; noncomm_ring) ?_
    exact degLE3_add
      (degLE3_add (degLE3_add (degLE3_mul2 T F) (degLE3_mul2 F F)) (degLE3_mul2 B F))
      (degLE3_add (degLE3_add (degLE3_mul2 F T) (degLE3_mul2 F F)) (degLE3_mul2 F B))
  -- Step 2: u*v*u + u + v ∈ I for adjacent u, v
  have huvu : ∀ u v : V, G.Adj u v →
      FreeAlgebra.ι K u * FreeAlgebra.ι K v * FreeAlgebra.ι K u + FreeAlgebra.ι K u + FreeAlgebra.ι K v ∈ I := by
    intro u v huv
    have h1 := hL (hR2 u v huv) (hdR2 u v) u
    have h2 := hR (hR1 u) (hdR1 u) v
    have heq : FreeAlgebra.ι K u * FreeAlgebra.ι K v * FreeAlgebra.ι K u + FreeAlgebra.ι K u + FreeAlgebra.ι K v =
        FreeAlgebra.ι K u * (FreeAlgebra.ι K u * FreeAlgebra.ι K v + FreeAlgebra.ι K v * FreeAlgebra.ι K u + 1) -
        (FreeAlgebra.ι K u * FreeAlgebra.ι K u - 1) * FreeAlgebra.ι K v := by noncomm_ring
    rw [heq]
    exact I.sub_mem h1 h2
  have hduvu : ∀ u v : V,
      DegLE3 (FreeAlgebra.ι K u * FreeAlgebra.ι K v * FreeAlgebra.ι K u + FreeAlgebra.ι K u + FreeAlgebra.ι K v) :=
    fun u v => degLE3_add (degLE3_add (degLE3_mul3 u v u) (degLE3_var u)) (degLE3_var v)
  -- Step 3: (xT * xF - xF * xT) * S ∈ I
  have hcommS : (xT * xF - xF * xT) * S ∈ I := by
    have h1 := hR hST hdST F
    have h2 := hL hSF hdSF T
    have h3a := hR3 T T F
    have h3b := hR3 F T F
    have h3c := hR3 B T F
    have heq : (xT * xF - xF * xT) * S =
        (xT * (S * xF + xF * S) - (S * xT + xT * S) * xF) +
        ((xT * xT * xF - xF * xT * xT) + (xF * xT * xF - xF * xT * xF) + (xB * xT * xF - xF * xT * xB)) := by
      dsimp only [S]; noncomm_ring
    rw [heq]
    exact I.add_mem (I.sub_mem h2 h1) (I.add_mem (I.add_mem h3a h3b) h3c)
  have hdcommS : DegLE3 ((xT * xF - xF * xT) * S) := by
    refine degLE3_of_eq
      (q := (xT * xF * xT + xT * xF * xF + xT * xF * xB) - (xF * xT * xT + xF * xT * xF + xF * xT * xB))
      (by dsimp only [S]; noncomm_ring) ?_
    exact degLE3_sub
      (degLE3_add (degLE3_add (degLE3_mul3 T F T) (degLE3_mul3 T F F)) (degLE3_mul3 T F B))
      (degLE3_add (degLE3_add (degLE3_mul3 F T T) (degLE3_mul3 F T F)) (degLE3_mul3 F T B))
  -- Helper: p * S ∈ I whenever p ∈ I and DegLE3 p
  have hmulS : ∀ {p : FreeAlgebra K V}, p ∈ I → DegLE3 p → p * S ∈ I := by
    intro p hp hd
    have heq : p * S = p * xT + p * xF + p * xB := by dsimp only [S]; noncomm_ring
    rw [heq]
    exact I.add_mem (I.add_mem (hR hp hd T) (hR hp hd F)) (hR hp hd B)
  -- Step 4: (xT + 2 • xF) * S ∈ I and (xF + 2 • xT) * S ∈ I
  have hT2F : (xT + (2 : K) • xF) * S ∈ I := by
    have h1 := hL hcommS hdcommS T
    have h2 := hmulS (hR (hR1 T) (hdR1 T) F)
      (degLE3_of_eq (q := xT * xT * xF - xF) (by noncomm_ring) (degLE3_sub (degLE3_mul3 T T F) (degLE3_var F)))
    have h3 := hmulS (huvu T F hTF) (hduvu T F)
    have heq : (xT + (2 : K) • xF) * S =
        xT * ((xT * xF - xF * xT) * S) - ((xT * xT - 1) * xF) * S + (xT * xF * xT + xT + xF) * S := by
      rw [two_smul]; noncomm_ring
    rw [heq]
    exact I.add_mem (I.sub_mem h1 h2) h3
  have hdT2F : DegLE3 ((xT + (2 : K) • xF) * S) := by
    refine degLE3_of_eq
      (q := (xT * xT + xT * xF + xT * xB) + (2 : K) • (xF * xT + xF * xF + xF * xB))
      (by dsimp only [S]; rw [two_smul, two_smul]; noncomm_ring) ?_
    exact degLE3_add
      (degLE3_add (degLE3_add (degLE3_mul2 T T) (degLE3_mul2 T F)) (degLE3_mul2 T B))
      (degLE3_smul 2 (degLE3_add (degLE3_add (degLE3_mul2 F T) (degLE3_mul2 F F)) (degLE3_mul2 F B)))
  have hF2T : (xF + (2 : K) • xT) * S ∈ I := by
    have hcommS' : (xF * xT - xT * xF) * S ∈ I := by
      have heq : (xF * xT - xT * xF) * S = -((xT * xF - xF * xT) * S) := by noncomm_ring
      rw [heq]; exact I.neg_mem hcommS
    have hdcommS' : DegLE3 ((xF * xT - xT * xF) * S) :=
      degLE3_of_eq (by noncomm_ring) (degLE3_neg hdcommS)
    have h1 := hL hcommS' hdcommS' F
    have h2 := hmulS (hR (hR1 F) (hdR1 F) T)
      (degLE3_of_eq (q := xF * xF * xT - xT) (by noncomm_ring) (degLE3_sub (degLE3_mul3 F F T) (degLE3_var T)))
    have h3 := hmulS (huvu F T hTF.symm) (hduvu F T)
    have heq : (xF + (2 : K) • xT) * S =
        xF * ((xF * xT - xT * xF) * S) - ((xF * xF - 1) * xT) * S + (xF * xT * xF + xF + xT) * S := by
      rw [two_smul]; noncomm_ring
    rw [heq]
    exact I.add_mem (I.sub_mem h1 h2) h3
  have hdF2T : DegLE3 ((xF + (2 : K) • xT) * S) := by
    refine degLE3_of_eq
      (q := (xF * xT + xF * xF + xF * xB) + (2 : K) • (xT * xT + xT * xF + xT * xB))
      (by dsimp only [S]; rw [two_smul, two_smul]; noncomm_ring) ?_
    exact degLE3_add
      (degLE3_add (degLE3_add (degLE3_mul2 F T) (degLE3_mul2 F F)) (degLE3_mul2 F B))
      (degLE3_smul 2 (degLE3_add (degLE3_add (degLE3_mul2 T T) (degLE3_mul2 T F)) (degLE3_mul2 T B)))
  -- Step 5: 3 • S ∈ I, hence S ∈ I
  have h3S : (3 : K) • S ∈ I := by
    have h1 := hL hT2F hdT2F F
    have h2 := hL hF2T hdF2T T
    have h3 := hmulS (hR1 F) (hdR1 F)
    have h4 := hmulS (hR1 T) (hdR1 T)
    have h5 := hmulS (hR2 F T hTF.symm) (hdR2 F T)
    have heq : (3 : K) • S =
        xF * ((xT + (2 : K) • xF) * S) + xT * ((xF + (2 : K) • xT) * S) -
        (2 : K) • ((xF * xF - 1) * S) - (2 : K) • ((xT * xT - 1) * S) -
        (xF * xT + xT * xF + 1) * S := by
      have h3eq : (3 : K) • S = S + S + S := by
        rw [show (3 : K) = 1 + 1 + 1 by norm_num, add_smul, add_smul, one_smul]
      rw [h3eq, two_smul, two_smul, two_smul, two_smul]; noncomm_ring
    rw [heq]
    exact I.sub_mem (I.sub_mem (I.sub_mem (I.add_mem h1 h2) (I.smul_mem 2 h3)) (I.smul_mem 2 h4)) h5
  have hS := I.smul_mem (3 : K)⁻¹ h3S
  rwa [inv_smul_smul₀ h3] at hS

private lemma mem_Y_sub_Yrev {K : Type} [Field K] {V : Type}
    (G : SimpleGraph V) (I : Submodule K (FreeAlgebra K V))
    (hR1 : ∀ v, FreeAlgebra.ι K v * FreeAlgebra.ι K v - 1 ∈ I)
    (hR2 : ∀ u v, G.Adj u v → FreeAlgebra.ι K u * FreeAlgebra.ι K v + FreeAlgebra.ι K v * FreeAlgebra.ι K u + 1 ∈ I)
    (hR3 : ∀ a b c, FreeAlgebra.ι K a * FreeAlgebra.ι K b * FreeAlgebra.ι K c - FreeAlgebra.ι K c * FreeAlgebra.ι K b * FreeAlgebra.ι K a ∈ I)
    (hR4 : ∀ (p : FreeAlgebra K V), p ∈ I → DegLE3 p → ∀ v : V, FreeAlgebra.ι K v * p ∈ I ∧ p * FreeAlgebra.ι K v ∈ I)
    (T F B a : V) (hFB : G.Adj F B) (hTB : G.Adj T B) (haB : G.Adj a B) :
    (FreeAlgebra.ι K F - FreeAlgebra.ι K T) * (FreeAlgebra.ι K a - FreeAlgebra.ι K T) -
    (FreeAlgebra.ι K a - FreeAlgebra.ι K T) * (FreeAlgebra.ι K F - FreeAlgebra.ι K T) ∈ I := by
  let xT := FreeAlgebra.ι K T
  let xF := FreeAlgebra.ι K F
  let xB := FreeAlgebra.ι K B
  let xa := FreeAlgebra.ι K a
  let U := xF - xT
  let W := xa - xT
  have hL : ∀ {p : FreeAlgebra K V}, p ∈ I → DegLE3 p → ∀ v : V, FreeAlgebra.ι K v * p ∈ I :=
    fun {p} hp hd v => (hR4 p hp hd v).1
  have hR : ∀ {p : FreeAlgebra K V}, p ∈ I → DegLE3 p → ∀ v : V, p * FreeAlgebra.ι K v ∈ I :=
    fun {p} hp hd v => (hR4 p hp hd v).2
  have hUB : U * xB + xB * U ∈ I := by
    have heq : U * xB + xB * U = (xF * xB + xB * xF + 1) - (xT * xB + xB * xT + 1) := by
      dsimp only [U]; noncomm_ring
    rw [heq]; exact I.sub_mem (hR2 F B hFB) (hR2 T B hTB)
  have hdUB : DegLE3 (U * xB + xB * U) :=
    degLE3_of_eq (q := (xF * xB - xT * xB) + (xB * xF - xB * xT)) (by dsimp only [U]; noncomm_ring)
      (degLE3_add (degLE3_sub (degLE3_mul2 F B) (degLE3_mul2 T B))
                  (degLE3_sub (degLE3_mul2 B F) (degLE3_mul2 B T)))
  have hWB : W * xB + xB * W ∈ I := by
    have heq : W * xB + xB * W = (xa * xB + xB * xa + 1) - (xT * xB + xB * xT + 1) := by
      dsimp only [W]; noncomm_ring
    rw [heq]; exact I.sub_mem (hR2 a B haB) (hR2 T B hTB)
  have hdWB : DegLE3 (W * xB + xB * W) :=
    degLE3_of_eq (q := (xa * xB - xT * xB) + (xB * xa - xB * xT)) (by dsimp only [W]; noncomm_ring)
      (degLE3_add (degLE3_sub (degLE3_mul2 a B) (degLE3_mul2 T B))
                  (degLE3_sub (degLE3_mul2 B a) (degLE3_mul2 B T)))
  -- (U * W - W * U) * xB ∈ I
  have hcommB : (U * W - W * U) * xB ∈ I := by
    have h1 : (U * xB + xB * U) * W ∈ I := by
      have heq : (U * xB + xB * U) * W = (U * xB + xB * U) * xa - (U * xB + xB * U) * xT := by
        dsimp only [W]; noncomm_ring
      rw [heq]; exact I.sub_mem (hR hUB hdUB a) (hR hUB hdUB T)
    have h2 : U * (W * xB + xB * W) ∈ I := by
      have heq : U * (W * xB + xB * W) = xF * (W * xB + xB * W) - xT * (W * xB + xB * W) := by
        dsimp only [U]; noncomm_ring
      rw [heq]; exact I.sub_mem (hL hWB hdWB F) (hL hWB hdWB T)
    have h3 : xB * U * W - W * U * xB ∈ I := by
      have heq : xB * U * W - W * U * xB =
          (xB * xF * xa - xa * xF * xB) - (xB * xF * xT - xT * xF * xB) -
          (xB * xT * xa - xa * xT * xB) + (xB * xT * xT - xT * xT * xB) := by
        dsimp only [U, W]; noncomm_ring
      rw [heq]
      exact I.add_mem (I.sub_mem (I.sub_mem (hR3 B F a) (hR3 B F T)) (hR3 B T a)) (hR3 B T T)
    have heq : (U * W - W * U) * xB = (U * (W * xB + xB * W) - (U * xB + xB * U) * W) + (xB * U * W - W * U * xB) := by
      noncomm_ring
    rw [heq]; exact I.add_mem (I.sub_mem h2 h1) h3
  have hdcommB : DegLE3 ((U * W - W * U) * xB) := by
    refine degLE3_of_eq
      (q := ((xF * xa * xB - xF * xT * xB) - (xT * xa * xB - xT * xT * xB)) -
            ((xa * xF * xB - xa * xT * xB) - (xT * xF * xB - xT * xT * xB)))
      (by dsimp only [U, W]; noncomm_ring) ?_
    exact degLE3_sub
      (degLE3_sub (degLE3_sub (degLE3_mul3 F a B) (degLE3_mul3 F T B))
                  (degLE3_sub (degLE3_mul3 T a B) (degLE3_mul3 T T B)))
      (degLE3_sub (degLE3_sub (degLE3_mul3 a F B) (degLE3_mul3 a T B))
                  (degLE3_sub (degLE3_mul3 T F B) (degLE3_mul3 T T B)))
  -- Multiply right by xB and cancel xB^2 - 1
  have hB2 := hR1 B
  have hdB2 : DegLE3 (xB * xB - 1) := degLE3_sub (degLE3_mul2 B B) degLE3_one
  have hWB2 : W * (xB * xB - 1) ∈ I := by
    have heq : W * (xB * xB - 1) = xa * (xB * xB - 1) - xT * (xB * xB - 1) := by dsimp only [W]; noncomm_ring
    rw [heq]; exact I.sub_mem (hL hB2 hdB2 a) (hL hB2 hdB2 T)
  have hdWB2 : DegLE3 (W * (xB * xB - 1)) :=
    degLE3_of_eq (q := (xa * xB * xB - xa) - (xT * xB * xB - xT)) (by dsimp only [W]; noncomm_ring)
      (degLE3_sub (degLE3_sub (degLE3_mul3 a B B) (degLE3_var a))
                  (degLE3_sub (degLE3_mul3 T B B) (degLE3_var T)))
  have hUB2 : U * (xB * xB - 1) ∈ I := by
    have heq : U * (xB * xB - 1) = xF * (xB * xB - 1) - xT * (xB * xB - 1) := by dsimp only [U]; noncomm_ring
    rw [heq]; exact I.sub_mem (hL hB2 hdB2 F) (hL hB2 hdB2 T)
  have hdUB2 : DegLE3 (U * (xB * xB - 1)) :=
    degLE3_of_eq (q := (xF * xB * xB - xF) - (xT * xB * xB - xT)) (by dsimp only [U]; noncomm_ring)
      (degLE3_sub (degLE3_sub (degLE3_mul3 F B B) (degLE3_var F))
                  (degLE3_sub (degLE3_mul3 T B B) (degLE3_var T)))
  have hUWB2 : U * (W * (xB * xB - 1)) ∈ I := by
    have heq : U * (W * (xB * xB - 1)) = xF * (W * (xB * xB - 1)) - xT * (W * (xB * xB - 1)) := by
      dsimp only [U]; noncomm_ring
    rw [heq]; exact I.sub_mem (hL hWB2 hdWB2 F) (hL hWB2 hdWB2 T)
  have hWUB2 : W * (U * (xB * xB - 1)) ∈ I := by
    have heq : W * (U * (xB * xB - 1)) = xa * (U * (xB * xB - 1)) - xT * (U * (xB * xB - 1)) := by
      dsimp only [W]; noncomm_ring
    rw [heq]; exact I.sub_mem (hL hUB2 hdUB2 a) (hL hUB2 hdUB2 T)
  have heq : U * W - W * U = ((U * W - W * U) * xB) * xB - (U * (W * (xB * xB - 1)) - W * (U * (xB * xB - 1))) := by
    noncomm_ring
  rw [heq]
  exact I.sub_mem (hR hcommB hdcommB B) (I.sub_mem hUWB2 hWUB2)

private lemma mem_3W {K : Type} [Field K] (h3 : (3 : K) ≠ 0) {V : Type}
    (G : SimpleGraph V) (I : Submodule K (FreeAlgebra K V))
    (hR1 : ∀ v, FreeAlgebra.ι K v * FreeAlgebra.ι K v - 1 ∈ I)
    (hR2 : ∀ u v, G.Adj u v → FreeAlgebra.ι K u * FreeAlgebra.ι K v + FreeAlgebra.ι K v * FreeAlgebra.ι K u + 1 ∈ I)
    (hR3 : ∀ a b c, FreeAlgebra.ι K a * FreeAlgebra.ι K b * FreeAlgebra.ι K c - FreeAlgebra.ι K c * FreeAlgebra.ι K b * FreeAlgebra.ι K a ∈ I)
    (hR4 : ∀ (p : FreeAlgebra K V), p ∈ I → DegLE3 p → ∀ v : V, FreeAlgebra.ι K v * p ∈ I ∧ p * FreeAlgebra.ι K v ∈ I)
    (T F B a : V) (hTF : G.Adj T F) (hFB : G.Adj F B) (hTB : G.Adj T B) (haB : G.Adj a B) :
    (3 : K) • ((FreeAlgebra.ι K a - FreeAlgebra.ι K F) * (FreeAlgebra.ι K a - FreeAlgebra.ι K T)) ∈ I := by
  let xT := FreeAlgebra.ι K T
  let xF := FreeAlgebra.ι K F
  let xB := FreeAlgebra.ι K B
  let xa := FreeAlgebra.ι K a
  let S := xT + xF + xB
  let D := (xF - xT) * (xa - xT) - (xa - xT) * (xF - xT)
  have hL : ∀ {p : FreeAlgebra K V}, p ∈ I → DegLE3 p → ∀ v : V, FreeAlgebra.ι K v * p ∈ I :=
    fun {p} hp hd v => (hR4 p hp hd v).1
  have hR : ∀ {p : FreeAlgebra K V}, p ∈ I → DegLE3 p → ∀ v : V, p * FreeAlgebra.ι K v ∈ I :=
    fun {p} hp hd v => (hR4 p hp hd v).2
  have hS : S ∈ I := mem_palette_sum h3 G I hR1 hR2 hR3 hR4 T F B hTF hFB hTB
  have hdS : DegLE3 S := degLE3_add (degLE3_add (degLE3_var T) (degLE3_var F)) (degLE3_var B)
  have hD : D ∈ I := mem_Y_sub_Yrev G I hR1 hR2 hR3 hR4 T F B a hFB hTB haB
  have hdD : DegLE3 D :=
    degLE3_of_eq (q := (xF * xa - xa * xF) - (xF * xT - xT * xF) - (xT * xa - xa * xT))
      (by dsimp only [D]; noncomm_ring)
      (degLE3_sub (degLE3_sub (degLE3_sub (degLE3_mul2 F a) (degLE3_mul2 a F))
                              (degLE3_sub (degLE3_mul2 F T) (degLE3_mul2 T F)))
                  (degLE3_sub (degLE3_mul2 T a) (degLE3_mul2 a T)))
  -- Helpers for deg-3 S-terms and R1-terms
  have hmulS_lr : ∀ u v : V, FreeAlgebra.ι K u * S * FreeAlgebra.ι K v ∈ I ∧ DegLE3 (FreeAlgebra.ι K u * S * FreeAlgebra.ι K v) := by
    intro u v
    have h1 := hL hS hdS u
    have hd1 : DegLE3 (FreeAlgebra.ι K u * S) :=
      degLE3_of_eq (q := FreeAlgebra.ι K u * xT + FreeAlgebra.ι K u * xF + FreeAlgebra.ι K u * xB)
        (by dsimp only [S]; noncomm_ring)
        (degLE3_add (degLE3_add (degLE3_mul2 u T) (degLE3_mul2 u F)) (degLE3_mul2 u B))
    refine ⟨hR h1 hd1 v, ?_⟩
    exact degLE3_of_eq
      (q := FreeAlgebra.ι K u * xT * FreeAlgebra.ι K v + FreeAlgebra.ι K u * xF * FreeAlgebra.ι K v + FreeAlgebra.ι K u * xB * FreeAlgebra.ι K v)
      (by dsimp only [S]; noncomm_ring)
      (degLE3_add (degLE3_add (degLE3_mul3 u T v) (degLE3_mul3 u F v)) (degLE3_mul3 u B v))
  have hdR1 : ∀ v : V, DegLE3 (FreeAlgebra.ι K v * FreeAlgebra.ι K v - 1) :=
    fun v => degLE3_sub (degLE3_mul2 v v) degLE3_one
  have hLR1 : ∀ u v : V, FreeAlgebra.ι K u * (FreeAlgebra.ι K v * FreeAlgebra.ι K v - 1) ∈ I ∧
      DegLE3 (FreeAlgebra.ι K u * (FreeAlgebra.ι K v * FreeAlgebra.ι K v - 1)) := fun u v =>
    ⟨hL (hR1 v) (hdR1 v) u,
     degLE3_of_eq (q := FreeAlgebra.ι K u * FreeAlgebra.ι K v * FreeAlgebra.ι K v - FreeAlgebra.ι K u)
       (by noncomm_ring) (degLE3_sub (degLE3_mul3 u v v) (degLE3_var u))⟩
  have hRR1 : ∀ u v : V, (FreeAlgebra.ι K v * FreeAlgebra.ι K v - 1) * FreeAlgebra.ι K u ∈ I ∧
      DegLE3 ((FreeAlgebra.ι K v * FreeAlgebra.ι K v - 1) * FreeAlgebra.ι K u) := fun u v =>
    ⟨hR (hR1 v) (hdR1 v) u,
     degLE3_of_eq (q := FreeAlgebra.ι K v * FreeAlgebra.ι K v * FreeAlgebra.ι K u - FreeAlgebra.ι K u)
       (by noncomm_ring) (degLE3_sub (degLE3_mul3 v v u) (degLE3_var u))⟩
  have hdR3 : DegLE3 (xT * xF * xa - xa * xF * xT) :=
    degLE3_sub (degLE3_mul3 T F a) (degLE3_mul3 a F T)
  have hDF : D * xF ∈ I := hR hD hdD F
  have hdDF : DegLE3 (D * xF) :=
    degLE3_of_eq
      (q := (xF * xa * xF - xa * xF * xF) - (xF * xT * xF - xT * xF * xF) - (xT * xa * xF - xa * xT * xF))
      (by dsimp only [D]; noncomm_ring)
      (degLE3_sub (degLE3_sub (degLE3_sub (degLE3_mul3 F a F) (degLE3_mul3 a F F))
                              (degLE3_sub (degLE3_mul3 F T F) (degLE3_mul3 T F F)))
                  (degLE3_sub (degLE3_mul3 T a F) (degLE3_mul3 a T F)))
  -- Assemble the exact 31-term integer-coefficient identity for 3 • (xa - xF) * (xa - xT)
  let t1  := -D
  let t2  := -(xT * xT - 1)
  let t3  := -(xF * xF - 1)
  let t4  := (3 : K) • (xa * xa - 1)
  let t5  := xT * xF + xF * xT + 1
  let t6  := xF * (xT * S * xT)
  let t7  := -(xF * (xT * S * xa))
  let t8  := (D * xF) * xT
  let t9  := xF * (xF * S * xT)
  let t10 := -((xF * S * xB) * xT)
  let t11 := (xF * S * xB) * xa
  let t12 := -(xF * (xF * S * xa))
  let t13 := xa * (xB * S * xT)
  let t14 := -((xa * S * xT) * xT)
  let t15 := -((xa * S * xF) * xT)
  let t16 := -(xF * (xT * (xT * xT - 1)))
  let t17 := xa * (xT * (xT * xT - 1))
  let t18 := -(xF * (xF * (xT * xT - 1)))
  let t19 := xa * (xF * (xT * xT - 1))
  let t20 := (xF * (xT * xT - 1)) * xa
  let t21 := ((xT * xT - 1) * xF) * xa
  let t22 := -((xT * (xF * xF - 1)) * xT)
  let t23 := -(xF * ((xF * xF - 1) * xT))
  let t24 := (2 : K) • (xa * ((xF * xF - 1) * xT))
  let t25 := ((xF * xF - 1) * xT) * xa
  let t26 := (xF * (xF * xF - 1)) * xa
  let t27 := xF * ((xB * xB - 1) * xT)
  let t28 := -(xa * ((xB * xB - 1) * xT))
  let t29 := -((xF * (xB * xB - 1)) * xa)
  let t30 := -(xT * (xT * xF * xa - xa * xF * xT))
  let t31 := xF * (xT * xF * xa - xa * xF * xT)
  have heq : (3 : K) • ((xa - xF) * (xa - xT)) =
      ((((((((((t1 + t2) + t3) + t4) + t5) + t6) + t7) + t8) + t9) + t10) +
       (((((((((t11 + t12) + t13) + t14) + t15) + t16) + t17) + t18) + t19) + t20)) +
      ((((((((((t21 + t22) + t23) + t24) + t25) + t26) + t27) + t28) + t29) + t30) + t31) := by
    dsimp only [t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12, t13, t14, t15, t16, t17, t18, t19,
      t20, t21, t22, t23, t24, t25, t26, t27, t28, t29, t30, t31, D, S]
    have h3eq : ∀ z : FreeAlgebra K V, (3 : K) • z = z + z + z := fun z => by
      rw [show (3 : K) = 1 + 1 + 1 by norm_num, add_smul, add_smul, one_smul]
    rw [h3eq, h3eq, two_smul]
    noncomm_ring
  rw [heq]
  have m1  : t1  ∈ I := I.neg_mem hD
  have m2  : t2  ∈ I := I.neg_mem (hR1 T)
  have m3  : t3  ∈ I := I.neg_mem (hR1 F)
  have m4  : t4  ∈ I := I.smul_mem 3 (hR1 a)
  have m5  : t5  ∈ I := hR2 T F hTF
  have m6  : t6  ∈ I := hL (hmulS_lr T T).1 (hmulS_lr T T).2 F
  have m7  : t7  ∈ I := I.neg_mem (hL (hmulS_lr T a).1 (hmulS_lr T a).2 F)
  have m8  : t8  ∈ I := hR hDF hdDF T
  have m9  : t9  ∈ I := hL (hmulS_lr F T).1 (hmulS_lr F T).2 F
  have m10 : t10 ∈ I := I.neg_mem (hR (hmulS_lr F B).1 (hmulS_lr F B).2 T)
  have m11 : t11 ∈ I := hR (hmulS_lr F B).1 (hmulS_lr F B).2 a
  have m12 : t12 ∈ I := I.neg_mem (hL (hmulS_lr F a).1 (hmulS_lr F a).2 F)
  have m13 : t13 ∈ I := hL (hmulS_lr B T).1 (hmulS_lr B T).2 a
  have m14 : t14 ∈ I := I.neg_mem (hR (hmulS_lr a T).1 (hmulS_lr a T).2 T)
  have m15 : t15 ∈ I := I.neg_mem (hR (hmulS_lr a F).1 (hmulS_lr a F).2 T)
  have m16 : t16 ∈ I := I.neg_mem (hL (hLR1 T T).1 (hLR1 T T).2 F)
  have m17 : t17 ∈ I := hL (hLR1 T T).1 (hLR1 T T).2 a
  have m18 : t18 ∈ I := I.neg_mem (hL (hLR1 F T).1 (hLR1 F T).2 F)
  have m19 : t19 ∈ I := hL (hLR1 F T).1 (hLR1 F T).2 a
  have m20 : t20 ∈ I := hR (hLR1 F T).1 (hLR1 F T).2 a
  have m21 : t21 ∈ I := hR (hRR1 F T).1 (hRR1 F T).2 a
  have m22 : t22 ∈ I := I.neg_mem (hR (hLR1 T F).1 (hLR1 T F).2 T)
  have m23 : t23 ∈ I := I.neg_mem (hL (hRR1 T F).1 (hRR1 T F).2 F)
  have m24 : t24 ∈ I := I.smul_mem 2 (hL (hRR1 T F).1 (hRR1 T F).2 a)
  have m25 : t25 ∈ I := hR (hRR1 T F).1 (hRR1 T F).2 a
  have m26 : t26 ∈ I := hR (hLR1 F F).1 (hLR1 F F).2 a
  have m27 : t27 ∈ I := hL (hRR1 T B).1 (hRR1 T B).2 F
  have m28 : t28 ∈ I := I.neg_mem (hL (hRR1 T B).1 (hRR1 T B).2 a)
  have m29 : t29 ∈ I := I.neg_mem (hR (hLR1 F B).1 (hLR1 F B).2 a)
  have m30 : t30 ∈ I := I.neg_mem (hL (hR3 T F a) hdR3 T)
  have m31 : t31 ∈ I := hL (hR3 T F a) hdR3 F
  exact I.add_mem
    (I.add_mem
      (I.add_mem (I.add_mem (I.add_mem (I.add_mem (I.add_mem (I.add_mem (I.add_mem (I.add_mem (I.add_mem m1 m2) m3) m4) m5) m6) m7) m8) m9) m10)
      (I.add_mem (I.add_mem (I.add_mem (I.add_mem (I.add_mem (I.add_mem (I.add_mem (I.add_mem (I.add_mem m11 m12) m13) m14) m15) m16) m17) m18) m19) m20))
    (I.add_mem (I.add_mem (I.add_mem (I.add_mem (I.add_mem (I.add_mem (I.add_mem (I.add_mem (I.add_mem (I.add_mem m21 m22) m23) m24) m25) m26) m27) m28) m29) m30) m31)

end BKPalettePC

theorem t_fac392faf12f :
  ∀ {K : Type} [Field K], (3 : K) ≠ 0 → ∀ {V : Type} (G : SimpleGraph V) (I : Submodule K (FreeAlgebra K V)),
    (∀ v, FreeAlgebra.ι K v * FreeAlgebra.ι K v - 1 ∈ I) →
    (∀ u v, G.Adj u v → FreeAlgebra.ι K u * FreeAlgebra.ι K v + FreeAlgebra.ι K v * FreeAlgebra.ι K u + 1 ∈ I) →
    (∀ a b c, FreeAlgebra.ι K a * FreeAlgebra.ι K b * FreeAlgebra.ι K c - FreeAlgebra.ι K c * FreeAlgebra.ι K b * FreeAlgebra.ι K a ∈ I) →
    (∀ (p : FreeAlgebra K V), p ∈ I → (∃ (k : ℕ) (c : Fin k → K) (l : Fin k → List V), (∀ i, (l i).length ≤ 3) ∧ p = ∑ i : Fin k, c i • ((l i).map (FreeAlgebra.ι K)).prod) → ∀ v : V, FreeAlgebra.ι K v * p ∈ I ∧ p * FreeAlgebra.ι K v ∈ I) →
    ∀ T F B a w : V, G.Adj T F → G.Adj F B → G.Adj T B → G.Adj a B →
    let Y : FreeAlgebra K V := (FreeAlgebra.ι K F - FreeAlgebra.ι K T) * (FreeAlgebra.ι K a - FreeAlgebra.ι K T);
    (FreeAlgebra.ι K w * Y - Y * FreeAlgebra.ι K w ∈ I) ∧ (Y * Y - (3 : K) • Y ∈ I) := by
  intro K _ h3 V G I hR1 hR2 hR3 hR4 T F B a w hTF hFB hTB haB
  dsimp only
  let xT := FreeAlgebra.ι K T
  let xF := FreeAlgebra.ι K F
  let xa := FreeAlgebra.ι K a
  let xw := FreeAlgebra.ι K w
  let U := xF - xT
  let W := xa - xT
  let Y := U * W
  let Yrev := W * U
  have hL : ∀ {p : FreeAlgebra K V}, p ∈ I → BKPalettePC.DegLE3 p → ∀ v : V, FreeAlgebra.ι K v * p ∈ I :=
    fun {p} hp hd v => (hR4 p hp hd v).1
  have hR : ∀ {p : FreeAlgebra K V}, p ∈ I → BKPalettePC.DegLE3 p → ∀ v : V, p * FreeAlgebra.ι K v ∈ I :=
    fun {p} hp hd v => (hR4 p hp hd v).2
  have hD : Y - Yrev ∈ I := BKPalettePC.mem_Y_sub_Yrev G I hR1 hR2 hR3 hR4 T F B a hFB hTB haB
  have hdD : BKPalettePC.DegLE3 (Y - Yrev) :=
    BKPalettePC.degLE3_of_eq (q := (xF * xa - xa * xF) - (xF * xT - xT * xF) - (xT * xa - xa * xT))
      (by dsimp only [Y, Yrev, U, W]; noncomm_ring)
      (BKPalettePC.degLE3_sub
        (BKPalettePC.degLE3_sub
          (BKPalettePC.degLE3_sub (BKPalettePC.degLE3_mul2 F a) (BKPalettePC.degLE3_mul2 a F))
          (BKPalettePC.degLE3_sub (BKPalettePC.degLE3_mul2 F T) (BKPalettePC.degLE3_mul2 T F)))
        (BKPalettePC.degLE3_sub (BKPalettePC.degLE3_mul2 T a) (BKPalettePC.degLE3_mul2 a T)))
  constructor
  · -- Centrality: xw * Y - Y * xw ∈ I
    have h1 : xw * Y - Yrev * xw ∈ I := by
      have heq : xw * Y - Yrev * xw =
          (xw * xF * xa - xa * xF * xw) - (xw * xF * xT - xT * xF * xw) -
          (xw * xT * xa - xa * xT * xw) + (xw * xT * xT - xT * xT * xw) := by
        dsimp only [Y, Yrev, U, W]; noncomm_ring
      rw [heq]
      exact I.add_mem (I.sub_mem (I.sub_mem (hR3 w F a) (hR3 w F T)) (hR3 w T a)) (hR3 w T T)
    have h2 : (Y - Yrev) * xw ∈ I := hR hD hdD w
    have heq : xw * Y - Y * xw = (xw * Y - Yrev * xw) - (Y - Yrev) * xw := by noncomm_ring
    rw [heq]
    exact I.sub_mem h1 h2
  · -- Idempotency: Y * Y - 3 • Y ∈ I
    have hDW : (Y - Yrev) * W ∈ I := by
      have heq : (Y - Yrev) * W = (Y - Yrev) * xa - (Y - Yrev) * xT := by dsimp only [W]; noncomm_ring
      rw [heq]; exact I.sub_mem (hR hD hdD a) (hR hD hdD T)
    have hdDW : BKPalettePC.DegLE3 ((Y - Yrev) * W) :=
      BKPalettePC.degLE3_of_eq
        (q := ((xF * xa * xa - xa * xF * xa) - (xF * xT * xa - xT * xF * xa) - (xT * xa * xa - xa * xT * xa)) -
              ((xF * xa * xT - xa * xF * xT) - (xF * xT * xT - xT * xF * xT) - (xT * xa * xT - xa * xT * xT)))
        (by dsimp only [Y, Yrev, U, W]; noncomm_ring)
        (BKPalettePC.degLE3_sub
          (BKPalettePC.degLE3_sub
            (BKPalettePC.degLE3_sub
              (BKPalettePC.degLE3_sub (BKPalettePC.degLE3_mul3 F a a) (BKPalettePC.degLE3_mul3 a F a))
              (BKPalettePC.degLE3_sub (BKPalettePC.degLE3_mul3 F T a) (BKPalettePC.degLE3_mul3 T F a)))
            (BKPalettePC.degLE3_sub (BKPalettePC.degLE3_mul3 T a a) (BKPalettePC.degLE3_mul3 a T a)))
          (BKPalettePC.degLE3_sub
            (BKPalettePC.degLE3_sub
              (BKPalettePC.degLE3_sub (BKPalettePC.degLE3_mul3 F a T) (BKPalettePC.degLE3_mul3 a F T))
              (BKPalettePC.degLE3_sub (BKPalettePC.degLE3_mul3 F T T) (BKPalettePC.degLE3_mul3 T F T)))
            (BKPalettePC.degLE3_sub (BKPalettePC.degLE3_mul3 T a T) (BKPalettePC.degLE3_mul3 a T T))))
    have hUDW : U * ((Y - Yrev) * W) ∈ I := by
      have heq : U * ((Y - Yrev) * W) = xF * ((Y - Yrev) * W) - xT * ((Y - Yrev) * W) := by
        dsimp only [U]; noncomm_ring
      rw [heq]; exact I.sub_mem (hL hDW hdDW F) (hL hDW hdDW T)
    have hU2 : U * U - (3 : K) • (1 : FreeAlgebra K V) ∈ I := by
      have heq : U * U - (3 : K) • (1 : FreeAlgebra K V) =
          (xF * xF - 1) + (xT * xT - 1) - (xF * xT + xT * xF + 1) := by
        dsimp only [U]
        rw [show (3 : K) = 1 + 1 + 1 by norm_num, add_smul, add_smul, one_smul]
        noncomm_ring
      rw [heq]; exact I.sub_mem (I.add_mem (hR1 F) (hR1 T)) (hR2 F T hTF.symm)
    have hdU2 : BKPalettePC.DegLE3 (U * U - (3 : K) • (1 : FreeAlgebra K V)) :=
      BKPalettePC.degLE3_of_eq
        (q := (xF * xF - xF * xT) - (xT * xF - xT * xT) - (3 : K) • (1 : FreeAlgebra K V))
        (by dsimp only [U]; noncomm_ring)
        (BKPalettePC.degLE3_sub
          (BKPalettePC.degLE3_sub
            (BKPalettePC.degLE3_sub (BKPalettePC.degLE3_mul2 F F) (BKPalettePC.degLE3_mul2 F T))
            (BKPalettePC.degLE3_sub (BKPalettePC.degLE3_mul2 T F) (BKPalettePC.degLE3_mul2 T T)))
          (BKPalettePC.degLE3_smul 3 BKPalettePC.degLE3_one))
    have hU2W : (U * U - (3 : K) • (1 : FreeAlgebra K V)) * W ∈ I := by
      have heq : (U * U - (3 : K) • (1 : FreeAlgebra K V)) * W =
          (U * U - (3 : K) • (1 : FreeAlgebra K V)) * xa - (U * U - (3 : K) • (1 : FreeAlgebra K V)) * xT := by
        dsimp only [W]; noncomm_ring
      rw [heq]; exact I.sub_mem (hR hU2 hdU2 a) (hR hU2 hdU2 T)
    have hdU2W : BKPalettePC.DegLE3 ((U * U - (3 : K) • (1 : FreeAlgebra K V)) * W) :=
      BKPalettePC.degLE3_of_eq
        (q := ((xF * xF * xa - xF * xT * xa) - (xT * xF * xa - xT * xT * xa) - (3 : K) • xa) -
              ((xF * xF * xT - xF * xT * xT) - (xT * xF * xT - xT * xT * xT) - (3 : K) • xT))
        (by
          dsimp only [U, W]
          rw [show (3 : K) = 1 + 1 + 1 by norm_num, add_smul, add_smul, one_smul,
              add_smul, add_smul, one_smul, add_smul, add_smul, one_smul]
          noncomm_ring)
        (BKPalettePC.degLE3_sub
          (BKPalettePC.degLE3_sub
            (BKPalettePC.degLE3_sub
              (BKPalettePC.degLE3_sub (BKPalettePC.degLE3_mul3 F F a) (BKPalettePC.degLE3_mul3 F T a))
              (BKPalettePC.degLE3_sub (BKPalettePC.degLE3_mul3 T F a) (BKPalettePC.degLE3_mul3 T T a)))
            (BKPalettePC.degLE3_smul 3 (BKPalettePC.degLE3_var a)))
          (BKPalettePC.degLE3_sub
            (BKPalettePC.degLE3_sub
              (BKPalettePC.degLE3_sub (BKPalettePC.degLE3_mul3 F F T) (BKPalettePC.degLE3_mul3 F T T))
              (BKPalettePC.degLE3_sub (BKPalettePC.degLE3_mul3 T F T) (BKPalettePC.degLE3_mul3 T T T)))
            (BKPalettePC.degLE3_smul 3 (BKPalettePC.degLE3_var T))))
    have hU2WW : ((U * U - (3 : K) • (1 : FreeAlgebra K V)) * W) * W ∈ I := by
      have heq : ((U * U - (3 : K) • (1 : FreeAlgebra K V)) * W) * W =
          ((U * U - (3 : K) • (1 : FreeAlgebra K V)) * W) * xa - ((U * U - (3 : K) • (1 : FreeAlgebra K V)) * W) * xT := by
        dsimp only [W]; noncomm_ring
      rw [heq]; exact I.sub_mem (hR hU2W hdU2W a) (hR hU2W hdU2W T)
    have h3W := BKPalettePC.mem_3W h3 G I hR1 hR2 hR3 hR4 T F B a hTF hFB hTB haB
    have heq : Y * Y - (3 : K) • Y =
        - (U * ((Y - Yrev) * W)) + ((U * U - (3 : K) • (1 : FreeAlgebra K V)) * W) * W +
        (3 : K) • ((xa - xF) * (xa - xT)) := by
      dsimp only [Y, Yrev, U, W]
      have h3eq : ∀ z : FreeAlgebra K V, (3 : K) • z = z + z + z := fun z => by
        rw [show (3 : K) = 1 + 1 + 1 by norm_num, add_smul, add_smul, one_smul]
      rw [h3eq, h3eq, h3eq]
      noncomm_ring
    rw [heq]
    exact I.add_mem (I.add_mem (I.neg_mem hUDW) hU2WW) h3W

theorem t_c0028973cb75 :
  ∀ {K : Type} [Field K], (3 : K) ≠ 0 → ∀ {V : Type} (G : SimpleGraph V) (I : Submodule K (FreeAlgebra K V)),
    (∀ v, FreeAlgebra.ι K v * FreeAlgebra.ι K v - 1 ∈ I) →
    (∀ u v, G.Adj u v → FreeAlgebra.ι K u * FreeAlgebra.ι K v + FreeAlgebra.ι K v * FreeAlgebra.ι K u + 1 ∈ I) →
    (∀ a b c, FreeAlgebra.ι K a * FreeAlgebra.ι K b * FreeAlgebra.ι K c - FreeAlgebra.ι K c * FreeAlgebra.ι K b * FreeAlgebra.ι K a ∈ I) →
    (∀ (p : FreeAlgebra K V), p ∈ I → (∃ (k : ℕ) (c : Fin k → K) (l : Fin k → List V), (∀ i, (l i).length ≤ 3) ∧ p = ∑ i : Fin k, c i • ((l i).map (FreeAlgebra.ι K)).prod) → ∀ v : V, FreeAlgebra.ι K v * p ∈ I ∧ p * FreeAlgebra.ι K v ∈ I) →
    ∀ T F B p q : V, G.Adj T F → G.Adj F B → G.Adj T B → G.Adj p q → G.Adj p B → G.Adj q B →
    let Yp : FreeAlgebra K V := (FreeAlgebra.ι K F - FreeAlgebra.ι K T) * (FreeAlgebra.ι K p - FreeAlgebra.ι K T);
    let Yq : FreeAlgebra K V := (FreeAlgebra.ι K F - FreeAlgebra.ι K T) * (FreeAlgebra.ι K q - FreeAlgebra.ι K T);
    (Yp + Yq - (3 : K) • (1 : FreeAlgebra K V) ∈ I) ∧ (Yp * Yq ∈ I) := by
  intro K _ h3 V G I hR1 hR2 hR3 hR4 T F B p q hTF hFB hTB hpq hpB hqB
  dsimp only
  let xT := FreeAlgebra.ι K T
  let xF := FreeAlgebra.ι K F
  let xp := FreeAlgebra.ι K p
  let xq := FreeAlgebra.ι K q
  let U := xF - xT
  let Wp := xp - xT
  let Yp := U * Wp
  let Yq := U * (xq - xT)
  have hL : ∀ {r : FreeAlgebra K V}, r ∈ I → BKPalettePC.DegLE3 r → ∀ v : V, FreeAlgebra.ι K v * r ∈ I :=
    fun {r} hr hd v => (hR4 r hr hd v).1
  have hR : ∀ {r : FreeAlgebra K V}, r ∈ I → BKPalettePC.DegLE3 r → ∀ v : V, r * FreeAlgebra.ι K v ∈ I :=
    fun {r} hr hd v => (hR4 r hr hd v).2
  -- Palette sums for (T, F, B) and (p, q, B)
  have hSTFB := BKPalettePC.mem_palette_sum h3 G I hR1 hR2 hR3 hR4 T F B hTF hFB hTB
  have hSpqB := BKPalettePC.mem_palette_sum h3 G I hR1 hR2 hR3 hR4 p q B hpq hqB hpB
  have hDpq : (xp + xq) - (xT + xF) ∈ I := by
    have heq : (xp + xq) - (xT + xF) = (xp + xq + FreeAlgebra.ι K B) - (xT + xF + FreeAlgebra.ι K B) := by
      noncomm_ring
    rw [heq]; exact I.sub_mem hSpqB hSTFB
  have hdDpq : BKPalettePC.DegLE3 ((xp + xq) - (xT + xF)) :=
    BKPalettePC.degLE3_sub
      (BKPalettePC.degLE3_add (BKPalettePC.degLE3_var p) (BKPalettePC.degLE3_var q))
      (BKPalettePC.degLE3_add (BKPalettePC.degLE3_var T) (BKPalettePC.degLE3_var F))
  have hUDpq : U * ((xp + xq) - (xT + xF)) ∈ I := by
    have heq : U * ((xp + xq) - (xT + xF)) = xF * ((xp + xq) - (xT + xF)) - xT * ((xp + xq) - (xT + xF)) := by
      dsimp only [U]; noncomm_ring
    rw [heq]; exact I.sub_mem (hL hDpq hdDpq F) (hL hDpq hdDpq T)
  have hU2 : U * U - (3 : K) • (1 : FreeAlgebra K V) ∈ I := by
    have heq : U * U - (3 : K) • (1 : FreeAlgebra K V) =
        (xF * xF - 1) + (xT * xT - 1) - (xF * xT + xT * xF + 1) := by
      dsimp only [U]
      rw [show (3 : K) = 1 + 1 + 1 by norm_num, add_smul, add_smul, one_smul]
      noncomm_ring
    rw [heq]; exact I.sub_mem (I.add_mem (hR1 F) (hR1 T)) (hR2 F T hTF.symm)
  -- Part 1: Yp + Yq - 3 • 1 ∈ I
  have hsum : Yp + Yq - (3 : K) • (1 : FreeAlgebra K V) ∈ I := by
    have heq : Yp + Yq - (3 : K) • (1 : FreeAlgebra K V) =
        U * ((xp + xq) - (xT + xF)) + (U * U - (3 : K) • (1 : FreeAlgebra K V)) := by
      dsimp only [Yp, Yq, U, Wp]; noncomm_ring
    rw [heq]; exact I.add_mem hUDpq hU2
  refine ⟨hsum, ?_⟩
  -- Part 2: Yp * Yq ∈ I
  have hdsum : BKPalettePC.DegLE3 (Yp + Yq - (3 : K) • (1 : FreeAlgebra K V)) :=
    BKPalettePC.degLE3_of_eq
      (q := ((xF * xp - xF * xT) - (xT * xp - xT * xT)) +
            ((xF * xq - xF * xT) - (xT * xq - xT * xT)) - (3 : K) • (1 : FreeAlgebra K V))
      (by dsimp only [Yp, Yq, U, Wp]; noncomm_ring)
      (BKPalettePC.degLE3_sub
        (BKPalettePC.degLE3_add
          (BKPalettePC.degLE3_sub
            (BKPalettePC.degLE3_sub (BKPalettePC.degLE3_mul2 F p) (BKPalettePC.degLE3_mul2 F T))
            (BKPalettePC.degLE3_sub (BKPalettePC.degLE3_mul2 T p) (BKPalettePC.degLE3_mul2 T T)))
          (BKPalettePC.degLE3_sub
            (BKPalettePC.degLE3_sub (BKPalettePC.degLE3_mul2 F q) (BKPalettePC.degLE3_mul2 F T))
            (BKPalettePC.degLE3_sub (BKPalettePC.degLE3_mul2 T q) (BKPalettePC.degLE3_mul2 T T))))
        (BKPalettePC.degLE3_smul 3 BKPalettePC.degLE3_one))
  have hWsum : Wp * (Yp + Yq - (3 : K) • (1 : FreeAlgebra K V)) ∈ I := by
    have heq : Wp * (Yp + Yq - (3 : K) • (1 : FreeAlgebra K V)) =
        xp * (Yp + Yq - (3 : K) • (1 : FreeAlgebra K V)) - xT * (Yp + Yq - (3 : K) • (1 : FreeAlgebra K V)) := by
      dsimp only [Wp]
      have h3eq : ∀ z : FreeAlgebra K V, (3 : K) • z = z + z + z := fun z => by
        rw [show (3 : K) = 1 + 1 + 1 by norm_num, add_smul, add_smul, one_smul]
      rw [h3eq]; noncomm_ring
    rw [heq]; exact I.sub_mem (hL hsum hdsum p) (hL hsum hdsum T)
  have hdWsum : BKPalettePC.DegLE3 (Wp * (Yp + Yq - (3 : K) • (1 : FreeAlgebra K V))) :=
    BKPalettePC.degLE3_of_eq
      (q := (((xp * xF * xp - xp * xF * xT) - (xp * xT * xp - xp * xT * xT)) +
             ((xp * xF * xq - xp * xF * xT) - (xp * xT * xq - xp * xT * xT)) - (3 : K) • xp) -
            (((xT * xF * xp - xT * xF * xT) - (xT * xT * xp - xT * xT * xT)) +
             ((xT * xF * xq - xT * xF * xT) - (xT * xT * xq - xT * xT * xT)) - (3 : K) • xT))
      (by
        dsimp only [Yp, Yq, U, Wp]
        rw [show (3 : K) = 1 + 1 + 1 by norm_num, add_smul, add_smul, one_smul,
            add_smul, add_smul, one_smul, add_smul, add_smul, one_smul]
        noncomm_ring)
      (BKPalettePC.degLE3_sub
        (BKPalettePC.degLE3_sub
          (BKPalettePC.degLE3_add
            (BKPalettePC.degLE3_sub
              (BKPalettePC.degLE3_sub (BKPalettePC.degLE3_mul3 p F p) (BKPalettePC.degLE3_mul3 p F T))
              (BKPalettePC.degLE3_sub (BKPalettePC.degLE3_mul3 p T p) (BKPalettePC.degLE3_mul3 p T T)))
            (BKPalettePC.degLE3_sub
              (BKPalettePC.degLE3_sub (BKPalettePC.degLE3_mul3 p F q) (BKPalettePC.degLE3_mul3 p F T))
              (BKPalettePC.degLE3_sub (BKPalettePC.degLE3_mul3 p T q) (BKPalettePC.degLE3_mul3 p T T))))
          (BKPalettePC.degLE3_smul 3 (BKPalettePC.degLE3_var p)))
        (BKPalettePC.degLE3_sub
          (BKPalettePC.degLE3_add
            (BKPalettePC.degLE3_sub
              (BKPalettePC.degLE3_sub (BKPalettePC.degLE3_mul3 T F p) (BKPalettePC.degLE3_mul3 T F T))
              (BKPalettePC.degLE3_sub (BKPalettePC.degLE3_mul3 T T p) (BKPalettePC.degLE3_mul3 T T T)))
            (BKPalettePC.degLE3_sub
              (BKPalettePC.degLE3_sub (BKPalettePC.degLE3_mul3 T F q) (BKPalettePC.degLE3_mul3 T F T))
              (BKPalettePC.degLE3_sub (BKPalettePC.degLE3_mul3 T T q) (BKPalettePC.degLE3_mul3 T T T))))
          (BKPalettePC.degLE3_smul 3 (BKPalettePC.degLE3_var T))))
  have hYpsum : Yp * (Yp + Yq - (3 : K) • (1 : FreeAlgebra K V)) ∈ I := by
    have heq : Yp * (Yp + Yq - (3 : K) • (1 : FreeAlgebra K V)) =
        xF * (Wp * (Yp + Yq - (3 : K) • (1 : FreeAlgebra K V))) -
        xT * (Wp * (Yp + Yq - (3 : K) • (1 : FreeAlgebra K V))) := by
      dsimp only [Yp, U]
      have h3eq : ∀ z : FreeAlgebra K V, (3 : K) • z = z + z + z := fun z => by
        rw [show (3 : K) = 1 + 1 + 1 by norm_num, add_smul, add_smul, one_smul]
      rw [h3eq]; noncomm_ring
    rw [heq]; exact I.sub_mem (hL hWsum hdWsum F) (hL hWsum hdWsum T)
  -- Idempotency for Yp: Yp * Yp - 3 • Yp ∈ I
  have hD : Yp - Wp * U ∈ I := BKPalettePC.mem_Y_sub_Yrev G I hR1 hR2 hR3 hR4 T F B p hFB hTB hpB
  have hdD : BKPalettePC.DegLE3 (Yp - Wp * U) :=
    BKPalettePC.degLE3_of_eq (q := (xF * xp - xp * xF) - (xF * xT - xT * xF) - (xT * xp - xp * xT))
      (by dsimp only [Yp, U, Wp]; noncomm_ring)
      (BKPalettePC.degLE3_sub
        (BKPalettePC.degLE3_sub
          (BKPalettePC.degLE3_sub (BKPalettePC.degLE3_mul2 F p) (BKPalettePC.degLE3_mul2 p F))
          (BKPalettePC.degLE3_sub (BKPalettePC.degLE3_mul2 F T) (BKPalettePC.degLE3_mul2 T F)))
        (BKPalettePC.degLE3_sub (BKPalettePC.degLE3_mul2 T p) (BKPalettePC.degLE3_mul2 p T)))
  have hDW : (Yp - Wp * U) * Wp ∈ I := by
    have heq : (Yp - Wp * U) * Wp = (Yp - Wp * U) * xp - (Yp - Wp * U) * xT := by dsimp only [Wp]; noncomm_ring
    rw [heq]; exact I.sub_mem (hR hD hdD p) (hR hD hdD T)
  have hdDW : BKPalettePC.DegLE3 ((Yp - Wp * U) * Wp) :=
    BKPalettePC.degLE3_of_eq
      (q := ((xF * xp * xp - xp * xF * xp) - (xF * xT * xp - xT * xF * xp) - (xT * xp * xp - xp * xT * xp)) -
            ((xF * xp * xT - xp * xF * xT) - (xF * xT * xT - xT * xF * xT) - (xT * xp * xT - xp * xT * xT)))
      (by dsimp only [Yp, U, Wp]; noncomm_ring)
      (BKPalettePC.degLE3_sub
        (BKPalettePC.degLE3_sub
          (BKPalettePC.degLE3_sub
            (BKPalettePC.degLE3_sub (BKPalettePC.degLE3_mul3 F p p) (BKPalettePC.degLE3_mul3 p F p))
            (BKPalettePC.degLE3_sub (BKPalettePC.degLE3_mul3 F T p) (BKPalettePC.degLE3_mul3 T F p)))
          (BKPalettePC.degLE3_sub (BKPalettePC.degLE3_mul3 T p p) (BKPalettePC.degLE3_mul3 p T p)))
        (BKPalettePC.degLE3_sub
          (BKPalettePC.degLE3_sub
            (BKPalettePC.degLE3_sub (BKPalettePC.degLE3_mul3 F p T) (BKPalettePC.degLE3_mul3 p F T))
            (BKPalettePC.degLE3_sub (BKPalettePC.degLE3_mul3 F T T) (BKPalettePC.degLE3_mul3 T F T)))
          (BKPalettePC.degLE3_sub (BKPalettePC.degLE3_mul3 T p T) (BKPalettePC.degLE3_mul3 p T T))))
  have hUDW : U * ((Yp - Wp * U) * Wp) ∈ I := by
    have heq : U * ((Yp - Wp * U) * Wp) = xF * ((Yp - Wp * U) * Wp) - xT * ((Yp - Wp * U) * Wp) := by
      dsimp only [U]; noncomm_ring
    rw [heq]; exact I.sub_mem (hL hDW hdDW F) (hL hDW hdDW T)
  have hdU2 : BKPalettePC.DegLE3 (U * U - (3 : K) • (1 : FreeAlgebra K V)) :=
    BKPalettePC.degLE3_of_eq
      (q := (xF * xF - xF * xT) - (xT * xF - xT * xT) - (3 : K) • (1 : FreeAlgebra K V))
      (by dsimp only [U]; noncomm_ring)
      (BKPalettePC.degLE3_sub
        (BKPalettePC.degLE3_sub
          (BKPalettePC.degLE3_sub (BKPalettePC.degLE3_mul2 F F) (BKPalettePC.degLE3_mul2 F T))
          (BKPalettePC.degLE3_sub (BKPalettePC.degLE3_mul2 T F) (BKPalettePC.degLE3_mul2 T T)))
        (BKPalettePC.degLE3_smul 3 BKPalettePC.degLE3_one))
  have hU2W : (U * U - (3 : K) • (1 : FreeAlgebra K V)) * Wp ∈ I := by
    have heq : (U * U - (3 : K) • (1 : FreeAlgebra K V)) * Wp =
        (U * U - (3 : K) • (1 : FreeAlgebra K V)) * xp - (U * U - (3 : K) • (1 : FreeAlgebra K V)) * xT := by
      dsimp only [Wp]; noncomm_ring
    rw [heq]; exact I.sub_mem (hR hU2 hdU2 p) (hR hU2 hdU2 T)
  have hdU2W : BKPalettePC.DegLE3 ((U * U - (3 : K) • (1 : FreeAlgebra K V)) * Wp) :=
    BKPalettePC.degLE3_of_eq
      (q := ((xF * xF * xp - xF * xT * xp) - (xT * xF * xp - xT * xT * xp) - (3 : K) • xp) -
            ((xF * xF * xT - xF * xT * xT) - (xT * xF * xT - xT * xT * xT) - (3 : K) • xT))
      (by
        dsimp only [U, Wp]
        rw [show (3 : K) = 1 + 1 + 1 by norm_num, add_smul, add_smul, one_smul,
            add_smul, add_smul, one_smul, add_smul, add_smul, one_smul]
        noncomm_ring)
      (BKPalettePC.degLE3_sub
        (BKPalettePC.degLE3_sub
          (BKPalettePC.degLE3_sub
            (BKPalettePC.degLE3_sub (BKPalettePC.degLE3_mul3 F F p) (BKPalettePC.degLE3_mul3 F T p))
            (BKPalettePC.degLE3_sub (BKPalettePC.degLE3_mul3 T F p) (BKPalettePC.degLE3_mul3 T T p)))
          (BKPalettePC.degLE3_smul 3 (BKPalettePC.degLE3_var p)))
        (BKPalettePC.degLE3_sub
          (BKPalettePC.degLE3_sub
            (BKPalettePC.degLE3_sub (BKPalettePC.degLE3_mul3 F F T) (BKPalettePC.degLE3_mul3 F T T))
            (BKPalettePC.degLE3_sub (BKPalettePC.degLE3_mul3 T F T) (BKPalettePC.degLE3_mul3 T T T)))
          (BKPalettePC.degLE3_smul 3 (BKPalettePC.degLE3_var T))))
  have hU2WW : ((U * U - (3 : K) • (1 : FreeAlgebra K V)) * Wp) * Wp ∈ I := by
    have heq : ((U * U - (3 : K) • (1 : FreeAlgebra K V)) * Wp) * Wp =
        ((U * U - (3 : K) • (1 : FreeAlgebra K V)) * Wp) * xp - ((U * U - (3 : K) • (1 : FreeAlgebra K V)) * Wp) * xT := by
      dsimp only [Wp]; noncomm_ring
    rw [heq]; exact I.sub_mem (hR hU2W hdU2W p) (hR hU2W hdU2W T)
  have h3W := BKPalettePC.mem_3W h3 G I hR1 hR2 hR3 hR4 T F B p hTF hFB hTB hpB
  have hYpIdem : Yp * Yp - (3 : K) • Yp ∈ I := by
    have heq : Yp * Yp - (3 : K) • Yp =
        -(U * ((Yp - Wp * U) * Wp)) + ((U * U - (3 : K) • (1 : FreeAlgebra K V)) * Wp) * Wp +
        (3 : K) • ((xp - xF) * (xp - xT)) := by
      dsimp only [Yp, U, Wp]
      have h3eq : ∀ z : FreeAlgebra K V, (3 : K) • z = z + z + z := fun z => by
        rw [show (3 : K) = 1 + 1 + 1 by norm_num, add_smul, add_smul, one_smul]
      rw [h3eq, h3eq, h3eq]
      noncomm_ring
    rw [heq]
    exact I.add_mem (I.add_mem (I.neg_mem hUDW) hU2WW) h3W
  have heq : Yp * Yq = Yp * (Yp + Yq - (3 : K) • (1 : FreeAlgebra K V)) - (Yp * Yp - (3 : K) • Yp) := by
    have h3eq : ∀ z : FreeAlgebra K V, (3 : K) • z = z + z + z := fun z => by
      rw [show (3 : K) = 1 + 1 + 1 by norm_num, add_smul, add_smul, one_smul]
    rw [h3eq, h3eq]; noncomm_ring
  rw [heq]
  exact I.sub_mem hYpsum hYpIdem
