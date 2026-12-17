import Mathlib

/-!
# KrylovRun: the Krylov run bound of lean/toolkit/README 2fe step 3 and 2fm step 3

Created with AI assistance (hunt/2026-12-16-2108, council run-2108-1216, Celestia).

Need line (README 2fe, status): "Lean route open (would need a Krylov stabilization lemma over
`Module.End` of `Fin m → K` ⊗ `Fin n → K`, not in the toolkit)". Rows 4557de073393, a4cc14ff9825
(2fe) and df64bfe00549 (2fm) all carry the hypothesis `w.length < (k + 1) * (m * n)` with
`k = (S w).length` (k = 2, 2, 4). This file proves, over the rows' own shapes of `F`, `R` and `S`:

1. `act_mem_W_pred`: for any family of linear maps on a finite-dimensional space (no commutation
   needed), every word applied to `ξ` lies in the span of the words of length `≤ finrank - 1`.
2. `run_vanish`: with the rows' hypotheses 3 and 4 (the `true` letters commute on each side),
   if `F` vanishes after every replacement of a `true` run by a run of length `≤ m n - 1`, it
   vanishes on the run itself.
3. `row_length_bound`: under `R i w ≠ 0` and the rows' minimality clause, every word has
   `w.length + 1 ≤ ((S w).length + 1) * (m * n)`, i.e. the rows' hypothesis
   `w.length < (k + 1) * (m * n)` follows from the others (redundant, not false).

This is a tool, not a proof of any row: the open content (dropping below `3 m n` while keeping
two distinct `false` letters) is untouched.

Added hunt/2026-12-17-0341 (council run-0340-1217, Celestia, with AI assistance; README 2gc):
4. `run_bound_min`: the same run bound from the plain minimality form
   `S a = S w → R i a ≠ 0 → w.length ≤ a.length`.
5. `twin_2692489cf5f3_e2ed8e39c85a`: the og show statements of rows 2692489cf5f3 and
   e2ed8e39c85a, copied verbatim as `Prop`s, are equivalent. e2ed8e39c85a's extra run hypothesis
   (every `true` run `d h` of `w` has `h.length < m*n`) is redundant by `run_bound_min`. Neither row
   is proved: the cutoff `3 m n` stays open (README 2fz).
-/

namespace KrylovRun

open Module TensorProduct

section general
variable {K : Type*} [Field K] {E : Type*} [AddCommGroup E] [Module K E] {ι : Type*}

/-- Word action, first letter innermost, as `List.foldl` in the hub rows. -/
def act (M : ι → E →ₗ[K] E) (ξ : E) (u : List ι) : E := u.foldl (fun t a => M a t) ξ

lemma act_append_singleton (M : ι → E →ₗ[K] E) (ξ : E) (u : List ι) (a : ι) :
    act M ξ (u ++ [a]) = M a (act M ξ u) := by
  simp [act, List.foldl_append]

/-- The Krylov space of words of length at most `d`. -/
def W (M : ι → E →ₗ[K] E) (ξ : E) (d : ℕ) : Submodule K E :=
  Submodule.span K {v | ∃ u : List ι, u.length ≤ d ∧ act M ξ u = v}

lemma act_mem_W (M : ι → E →ₗ[K] E) (ξ : E) {u : List ι} {d : ℕ} (h : u.length ≤ d) :
    act M ξ u ∈ W M ξ d :=
  Submodule.subset_span ⟨u, h, rfl⟩

lemma W_mono (M : ι → E →ₗ[K] E) (ξ : E) {d e : ℕ} (h : d ≤ e) : W M ξ d ≤ W M ξ e := by
  apply Submodule.span_mono
  rintro v ⟨u, hu, rfl⟩
  exact ⟨u, hu.trans h, rfl⟩

lemma map_W_le (M : ι → E →ₗ[K] E) (ξ : E) (a : ι) (d : ℕ) :
    (W M ξ d).map (M a) ≤ W M ξ (d + 1) := by
  rw [W, Submodule.map_span, Submodule.span_le]
  rintro _ ⟨v, ⟨u, hu, rfl⟩, rfl⟩
  rw [← act_append_singleton]
  exact act_mem_W M ξ (by rw [List.length_append, List.length_singleton]; omega)

lemma W_step (M : ι → E →ₗ[K] E) (ξ : E) {d : ℕ} (h : W M ξ (d + 1) ≤ W M ξ d) :
    W M ξ (d + 2) ≤ W M ξ (d + 1) := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨u, hu, rfl⟩
  rcases List.eq_nil_or_concat u with rfl | ⟨u', a, rfl⟩
  · exact act_mem_W M ξ (by simp)
  · rw [List.concat_eq_append] at hu ⊢
    rw [act_append_singleton]
    rw [List.length_append, List.length_singleton] at hu
    have h1 : act M ξ u' ∈ W M ξ d := h (act_mem_W M ξ (by omega))
    exact map_W_le M ξ a d (Submodule.mem_map.mpr ⟨_, h1, rfl⟩)

lemma W_stable_step (M : ι → E →ₗ[K] E) (ξ : E) {d : ℕ} (h : W M ξ (d + 1) ≤ W M ξ d) :
    ∀ e, W M ξ (d + e + 1) ≤ W M ξ (d + e)
  | 0 => by simpa using h
  | e + 1 => by
    have := W_step M ξ (d := d + e) (W_stable_step M ξ h e)
    rw [show d + (e + 1) + 1 = d + e + 2 by omega, show d + (e + 1) = d + e + 1 by omega]
    exact this

lemma W_le_of_stable (M : ι → E →ₗ[K] E) (ξ : E) {d : ℕ} (h : W M ξ (d + 1) ≤ W M ξ d) :
    ∀ e, W M ξ (d + e) ≤ W M ξ d
  | 0 => le_rfl
  | e + 1 => by
    rw [show d + (e + 1) = d + e + 1 by omega]
    exact (W_stable_step M ξ h e).trans (W_le_of_stable M ξ h e)

variable [FiniteDimensional K E]

lemma finrank_grow (M : ι → E →ₗ[K] E) (ξ : E) :
    ∀ d, (∀ e < d, ¬ W M ξ (e + 1) ≤ W M ξ e) →
      d + finrank K (W M ξ 0) ≤ finrank K (W M ξ d)
  | 0, _ => by simp
  | d + 1, h => by
    have ih := finrank_grow M ξ d (fun e he => h e (by omega))
    have hle : W M ξ d ≤ W M ξ (d + 1) := W_mono M ξ (by omega)
    have hlt : W M ξ d < W M ξ (d + 1) :=
      lt_of_le_of_ne hle (fun heq => h d (by omega) heq.symm.le)
    have := Submodule.finrank_lt_finrank_of_lt hlt
    omega

omit [FiniteDimensional K E] in
lemma act_zero (M : ι → E →ₗ[K] E) : ∀ u : List ι, act M 0 u = 0
  | [] => rfl
  | a :: u => by
    have : act M 0 (a :: u) = act M (M a 0) u := rfl
    rw [this, map_zero]
    exact act_zero M u

/-- Krylov stabilization for words: every word lies in the span of the words of length
at most `finrank K E - 1`. -/
theorem act_mem_W_pred (M : ι → E →ₗ[K] E) (ξ : E) (u : List ι) :
    act M ξ u ∈ W M ξ (finrank K E - 1) := by
  by_cases hξ : ξ = 0
  · subst hξ
    rw [act_zero]
    exact Submodule.zero_mem _
  · have hmem : ξ ∈ W M ξ 0 := act_mem_W M ξ (u := []) le_rfl
    have h0 : 1 ≤ finrank K (W M ξ 0) := by
      have hsp : K ∙ ξ ≤ W M ξ 0 := (Submodule.span_singleton_le_iff_mem _ _).mpr hmem
      have := Submodule.finrank_mono hsp
      rw [finrank_span_singleton hξ] at this
      exact this
    have hex : ∃ e < finrank K E, W M ξ (e + 1) ≤ W M ξ e := by
      by_contra hne
      push Not at hne
      have h1 := finrank_grow M ξ (finrank K E) (fun e he => hne e he)
      have h2 := Submodule.finrank_le (W M ξ (finrank K E))
      omega
    obtain ⟨e, he, hst⟩ := hex
    have h3 : act M ξ u ∈ W M ξ (e + u.length) := act_mem_W M ξ (by omega)
    exact W_mono M ξ (by omega) (W_le_of_stable M ξ hst u.length h3)

/-- A linear functional that vanishes on all short words vanishes on all words. -/
theorem functional_vanish (M : ι → E →ₗ[K] E) (ξ : E) (Φ : E →ₗ[K] K)
    (h : ∀ a : List ι, a.length ≤ finrank K E - 1 → Φ (act M ξ a) = 0) (u : List ι) :
    Φ (act M ξ u) = 0 := by
  have hle : W M ξ (finrank K E - 1) ≤ LinearMap.ker Φ := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨a, ha, rfl⟩
    exact LinearMap.mem_ker.mpr (h a ha)
  exact LinearMap.mem_ker.mp (hle (act_mem_W_pred M ξ u))

end general

section comm
variable {α ι : Type*}

lemma foldl_comm_apply (N : ι → α → α) (hc : ∀ i j t, N i (N j t) = N j (N i t)) (a : ι) :
    ∀ (l : List ι) (t : α),
      l.foldl (fun t b => N b t) (N a t) = N a (l.foldl (fun t b => N b t) t)
  | [], _ => rfl
  | b :: l, t => by
    simp only [List.foldl_cons]
    rw [hc b a t]
    exact foldl_comm_apply N hc a l (N b t)

/-- For a commuting family, a run read backwards acts as the run read forwards. -/
lemma foldl_reverse_comm (N : ι → α → α) (hc : ∀ i j t, N i (N j t) = N j (N i t)) :
    ∀ (l : List ι) (t : α),
      l.reverse.foldl (fun t b => N b t) t = l.foldl (fun t b => N b t) t
  | [], _ => rfl
  | a :: l, t => by
    rw [List.reverse_cons, List.foldl_append, foldl_reverse_comm N hc l t]
    simp only [List.foldl_cons, List.foldl_nil]
    exact (foldl_comm_apply N hc a l t).symm

end comm

section hub
variable {K : Type*} [Field K] {V W' : Type*} [AddCommGroup V] [Module K V]
  [AddCommGroup W'] [Module K W'] {ι : Type*}

/-- The foldl of a list of linear maps, as a linear map. -/
def foldlLin {E : Type*} [AddCommGroup E] [Module K E] (A : ι × Bool → E →ₗ[K] E) :
    List (ι × Bool) → E →ₗ[K] E
  | [] => LinearMap.id
  | b :: l => foldlLin A l ∘ₗ A b

lemma foldlLin_apply {E : Type*} [AddCommGroup E] [Module K E] (A : ι × Bool → E →ₗ[K] E) :
    ∀ (l : List (ι × Bool)) (t : E), foldlLin A l t = l.foldl (fun t a => A a t) t
  | [], _ => rfl
  | b :: l, t => by
    simp only [foldlLin, LinearMap.comp_apply, List.foldl_cons]
    exact foldlLin_apply A l (A b t)

lemma foldl_tmul (A : ι → V →ₗ[K] V) (B : ι → W' →ₗ[K] W') :
    ∀ (r : List ι) (x : V) (y : W'),
      (r.foldl (fun t k => A k t) x) ⊗ₜ[K] (r.foldl (fun t k => B k t) y) =
        r.foldl (fun t k => TensorProduct.map (A k) (B k) t) (x ⊗ₜ[K] y)
  | [], _, _ => rfl
  | k :: r, x, y => by
    simp only [List.foldl_cons]
    rw [foldl_tmul A B r (A k x) (B k y), TensorProduct.map_tmul]

/-- The hub rows' `F` (for one fixed `i`), on `p ++ (a, all true) ++ s`, is a linear functional of
the Krylov word `a` acting on `x' ⊗ y'`. -/
lemma F_eq (A : ι × Bool → V →ₗ[K] V) (B : ι × Bool → W' →ₗ[K] W') (x : V) (y : W')
    (C : V →ₗ[K] W' →ₗ[K] K)
    (hB : ∀ (i j : ι) (t : W'), B (i, true) (B (j, true) t) = B (j, true) (B (i, true) t))
    (p s : List (ι × Bool)) (a : List ι) :
    C ((p ++ a.map (fun k => (k, true)) ++ s).foldl (fun t a => A a t) x)
      ((p ++ a.map (fun k => (k, true)) ++ s).reverse.foldl (fun t a => B a t) y) =
    TensorProduct.lift (C.compl₁₂ (foldlLin A s) (foldlLin B p.reverse))
      (act (fun k => TensorProduct.map (A (k, true)) (B (k, true)))
        ((p.foldl (fun t a => A a t) x) ⊗ₜ[K] (s.reverse.foldl (fun t a => B a t) y)) a) := by
  rw [act, ← foldl_tmul (fun k => A (k, true)) (fun k => B (k, true)),
    TensorProduct.lift.tmul, LinearMap.compl₁₂_apply, foldlLin_apply, foldlLin_apply]
  simp only [List.foldl_append, List.reverse_append, List.foldl_map, List.append_assoc]
  rw [← List.map_reverse, List.foldl_map,
    foldl_reverse_comm (fun k t => B (k, true) t) (fun i j t => hB i j t)]

variable [FiniteDimensional K V] [FiniteDimensional K W']

/-- The Krylov run lemma: with the `true` letters commuting on each side (the rows' hypotheses
3 and 4), if `F` vanishes after every replacement of the run `r` by a run of length
`≤ finrank V * finrank W' - 1`, it vanishes on `r` itself. -/
theorem run_vanish (A : ι × Bool → V →ₗ[K] V) (B : ι × Bool → W' →ₗ[K] W') (x : V) (y : W')
    (C : V →ₗ[K] W' →ₗ[K] K)
    (hB : ∀ (i j : ι) (t : W'), B (i, true) (B (j, true) t) = B (j, true) (B (i, true) t))
    (p s : List (ι × Bool))
    (h : ∀ a : List ι, a.length ≤ finrank K V * finrank K W' - 1 →
      C ((p ++ a.map (fun k => (k, true)) ++ s).foldl (fun t a => A a t) x)
        ((p ++ a.map (fun k => (k, true)) ++ s).reverse.foldl (fun t a => B a t) y) = 0)
    (r : List ι) :
    C ((p ++ r.map (fun k => (k, true)) ++ s).foldl (fun t a => A a t) x)
      ((p ++ r.map (fun k => (k, true)) ++ s).reverse.foldl (fun t a => B a t) y) = 0 := by
  rw [F_eq A B x y C hB]
  apply functional_vanish
  intro a ha
  rw [← F_eq A B x y C hB]
  apply h a
  rw [Module.finrank_tensorProduct] at ha
  exact ha

/-- The rows' `S`: the list of `false` letters. -/
def S (w : List (ι × Bool)) : List ι := w.filterMap fun a => if a.2 then none else some a.1

lemma S_append (u v : List (ι × Bool)) : S (u ++ v) = S u ++ S v := by
  simp [S, List.filterMap_append]

lemma S_run (a : List ι) : S (a.map fun k => (k, true)) = [] := by
  induction a with
  | nil => rfl
  | cons k a ih => simp [S]

/-- Leading `true`-run length. -/
def lead : List (ι × Bool) → ℕ
  | [] => 0
  | (_, true) :: w => lead w + 1
  | (_, false) :: _ => 0

lemma lead_split : ∀ w : List (ι × Bool),
    ∃ (r : List ι) (s : List (ι × Bool)), w = r.map (fun k => (k, true)) ++ s ∧ r.length = lead w
  | [] => ⟨[], [], rfl, rfl⟩
  | (b, true) :: w => by
    obtain ⟨r, s, hw, hr⟩ := lead_split w
    exact ⟨b :: r, s, by simp [hw], by simp [lead, hr]⟩
  | (b, false) :: w => ⟨[], (b, false) :: w, rfl, rfl⟩

/-- Pure counting: if every `true` run inside `w` is shorter than `N`, then
`w.length ≤ (S w).length * N + lead w`. -/
lemma length_le_aux (N : ℕ) : ∀ w : List (ι × Bool),
    (∀ (p s : List (ι × Bool)) (r : List ι), w = p ++ r.map (fun k => (k, true)) ++ s →
      r.length < N) →
    w.length ≤ (S w).length * N + lead w
  | [] => fun _ => by simp
  | (b, c) :: w => fun H => by
    have H' : ∀ (p s : List (ι × Bool)) (r : List ι), w = p ++ r.map (fun k => (k, true)) ++ s →
        r.length < N := fun p s r hw => H ((b, c) :: p) s r (by simp [hw])
    have ih := length_le_aux N w H'
    cases c with
    | true =>
      have hS : S ((b, true) :: w) = S w := by simp [S]
      rw [hS]
      simp only [lead, List.length_cons]
      omega
    | false =>
      have hS : (S ((b, false) :: w)).length = (S w).length + 1 := by simp [S]
      rw [hS]
      obtain ⟨r, s, hw, hr⟩ := lead_split w
      have hlt : lead w < N := hr ▸ H' [] s r (by simp [hw])
      simp only [lead, List.length_cons, Nat.add_zero]
      rw [Nat.add_mul, Nat.one_mul]
      omega

/-- Every true run has length `< N`, so `w.length + 1 ≤ ((S w).length + 1) * N` (for `0 < N`). -/
lemma length_le (N : ℕ) (w : List (ι × Bool))
    (H : ∀ (p s : List (ι × Bool)) (r : List ι), w = p ++ r.map (fun k => (k, true)) ++ s →
      r.length < N) :
    w.length + 1 ≤ ((S w).length + 1) * N := by
  have h1 := length_le_aux N w H
  obtain ⟨r, s, hw, hr⟩ := lead_split w
  have hlt : lead w < N := hr ▸ H [] s r (by simp [hw])
  rw [Nat.add_mul, Nat.one_mul]
  omega

/-- The rows' run bound, over the rows' own `F`, `R`, `S` and minimality clause (any count `c`,
any prefix map `pre t = d z ++ [(t, false)]`): no `true` run of a minimal `w` with `R i w ≠ 0` has
`finrank V * finrank W'` or more letters, so `w.length + 1 ≤ ((S w).length + 1) * (dim V * dim W')`. -/
theorem row_length_bound (A : ι × Bool → V →ₗ[K] V) (B : ι × Bool → W' →ₗ[K] W') (x : V)
    (y : W') (C : ι → V →ₗ[K] W' →ₗ[K] K)
    (hB : ∀ (i j : ι) (t : W'), B (i, true) (B (j, true) t) = B (j, true) (B (i, true) t))
    (hpos : 0 < finrank K V * finrank K W')
    (pre : ι → List (ι × Bool)) (c : ℕ) (i : ι) (w : List (ι × Bool))
    (hS : ∃ j ∈ S w, i ≠ j)
    (hR : C i ((pre i ++ w).foldl (fun t a => A a t) x)
      ((pre i ++ w).reverse.foldl (fun t a => B a t) y) ≠ 0)
    (hmin : ∀ t a, (∃ j ∈ S a, t ≠ j) →
      ((S a).length < c ∨ t = i ∧ S a = S w ∧ a.length < w.length) →
      C t ((pre t ++ a).foldl (fun t a => A a t) x)
        ((pre t ++ a).reverse.foldl (fun t a => B a t) y) = 0) :
    w.length + 1 ≤ ((S w).length + 1) * (finrank K V * finrank K W') := by
  apply length_le
  intro p s r hw
  by_contra hge
  push Not at hge
  apply hR
  have key := run_vanish A B x y (C i) hB (pre i ++ p) s ?_ r
  · simpa [hw, List.append_assoc] using key
  · intro a ha
    have hlen : a.length < r.length := by omega
    have hSa : S (p ++ a.map (fun k => (k, true)) ++ s) = S w := by
      rw [hw, S_append, S_append, S_append, S_append, S_run, S_run]
    have := hmin i (p ++ a.map (fun k => (k, true)) ++ s) (hSa ▸ hS)
      (Or.inr ⟨rfl, hSa, by rw [hw]; simp; omega⟩)
    simpa [List.append_assoc] using this

/-- Specialised to the rows' spaces `V = Fin m → K`, `W = Fin n → K`: the hypothesis
`w.length < ((S w).length + 1) * (m * n)` of rows 4557de073393, a4cc14ff9825 (k = 2) and
df64bfe00549 (k = 4) follows from the others. -/
theorem row_length_bound_fin (m n : ℕ) (hm : 0 < m) (hn : 0 < n)
    (A : ι × Bool → Module.End K (Fin m → K))
    (B : ι × Bool → Module.End K (Fin n → K)) (x : Fin m → K) (y : Fin n → K)
    (C : ι → (Fin m → K) →ₗ[K] (Fin n → K) →ₗ[K] K)
    (hB : ∀ (i j : ι) (t : Fin n → K), B (i, true) (B (j, true) t) = B (j, true) (B (i, true) t))
    (pre : ι → List (ι × Bool)) (c : ℕ) (i : ι) (w : List (ι × Bool))
    (hS : ∃ j ∈ S w, i ≠ j)
    (hR : C i ((pre i ++ w).foldl (fun t a => A a t) x)
      ((pre i ++ w).reverse.foldl (fun t a => B a t) y) ≠ 0)
    (hmin : ∀ t a, (∃ j ∈ S a, t ≠ j) →
      ((S a).length < c ∨ t = i ∧ S a = S w ∧ a.length < w.length) →
      C t ((pre t ++ a).foldl (fun t a => A a t) x)
        ((pre t ++ a).reverse.foldl (fun t a => B a t) y) = 0) :
    w.length < ((S w).length + 1) * (m * n) := by
  have hpos : 0 < finrank K (Fin m → K) * finrank K (Fin n → K) := by
    rw [Module.finrank_fin_fun, Module.finrank_fin_fun]; exact Nat.mul_pos hm hn
  have := row_length_bound A B x y C hB hpos pre c i w hS hR hmin
  rw [Module.finrank_fin_fun, Module.finrank_fin_fun] at this
  omega

end hub

/-- Row df64bfe00549 (README 2fm), its statement as og show printed it (hunt/pnp 2026-12-16), with the
hypothesis `w.length < (4 + 1) * (m * n)` removed and turned into the conclusion: it follows from the
others. Not a proof of the row. -/
theorem df64bfe00549_length_redundant :
    ∀ m n : ℕ, 2 ≤ m → m ≤ 3 → ¬ m = 2 → 2 ≤ n →
    ∀ (K : Type) [Field K],
      let V := Fin m → K
      let W := Fin n → K
      let I := Fin 3
      let L := I × Bool
      ∀ (A : L → Module.End K V) (B : L → Module.End K W) (x : V) (y : W)
          (C : I → V →ₗ[K] W →ₗ[K] K) (f : I → V →ₗ[K] K) (u : I → V)
          (g : I → W →ₗ[K] K) (v : W),
        let F := fun (i : I) (w : List L) =>
          C i (w.foldl (fun t a => A a t) x) (w.reverse.foldl (fun t a => B a t) y)
        let d := fun z : List I => z.map fun i => (i,true)
        (∀ i t, A (i,true) t = A (i,false) t + f i t • u i) →
        (∀ i t, B (i,true) t = B (i,false) t + g i t • v) →
        (∀ (i j : I) (t : V), A (i,true) (A (j,true) t) = A (j,true) (A (i,true) t)) →
        (∀ (i j : I) (t : W), B (i,true) (B (j,true) t) = B (j,true) (B (i,true) t)) →
    ∀ z : List I, z.length ≤ m+n-2 →
      let P := fun t : V => (d z).foldl (fun b a => A a b) t
      let Q := fun t : W => (d z).reverse.foldl (fun b a => B a b) t
      (∀ i : I, ∀ t : V, ∃ b : V, P (A (i,true) (P b)) = P t) →
      (∀ i : I, ∀ t : W, ∃ b : W, Q (B (i,true) (Q b)) = Q t) →
      (∀ i : I, F i (d z ++ (i,false) :: d z) ≠ 0) →
      let R := fun i w => F i (d z ++ (i,false) :: w)
      let S := fun w : List L => w.filterMap fun a => if a.2 then none else some a.1
      ∀ (i : I) (w : List L), (∃ j ∈ S w, i ≠ j) → (S w).length = 4 →
      3*m*n ≤ z.length+1+w.length → R i w ≠ 0 →
      (∀ t a, (∃ j ∈ S a, t ≠ j) →
        ((S a).length < 4 ∨ t = i ∧ S a = S w ∧ a.length < w.length) → R t a = 0) →
      w.length < (4 + 1)*(m*n) := by
  intro m n _ _ _ hn K _ V W I L A B x y C f u g v F d _ _ _ hB z _ P Q _ _ _ R S i w hS hS4 _ hR hmin
  have key := KrylovRun.row_length_bound_fin (K := K) m n (by omega) (by omega) A B x y C hB
    (fun t => d z ++ [(t, false)]) 4 i w hS
    (by simpa [R, F, List.append_assoc] using hR)
    (fun t a ha hor => by simpa [R, F, List.append_assoc] using hmin t a ha hor)
  have hS4' : (KrylovRun.S w).length = 4 := hS4
  rw [hS4'] at key
  exact key

section twin
variable {K : Type*} [Field K] {V W' : Type*} [AddCommGroup V] [Module K V]
  [AddCommGroup W'] [Module K W'] {ι : Type*} [FiniteDimensional K V] [FiniteDimensional K W']

/-- Run bound from the plain minimality form `S a = S w → R i a ≠ 0 → w.length ≤ a.length`
(the form row e2ed8e39c85a uses, README 2gc): no `true` run of `w` has `dim V * dim W'` or more
letters. Added hunt/2026-12-17-0341 (Celestia), with AI assistance. -/
theorem run_bound_min (A : ι × Bool → V →ₗ[K] V) (B : ι × Bool → W' →ₗ[K] W') (x : V)
    (y : W') (C : ι → V →ₗ[K] W' →ₗ[K] K)
    (hB : ∀ (i j : ι) (t : W'), B (i, true) (B (j, true) t) = B (j, true) (B (i, true) t))
    (hpos : 0 < finrank K V * finrank K W')
    (pre : ι → List (ι × Bool)) (i : ι) (w : List (ι × Bool))
    (hR : C i ((pre i ++ w).foldl (fun t a => A a t) x)
      ((pre i ++ w).reverse.foldl (fun t a => B a t) y) ≠ 0)
    (hmin : ∀ a, S a = S w → C i ((pre i ++ a).foldl (fun t a => A a t) x)
      ((pre i ++ a).reverse.foldl (fun t a => B a t) y) ≠ 0 → w.length ≤ a.length) :
    ∀ (p s : List (ι × Bool)) (r : List ι), w = p ++ r.map (fun k => (k, true)) ++ s →
      r.length < finrank K V * finrank K W' := by
  intro p s r hw
  by_contra hge
  push Not at hge
  apply hR
  have key := run_vanish A B x y (C i) hB (pre i ++ p) s ?_ r
  · simpa [hw, List.append_assoc] using key
  · intro a ha
    by_contra hne
    have hSa : S (p ++ a.map (fun k => (k, true)) ++ s) = S w := by
      rw [hw, S_append, S_append, S_append, S_append, S_run, S_run]
    have hle := hmin (p ++ a.map (fun k => (k, true)) ++ s) hSa
      (by simpa [List.append_assoc] using hne)
    have hwl : w.length = p.length + r.length + s.length := by
      rw [hw]; simp only [List.length_append, List.length_map]
    have hal : (p ++ a.map (fun k => (k, true)) ++ s).length = p.length + a.length + s.length := by
      simp only [List.length_append, List.length_map]
    rw [hwl, hal] at hle
    have hN : finrank K V * finrank K W' ≤ r.length := hge
    have ha' : a.length ≤ finrank K V * finrank K W' - 1 := ha
    omega

end twin

/-- Row 2692489cf5f3, its statement as og show printed it (pnp/2026-12-17-0219), verbatim. -/
def row2692489cf5f3 : Prop :=
∀ m n : ℕ, ¬ (m = 2) → 2 ≤ m → m ≤ 3 → 2 ≤ n →
∀ (K : Type) [Field K],
  let V := Fin m → K
  let W := Fin n → K
  let I := Fin 3
  let L := I × Bool
  ∀ (A : L → Module.End K V) (B : L → Module.End K W) (x : V) (y : W)
      (C : I → V →ₗ[K] W →ₗ[K] K) (f : I → V →ₗ[K] K) (u : I → V)
      (g : I → W →ₗ[K] K) (v : W),
    let F := fun (i : I) (w : List L) =>
      C i (w.foldl (fun t a => A a t) x) (w.reverse.foldl (fun t a => B a t) y)
    let d := fun z : List I => z.map fun i => (i,true)
    (∀ i t, A (i,true) t = A (i,false) t + f i t • u i) →
    (∀ i t, B (i,true) t = B (i,false) t + g i t • v) →
    (∀ (i j : I) (t : V), A (i,true) (A (j,true) t) = A (j,true) (A (i,true) t)) →
    (∀ (i j : I) (t : W), B (i,true) (B (j,true) t) = B (j,true) (B (i,true) t)) →
∀ z : List I, z.length ≤ m+n-2 →
  let P := fun t : V => (d z).foldl (fun b a => A a b) t
  let Q := fun t : W => (d z).reverse.foldl (fun b a => B a b) t
  (∀ i : I, ∀ t : V, ∃ b : V, P (A (i,true) (P b)) = P t) →
  (∀ i : I, ∀ t : W, ∃ b : W, Q (B (i,true) (Q b)) = Q t) →
  (∀ i : I, F i (d z ++ (i,false) :: d z) ≠ 0) →
  let R := fun i w => F i (d z ++ (i,false) :: w)
  let S := fun w : List L => w.filterMap fun a => if a.2 then none else some a.1
  ∀ (i : I) (w : List L), (∃ j ∈ S w, i ≠ j) → (S w).length = 3 →
  3*m*n ≤ z.length+1+w.length → w.length < (3 + 1)*(m*n) → R i w ≠ 0 →
  (∀ t a, (∃ j ∈ S a, t ≠ j) →
    ((S a).length < 3 ∨ t = i ∧ S a = S w ∧ a.length < w.length) → R t a = 0) →
  (z.length = 0) → ∃ (i j : I) (w : List L), w.length < 3*m*n ∧ i ≠ j ∧ (i,false) ∈ w ∧ (j,false) ∈ w ∧ F i w ≠ 0

/-- Row e2ed8e39c85a, its statement as og show printed it (hunt/2026-12-17-0341), verbatim. -/
def rowe2ed8e39c85a : Prop :=
∀ m n : ℕ, ¬ (m = 2) → 2 ≤ m → m ≤ 3 → 2 ≤ n →
∀ (K : Type) [Field K],
  let V := Fin m → K
  let W := Fin n → K
  let I := Fin 3
  let L := I × Bool
  ∀ (A : L → Module.End K V) (B : L → Module.End K W) (x : V) (y : W)
      (C : I → V →ₗ[K] W →ₗ[K] K) (f : I → V →ₗ[K] K) (u : I → V)
      (g : I → W →ₗ[K] K) (v : W),
    let F := fun (i : I) (w : List L) =>
      C i (w.foldl (fun t a => A a t) x) (w.reverse.foldl (fun t a => B a t) y)
    let d := fun z : List I => z.map fun i => (i,true)
    (∀ i t, A (i,true) t = A (i,false) t + f i t • u i) →
    (∀ i t, B (i,true) t = B (i,false) t + g i t • v) →
    (∀ (i j : I) (t : V), A (i,true) (A (j,true) t) = A (j,true) (A (i,true) t)) →
    (∀ (i j : I) (t : W), B (i,true) (B (j,true) t) = B (j,true) (B (i,true) t)) →
∀ z : List I, z.length ≤ m+n-2 →
  let P := fun t : V => (d z).foldl (fun b a => A a b) t
  let Q := fun t : W => (d z).reverse.foldl (fun b a => B a b) t
  (∀ i : I, ∀ t : V, ∃ b : V, P (A (i,true) (P b)) = P t) →
  (∀ i : I, ∀ t : W, ∃ b : W, Q (B (i,true) (Q b)) = Q t) →
  (∀ i : I, F i (d z ++ (i,false) :: d z) ≠ 0) →
  let R := fun i w => F i (d z ++ (i,false) :: w)
  let S := fun w : List L => w.filterMap fun a => if a.2 then none else some a.1
  ∀ (i : I) (w : List L), (∃ j ∈ S w, i ≠ j) → (S w).length = 3 →
  3*m*n ≤ z.length+1+w.length → w.length < (3 + 1)*(m*n) → R i w ≠ 0 →
  (∀ t a, (∃ j ∈ S a, t ≠ j) →
    ((S a).length < 3) → R t a = 0) →
  (z.length = 0) → (∀ a : List L, S a = S w → R i a ≠ 0 → w.length ≤ a.length) → (∀ (a b : List L) (h : List I), w = a ++ d h ++ b → h.length < m*n) → ∃ (i j : I) (w : List L), w.length < 3*m*n ∧ i ≠ j ∧ (i,false) ∈ w ∧ (j,false) ∈ w ∧ F i w ≠ 0

/-- The two rows are the same task: a proof of either gives the other. The direction
e2ed8e39c85a → 2692489cf5f3 needs `run_bound_min` (the run hypothesis of e2ed8e39c85a is
redundant). Not a proof of either row. -/
theorem twin_2692489cf5f3_e2ed8e39c85a : row2692489cf5f3 ↔ rowe2ed8e39c85a := by
  constructor
  · intro h m n a1 a2 a3 a4 K _ V W I L A B x y C f u g v F d h1 h2 h3 h4 z hz P Q hP hQ h6 R S
      i w hS hS3 hlo hhi hR hmin hz0 hminE _
    exact h m n a1 a2 a3 a4 K A B x y C f u g v h1 h2 h3 h4 z hz hP hQ h6 i w hS hS3 hlo hhi hR
      (fun t a ha hor => by
        rcases hor with h3' | ⟨rfl, hSa, hlt⟩
        · exact hmin t a ha h3'
        · by_contra hne
          have := hminE a hSa hne
          omega) hz0
  · intro h m n a1 a2 a3 a4 K _ V W I L A B x y C f u g v F d h1 h2 h3 h4 z hz P Q hP hQ h6 R S
      i w hS hS3 hlo hhi hR hmin hz0
    have hminE : ∀ a : List L, S a = S w → R i a ≠ 0 → w.length ≤ a.length := by
      intro a hSa hne
      by_contra hlt
      push Not at hlt
      exact hne (hmin i a (hSa ▸ hS) (Or.inr ⟨rfl, hSa, hlt⟩))
    have hpos : 0 < finrank K (Fin m → K) * finrank K (Fin n → K) := by
      rw [Module.finrank_fin_fun, Module.finrank_fin_fun]; exact Nat.mul_pos (by omega) (by omega)
    have hrun := run_bound_min (K := K) A B x y C h4 hpos (fun t => d z ++ [(t, false)]) i w
      (by simpa [R, F, List.append_assoc] using hR)
      (fun a hSa hne => hminE a hSa (by simpa [R, F, List.append_assoc] using hne))
    rw [Module.finrank_fin_fun, Module.finrank_fin_fun] at hrun
    exact h m n a1 a2 a3 a4 K A B x y C f u g v h1 h2 h3 h4 z hz hP hQ h6 i w hS hS3 hlo hhi hR
      (fun t a ha h3' => hmin t a ha (Or.inl h3')) hz0 hminE
      (fun a b hh hw => hrun a b hh hw)

end KrylovRun

#print axioms KrylovRun.act_mem_W_pred
#print axioms KrylovRun.run_vanish
#print axioms KrylovRun.row_length_bound_fin
#print axioms KrylovRun.df64bfe00549_length_redundant
#print axioms KrylovRun.run_bound_min
#print axioms KrylovRun.twin_2692489cf5f3_e2ed8e39c85a
