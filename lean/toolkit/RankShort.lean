import Mathlib

/-!
# RankShort: the rank-r direct sum of PairShort automata, in Lean (rows 19b7c0691be3, f68fe352a1ec, a8fcdace3f2e: what it gives and what it does not)

Created with AI assistance (hunt/2026-12-17-0726, council run-0726-1217, Celestia).
Need lines: kbl lean/toolkit/README 2gm item 2 / 2gl last line "[open] ... the rank ≥ 2 joint bound
below 3mn", and the outside dead end on row 19b7c0691be3 (og show 07:2x CET 2026-12-17, data only):
"the general bilinear score can be represented as a direct sum of rho synchronized tensor copies ...
no complete Lean proof". This file is that reduction, compiled.

1. `Krylov.*`, `run`, `rrun`, `M`, `act_apply`: copied from PairShort.lean (2gl) so the file stands alone.
2. `rank_short`: if `∑ k < r, φ k (run u s) * ψ k (rrun u t) ≠ 0`, the same holds for a word of length
   `≤ r * (finrank W * finrank V) - 1`. State space `Fin r → (W →ₗ V)`, each copy acted on by
   `X ↦ A a ∘ X ∘ B a` (PairShort's `M`), start `k ↦ (ψ k).smulRight s`, read-out `∑ k, φ k (X k t)`.
3. `general_short`: any bilinear `C` (no rank clause), via a basis of `V`: `r = finrank V`.
4. `core_general`: PairShort's `core` without the rank-one clause and without the base word: the two
   runs around a marked letter shorten to `≤ finrank V * (finrank W * finrank V) - 1` each.
   For the stable-branch rows (m = 3) that is a total of `|z| + 2 + 2 (9 n - 1) = |z| + 18 n`,
   NOT below `3 m n = 9 n`: the direct sum does not close the rank ≥ 2 case; the gap stays open.
-/

open Module

namespace RankShort

namespace Krylov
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
end Krylov

variable {K : Type*} [Field K] {V W : Type*} [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] {ι : Type*}

/-- forward run, first letter innermost (the rows' `w.foldl (fun t a => A a t)`). -/
def run (A : ι → V →ₗ[K] V) (u : List ι) (s : V) : V := u.foldl (fun t a => A a t) s

/-- reversed run (the rows' `w.reverse.foldl (fun t a => B a t)`). -/
def rrun (B : ι → W →ₗ[K] W) (u : List ι) (t : W) : W := u.reverse.foldl (fun t a => B a t) t

lemma run_cons (A : ι → V →ₗ[K] V) (a : ι) (u : List ι) (s : V) :
    run A (a :: u) s = run A u (A a s) := rfl

lemma rrun_cons (B : ι → W →ₗ[K] W) (a : ι) (u : List ι) (t : W) :
    rrun B (a :: u) t = B a (rrun B u t) := by
  simp [rrun, List.foldl_append]

lemma run_append (A : ι → V →ₗ[K] V) (u v : List ι) (s : V) :
    run A (u ++ v) s = run A v (run A u s) := by
  simp [run, List.foldl_append]

lemma rrun_append (B : ι → W →ₗ[K] W) (u v : List ι) (t : W) :
    rrun B (u ++ v) t = rrun B u (rrun B v t) := by
  simp [rrun, List.reverse_append, List.foldl_append]

/-- the forward run as a linear map. -/
def runL (A : ι → V →ₗ[K] V) : List ι → V →ₗ[K] V
  | [] => LinearMap.id
  | a :: u => runL A u ∘ₗ A a

lemma runL_apply (A : ι → V →ₗ[K] V) : ∀ (u : List ι) (s : V), runL A u s = run A u s
  | [], _ => rfl
  | a :: u, s => by
    simp only [runL, LinearMap.comp_apply]
    rw [runL_apply A u, run_cons]

/-- the reversed run as a linear map. -/
def rrunL (B : ι → W →ₗ[K] W) : List ι → W →ₗ[K] W
  | [] => LinearMap.id
  | a :: u => B a ∘ₗ rrunL B u

lemma rrunL_apply (B : ι → W →ₗ[K] W) : ∀ (u : List ι) (t : W), rrunL B u t = rrun B u t
  | [], _ => by simp [rrunL, rrun]
  | a :: u, t => by
    simp only [rrunL, LinearMap.comp_apply]
    rw [rrunL_apply B u, rrun_cons]

/-- the pair action on `W →ₗ V`: `X ↦ A a ∘ X ∘ B a`. -/
def M (A : ι → V →ₗ[K] V) (B : ι → W →ₗ[K] W) (a : ι) : (W →ₗ[K] V) →ₗ[K] (W →ₗ[K] V) where
  toFun X := A a ∘ₗ X ∘ₗ B a
  map_add' X Y := by ext; simp
  map_smul' c X := by ext; simp

lemma M_apply (A : ι → V →ₗ[K] V) (B : ι → W →ₗ[K] W) (a : ι) (X : W →ₗ[K] V) (t : W) :
    M A B a X t = A a (X (B a t)) := by
  simp [M]

lemma act_apply (A : ι → V →ₗ[K] V) (B : ι → W →ₗ[K] W) :
    ∀ (u : List ι) (X : W →ₗ[K] V) (t : W),
      (u.foldl (fun Y a => M A B a Y) X) t = run A u (X (rrun B u t))
  | [], X, t => by simp [run, rrun]
  | a :: u, X, t => by
    rw [List.foldl_cons, act_apply A B u, M_apply, run_cons, rrun_cons]


/-- `r` synchronized copies of the pair action, on `Fin r → (W →ₗ V)`. -/
def Mr (r : ℕ) (A : ι → V →ₗ[K] V) (B : ι → W →ₗ[K] W) (a : ι) :
    (Fin r → (W →ₗ[K] V)) →ₗ[K] (Fin r → (W →ₗ[K] V)) :=
  LinearMap.pi (fun k => (M A B a).comp (LinearMap.proj k))

lemma Mr_apply (r : ℕ) (A : ι → V →ₗ[K] V) (B : ι → W →ₗ[K] W) (a : ι)
    (Z : Fin r → (W →ₗ[K] V)) (k : Fin r) : Mr r A B a Z k = M A B a (Z k) := rfl

lemma actr_apply (r : ℕ) (A : ι → V →ₗ[K] V) (B : ι → W →ₗ[K] W) :
    ∀ (u : List ι) (Z : Fin r → (W →ₗ[K] V)) (k : Fin r),
      (u.foldl (fun Y a => Mr r A B a Y) Z) k = u.foldl (fun Y a => M A B a Y) (Z k)
  | [], _, _ => rfl
  | a :: u, Z, k => by
    rw [List.foldl_cons, List.foldl_cons, actr_apply r A B u, Mr_apply]

/-- Rank-r shortening: if `∑ k, φ k (run u s) * ψ k (rrun u t) ≠ 0` for some word, the same holds
for a word of length at most `r * (finrank W * finrank V) - 1`. -/
theorem rank_short [FiniteDimensional K V] [FiniteDimensional K W] (r : ℕ)
    (A : ι → V →ₗ[K] V) (B : ι → W →ₗ[K] W) (φ : Fin r → V →ₗ[K] K) (ψ : Fin r → W →ₗ[K] K)
    (s : V) (t : W) (u : List ι)
    (hu : ∑ k, φ k (run A u s) * ψ k (rrun B u t) ≠ 0) :
    ∃ u' : List ι, u'.length ≤ r * (finrank K W * finrank K V) - 1 ∧
      ∑ k, φ k (run A u' s) * ψ k (rrun B u' t) ≠ 0 := by
  by_contra hne
  push Not at hne
  let ξ : Fin r → (W →ₗ[K] V) := fun k => (ψ k).smulRight s
  let Φ : (Fin r → (W →ₗ[K] V)) →ₗ[K] K :=
    ∑ k, (φ k).comp ((LinearMap.applyₗ t).comp (LinearMap.proj k))
  have key : ∀ v : List ι, Φ (v.foldl (fun Y a => Mr r A B a Y) ξ) =
      ∑ k, φ k (run A v s) * ψ k (rrun B v t) := by
    intro v
    simp only [Φ, LinearMap.sum_apply, LinearMap.comp_apply]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    show φ k ((v.foldl (fun Y a => Mr r A B a Y) ξ) k t) = _
    rw [actr_apply, act_apply]
    have : run A v (((ψ k).smulRight s) (rrun B v t)) = ψ k (rrun B v t) • run A v s := by
      rw [LinearMap.smulRight_apply, ← runL_apply, ← runL_apply, map_smul]
    simp only [ξ]
    rw [this, map_smul, smul_eq_mul, mul_comm]
  have hfr : finrank K (Fin r → (W →ₗ[K] V)) = r * (finrank K W * finrank K V) := by
    rw [Module.finrank_pi_fintype, Module.finrank_linearMap K K W V]
    simp
  have hv := Krylov.functional_vanish (Mr r A B) ξ Φ (fun a ha => by
      have := hne a (by rw [← hfr]; exact ha)
      rw [← key] at this
      exact this) u
  exact hu (by rw [← key]; exact hv)

/-- Any bilinear form is a sum of `finrank V` products (coordinates of a basis of `V`). -/
lemma bilin_sum [FiniteDimensional K V] (C : V →ₗ[K] W →ₗ[K] K) (v : V) (w : W) :
    C v w = ∑ k, (Module.finBasis K V).coord k v * C ((Module.finBasis K V) k) w := by
  set b := Module.finBasis K V
  conv_lhs => rw [← b.sum_repr v]
  rw [map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [map_smul, LinearMap.smul_apply, smul_eq_mul, Basis.coord_apply]

/-- General shortening, no rank clause: a nonzero two-sided word value `C (run u s) (rrun u t)`
has a witness of length `≤ finrank V * (finrank W * finrank V) - 1`. -/
theorem general_short [FiniteDimensional K V] [FiniteDimensional K W]
    (A : ι → V →ₗ[K] V) (B : ι → W →ₗ[K] W) (C : V →ₗ[K] W →ₗ[K] K) (s : V) (t : W)
    (u : List ι) (hu : C (run A u s) (rrun B u t) ≠ 0) :
    ∃ u' : List ι, u'.length ≤ finrank K V * (finrank K W * finrank K V) - 1 ∧
      C (run A u' s) (rrun B u' t) ≠ 0 := by
  have h := rank_short (finrank K V) A B (fun k => (Module.finBasis K V).coord k)
    (fun k => C ((Module.finBasis K V) k)) s t u (by rw [← bilin_sum]; exact hu)
  obtain ⟨u', hl, hu'⟩ := h
  exact ⟨u', hl, by rw [bilin_sum]; exact hu'⟩

/-- PairShort's `core` without the rank-one clause (and without a base word): a nonzero
`p ++ a :: (u1 ++ c :: u2)` shortens to runs of length `≤ finrank V * (finrank W * finrank V) - 1`
each, keeping the letters `a` and `c`. -/
theorem core_general [FiniteDimensional K V] [FiniteDimensional K W]
    (A : ι → V →ₗ[K] V) (B : ι → W →ₗ[K] W) (C : V →ₗ[K] W →ₗ[K] K) (x : V) (y : W)
    (p : List ι) (a c : ι) (u1 u2 : List ι)
    (h : C (run A (p ++ a :: (u1 ++ c :: u2)) x) (rrun B (p ++ a :: (u1 ++ c :: u2)) y) ≠ 0) :
    ∃ u1' u2' : List ι, u1'.length ≤ finrank K V * (finrank K W * finrank K V) - 1 ∧
      u2'.length ≤ finrank K V * (finrank K W * finrank K V) - 1 ∧
      C (run A (p ++ a :: (u1' ++ c :: u2')) x) (rrun B (p ++ a :: (u1' ++ c :: u2')) y) ≠ 0 := by
  have hform : ∀ w : List ι, C (run A (p ++ a :: w) x) (rrun B (p ++ a :: w) y)
      = C (run A w (A a (run A p x))) (rrun B p (B a (rrun B w y))) := by
    intro w
    rw [run_append, run_cons, rrun_append, rrun_cons]
  set s1 := A a (run A p x) with hs1
  rw [hform] at h
  -- step 1: shorten u1
  let C1 : V →ₗ[K] W →ₗ[K] K :=
    (C.comp (runL A (c :: u2))).compl₂ ((rrunL B p).comp (B a))
  have hC1 : ∀ v w, C1 v w = C (run A (c :: u2) v) (rrun B p (B a w)) := by
    intro v w; simp [C1, LinearMap.compl₂_apply, runL_apply, rrunL_apply]
  have h1 : C1 (run A u1 s1) (rrun B u1 (rrun B (c :: u2) y)) ≠ 0 := by
    rw [hC1, ← run_append, ← rrun_append]
    exact h
  obtain ⟨u1', hl1, h1'⟩ := general_short A B C1 s1 (rrun B (c :: u2) y) u1 h1
  rw [hC1, ← run_append, ← rrun_append] at h1'
  -- step 2: shorten u2
  let C2 : V →ₗ[K] W →ₗ[K] K :=
    C.compl₂ ((rrunL B p).comp ((B a).comp (rrunL B (u1' ++ [c]))))
  have hC2 : ∀ v w, C2 v w = C v (rrun B p (B a (rrun B (u1' ++ [c]) w))) := by
    intro v w; simp [C2, LinearMap.compl₂_apply, rrunL_apply]
  have h2 : C2 (run A u2 (run A (u1' ++ [c]) s1)) (rrun B u2 y) ≠ 0 := by
    rw [hC2, ← run_append, ← rrun_append]
    simpa using h1'
  obtain ⟨u2', hl2, h2'⟩ := general_short A B C2 (run A (u1' ++ [c]) s1) y u2 h2
  rw [hC2, ← run_append, ← rrun_append] at h2'
  refine ⟨u1', u2', hl1, hl2, ?_⟩
  rw [hform]
  simpa using h2'

end RankShort
