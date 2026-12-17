import Mathlib

/-!
# PairShort: rank-one rows of the stable branch shorten below `3 m n` (rows 3131a1c17480 and fd6d290afc94)

Created with AI assistance (hunt/2026-12-17-0637, council run-0637-1217, Celestia; row fd6d290afc94 by hunt/2026-12-17-1434, council run-1434-1217).
Need line: kbl lean/toolkit/README 2gk [open] "whether one short word can pass both tests"
(StableRankOne.lean split `R i w ≠ 0` into a V-side and a W-side test under the rank-one clause).

1. `Krylov.*`: the general section of KrylovRun.lean (README 2fn), copied so this file stands alone.
2. `pair_short`: if `φ (A-run of u from s) * ψ (reversed B-run of u from t) ≠ 0` for some word,
   the same holds for a word of length `≤ finrank W * finrank V - 1`. State space `W →ₗ V`
   with `X ↦ A a ∘ X ∘ B a`; start `ψ.smulRight s`; read-out `X ↦ φ (X t)`.
3. `core`: with the rank-one clause on `(s, t) ↦ C s (rrun B p t)` and a nonzero base word
   `p ++ a :: p`, a nonzero `p ++ a :: (u1 ++ c :: u2)` shortens to runs `u1'`, `u2'` of length
   `≤ m n - 1` each, keeping the marked letter `c`.
4. `row_3131a1c17480`: the og show statement of row 3131a1c17480 (06:4x CET 2026-12-17), copied
   verbatim, proved: total length `≤ 4 + 1 + 8 + 1 + 8 = 22 < 27`. Uses only the rank-one clause,
   the base clause and `∃ j ∈ S w, i ≠ j`; commutation, stable images, the pattern and the
   vanishing clause are not needed. Without rank one the W-side functional depends on the final
   V state, so no single `m n`-dimensional automaton exists (rows f68fe352a1ec, a8fcdace3f2e).
-/

open Module

namespace PairShort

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

/-- Pair shortening: if `φ (run u s) * ψ (rrun u t) ≠ 0` for some word, the same holds for a
word of length at most `finrank (W →ₗ V) - 1`. -/
theorem pair_short [FiniteDimensional K V] [FiniteDimensional K W]
    (A : ι → V →ₗ[K] V) (B : ι → W →ₗ[K] W) (φ : V →ₗ[K] K) (ψ : W →ₗ[K] K) (s : V) (t : W)
    (u : List ι) (hu : φ (run A u s) * ψ (rrun B u t) ≠ 0) :
    ∃ u' : List ι, u'.length ≤ finrank K W * finrank K V - 1 ∧
      φ (run A u' s) * ψ (rrun B u' t) ≠ 0 := by
  by_contra hne
  push Not at hne
  let ξ : W →ₗ[K] V := ψ.smulRight s
  let Φ : (W →ₗ[K] V) →ₗ[K] K := φ.comp (LinearMap.applyₗ t)
  have key : ∀ v : List ι, Φ (v.foldl (fun Y a => M A B a Y) ξ) = φ (run A v s) * ψ (rrun B v t) := by
    intro v
    simp only [Φ, ξ, LinearMap.comp_apply, LinearMap.applyₗ_apply_apply]
    rw [act_apply]
    have : run A v ((ψ.smulRight s) (rrun B v t)) = ψ (rrun B v t) • run A v s := by
      rw [LinearMap.smulRight_apply, ← runL_apply, ← runL_apply, map_smul]
    rw [this, map_smul, smul_eq_mul, mul_comm]
  have hfr : finrank K (W →ₗ[K] V) = finrank K W * finrank K V := Module.finrank_linearMap K K W V
  have hv := Krylov.functional_vanish (M A B) ξ Φ (fun a ha => by
      have := hne a (by rw [← hfr]; exact ha)
      rw [← key] at this
      exact this) u
  exact hu (by rw [← key]; exact hv)

/-- Rank-one shortening around one marked letter `c`. With the rank-one clause on
`(s, t) ↦ C s (rrun B p t)` and a nonzero base word `p ++ a :: p`, a nonzero word
`p ++ a :: (u1 ++ c :: u2)` can be replaced by one whose two runs `u1`, `u2` each have length
at most `finrank W * finrank V - 1`. -/
theorem core [FiniteDimensional K V] [FiniteDimensional K W]
    (A : ι → V →ₗ[K] V) (B : ι → W →ₗ[K] W) (C : V →ₗ[K] W →ₗ[K] K) (x : V) (y : W)
    (p : List ι) (a c : ι)
    (hrank : ∀ (s s' : V) (t t' : W),
      C s (rrun B p t) * C s' (rrun B p t') = C s (rrun B p t') * C s' (rrun B p t))
    (hbase : C (run A (p ++ a :: p) x) (rrun B (p ++ a :: p) y) ≠ 0)
    (u1 u2 : List ι)
    (h : C (run A (p ++ a :: (u1 ++ c :: u2)) x) (rrun B (p ++ a :: (u1 ++ c :: u2)) y) ≠ 0) :
    ∃ u1' u2' : List ι, u1'.length ≤ finrank K W * finrank K V - 1 ∧
      u2'.length ≤ finrank K W * finrank K V - 1 ∧
      C (run A (p ++ a :: (u1' ++ c :: u2')) x) (rrun B (p ++ a :: (u1' ++ c :: u2')) y) ≠ 0 := by
  -- the general word value
  have hform : ∀ w : List ι, C (run A (p ++ a :: w) x) (rrun B (p ++ a :: w) y)
      = C (run A w (A a (run A p x))) (rrun B p (B a (rrun B w y))) := by
    intro w
    rw [run_append, run_cons, rrun_append, rrun_cons]
  set s1 := A a (run A p x) with hs1
  set s0 := run A p s1 with hs0
  set t0 := B a (rrun B p y) with ht0
  have hb : C s0 (rrun B p t0) ≠ 0 := by
    have := hbase
    rw [hform] at this
    exact this
  let φ : V →ₗ[K] K := (C.flip (rrun B p t0))
  let ψ : W →ₗ[K] K := (C s0).comp ((rrunL B p).comp (B a))
  have hφ : ∀ s, φ s = C s (rrun B p t0) := fun s => rfl
  have hψ : ∀ t, ψ t = C s0 (rrun B p (B a t)) := by
    intro t; simp [ψ, rrunL_apply]
  -- nonvanishing iff the product of the two one-sided tests
  have hiff : ∀ w : List ι, C (run A (p ++ a :: w) x) (rrun B (p ++ a :: w) y) ≠ 0 ↔
      φ (run A w s1) * ψ (rrun B w y) ≠ 0 := by
    intro w
    rw [hform, hφ, hψ]
    have e := hrank (run A w s1) s0 (B a (rrun B w y)) t0
    constructor
    · intro hw
      have : C (run A w s1) (rrun B p (B a (rrun B w y))) * C s0 (rrun B p t0) ≠ 0 :=
        mul_ne_zero hw hb
      rw [e] at this
      exact this
    · intro hw
      rw [← e] at hw
      exact left_ne_zero_of_mul hw
  rw [hiff] at h
  -- step 1: shorten u1
  have h1 : (φ.comp (runL A (c :: u2))) (run A u1 s1) * ψ (rrun B u1 (rrun B (c :: u2) y)) ≠ 0 := by
    rw [LinearMap.comp_apply, runL_apply, ← run_append, ← rrun_append]
    exact h
  obtain ⟨u1', hl1, h1'⟩ := pair_short A B (φ.comp (runL A (c :: u2))) ψ s1 (rrun B (c :: u2) y) u1 h1
  rw [LinearMap.comp_apply, runL_apply, ← run_append, ← rrun_append] at h1'
  -- step 2: shorten u2
  have h2 : φ (run A u2 (run A (u1' ++ [c]) s1)) * (ψ.comp (rrunL B (u1' ++ [c]))) (rrun B u2 y) ≠ 0 := by
    rw [LinearMap.comp_apply, rrunL_apply, ← run_append, ← rrun_append]
    simpa using h1'
  obtain ⟨u2', hl2, h2'⟩ := pair_short A B φ (ψ.comp (rrunL B (u1' ++ [c]))) (run A (u1' ++ [c]) s1) y u2 h2
  rw [LinearMap.comp_apply, rrunL_apply, ← run_append, ← rrun_append] at h2'
  refine ⟨u1', u2', hl1, hl2, ?_⟩
  rw [hiff]
  simpa using h2'

end PairShort

/-- Row fd6d290afc94 (og show 14:3x CET 2026-12-17), statement copied verbatim. Length: z + 1 + 17 + 1 + 17 <= 7 + 36 = 43 < 54. -/
theorem t_fd6d290afc94 :
    ∀ m n : ℕ, ¬ (n ≤ 5) → ¬ (m = 2) → 2 ≤ m → m ≤ 3 → 2 ≤ n → n = 6 →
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
      ¬(z.length = 0) → z.length ≠ 1 → ((S w).head? ≠ some i) → (∀ (s s' : V) (t t' : W), C i s (Q t) * C i s' (Q t') = C i s (Q t') * C i s' (Q t)) → ∃ (i j : I) (w : List L), w.length < 3*m*n ∧ i ≠ j ∧ (i,false) ∈ w ∧ (j,false) ∈ w ∧ F i w ≠ 0 := by
  intro m n hn5 hm hm2 hm3 hn2 hn6 K _ V W I L A B x y C f u g v F d hA hB hAc hBc z hz P Q hP hQ
    hbase R S i w hj hS3 hlo hhi hR hmin hz0 hz1 hhead hrank
  obtain ⟨j, hjS, hij⟩ := hj
  have hjw : (j, false) ∈ w := by
    simp only [S, List.mem_filterMap] at hjS
    obtain ⟨⟨k, b⟩, hk, hkb⟩ := hjS
    cases b <;> simp at hkb
    subst hkb
    exact hk
  obtain ⟨u1, u2, rfl⟩ := List.append_of_mem hjw
  obtain ⟨u1', u2', hl1, hl2, hw'⟩ :=
    PairShort.core (K := K) (V := V) (W := W) A B (C i) x y (d z) (i, false) (j, false)
      hrank (hbase i) u1 u2 hR
  refine ⟨i, j, d z ++ (i, false) :: (u1' ++ (j, false) :: u2'), ?_, hij, ?_, ?_, hw'⟩
  · have hV : Module.finrank K V = m := Module.finrank_fin_fun K
    have hW : Module.finrank K W = n := Module.finrank_fin_fun K
    rw [hV, hW] at hl1 hl2
    have hm' : m = 3 := by omega
    subst hm' hn6
    simp only [d, List.length_append, List.length_map, List.length_cons]
    omega
  · simp
  · simp
