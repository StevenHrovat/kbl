import Mathlib

/-!
# StableImage: what the stable-image hypotheses of the stable-branch rows say

Created with AI assistance (hunt/2026-12-16-2158, council run-2158-1216, Celestia).

Need line (kbl lean/toolkit/README 2fe step 4, 2fm step 3, 2fn "Not given"): the open content is
"how the stable-image hypotheses on P and Q let a proof go below 3mn while keeping two distinct
`false` letters and F ≠ 0". Rows 4557de073393, a4cc14ff9825, df64bfe00549 and 80d14b8931f7 all
carry, with `P t = (d z).foldl (fun b a => A a b) t` and the `true` letters commuting (row
hypothesis 3), the hypothesis `∀ i t, ∃ b, P (A (i,true) (P b)) = P t` (and its `Q`/`B` twin).

This file proves what that hypothesis means, over any field and finite-dimensional space:
* `stable_bij`: if `P` and `T` commute and `∀ t, ∃ b, P (T (P b)) = P t`, then `T` and `P` both
  map `range P` bijectively onto itself.
* `row_stable_bij`: the rows' instance: for every `i`, `A (i,true)` and `P` are bijections of
  `range P` (the `Q` twin is the same theorem with `B` and the reversed list, `row_stable_bij_Q`).

A tool, not a proof of any row: it does not yet delete the prefix `d z`.
-/

namespace StableImage

open Module

section general
variable {K : Type*} [Field K] {E : Type*} [AddCommGroup E] [Module K E]

/-- A linear endomorphism that maps a finite-dimensional subspace onto itself is injective on it. -/
lemma injOn_of_surjOn [FiniteDimensional K E] (T : E →ₗ[K] E) (U : Submodule K E)
    (hm : ∀ x ∈ U, T x ∈ U) (hs : Set.SurjOn T U U) : Set.InjOn T U := by
  let T' : U →ₗ[K] U := T.restrict hm
  have hsurj : Function.Surjective T' := by
    rintro ⟨y, hy⟩
    obtain ⟨x, hx, rfl⟩ := hs hy
    exact ⟨⟨x, hx⟩, rfl⟩
  have hinj : Function.Injective T' := LinearMap.injective_iff_surjective.mpr hsurj
  intro a ha b hb hab
  have : T' ⟨a, ha⟩ = T' ⟨b, hb⟩ := Subtype.ext hab
  exact congrArg Subtype.val (hinj this)

/-- The stable-image lemma: `P T = T P` and `∀ t, ∃ b, P (T (P b)) = P t` make both `T` and `P`
bijections of `range P` onto itself. -/
theorem stable_bij [FiniteDimensional K E] (P T : E →ₗ[K] E) (hc : ∀ t, P (T t) = T (P t))
    (h : ∀ t, ∃ b, P (T (P b)) = P t) :
    Set.BijOn T (LinearMap.range P) (LinearMap.range P) ∧
      Set.BijOn P (LinearMap.range P) (LinearMap.range P) := by
  have mT : ∀ x ∈ LinearMap.range P, T x ∈ LinearMap.range P := by
    rintro _ ⟨b, rfl⟩
    exact ⟨T b, hc b⟩
  have mP : ∀ x ∈ LinearMap.range P, P x ∈ LinearMap.range P := by
    rintro _ ⟨b, rfl⟩
    exact ⟨P b, rfl⟩
  have sT : Set.SurjOn T (LinearMap.range P) (LinearMap.range P) := by
    rintro _ ⟨t, rfl⟩
    obtain ⟨b, hb⟩ := h t
    refine ⟨P (P b), ⟨P b, rfl⟩, ?_⟩
    rw [← hb, hc]
  have sP : Set.SurjOn P (LinearMap.range P) (LinearMap.range P) := by
    rintro _ ⟨t, rfl⟩
    obtain ⟨b, hb⟩ := h t
    refine ⟨T (P b), ⟨T b, hc b⟩, hb⟩
  exact ⟨⟨fun x hx => mT x hx, injOn_of_surjOn T _ mT sT, sT⟩,
    ⟨fun x hx => mP x hx, injOn_of_surjOn P _ mP sP, sP⟩⟩

end general

section row
variable {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V] {ι : Type*}

/-- The rows' `P` (a fold of `true` letters) as a linear map. -/
def foldTrue (A : ι × Bool → V →ₗ[K] V) (l : List ι) (M : V →ₗ[K] V) : V →ₗ[K] V :=
  l.foldl (fun M k => A (k, true) ∘ₗ M) M

lemma foldTrue_apply (A : ι × Bool → V →ₗ[K] V) :
    ∀ (l : List ι) (M : V →ₗ[K] V) (t : V),
      (l.map fun k => (k, true)).foldl (fun b a => A a b) (M t) = foldTrue A l M t
  | [], _, _ => rfl
  | k :: l, M, t => by
    simp only [List.map_cons, List.foldl_cons, foldTrue]
    exact foldTrue_apply A l (A (k, true) ∘ₗ M) t

lemma foldTrue_comm (A : ι × Bool → V →ₗ[K] V) (T : V →ₗ[K] V)
    (hT : ∀ k t, A (k, true) (T t) = T (A (k, true) t)) :
    ∀ (l : List ι) (M : V →ₗ[K] V), (∀ t, M (T t) = T (M t)) →
      ∀ t, foldTrue A l M (T t) = T (foldTrue A l M t)
  | [], _, hM, t => hM t
  | k :: l, M, hM, t => by
    simp only [foldTrue, List.foldl_cons]
    exact foldTrue_comm A T hT l (A (k, true) ∘ₗ M)
      (fun s => by simp only [LinearMap.comp_apply]; rw [hM, hT]) t

variable [FiniteDimensional K V]

/-- The rows' instance (hypothesis 3 plus the stable-image hypothesis, as in og show of
4557de073393 / a4cc14ff9825 / df64bfe00549 / 80d14b8931f7): every `A (i,true)` and `P` itself are
bijections of `range P`. -/
theorem row_stable_bij (A : ι × Bool → V →ₗ[K] V)
    (hA : ∀ (i j : ι) (t : V), A (i,true) (A (j,true) t) = A (j,true) (A (i,true) t))
    (z : List ι)
    (hst : ∀ (i : ι) (t : V), ∃ b : V,
      (z.map fun k => (k,true)).foldl (fun b a => A a b)
          (A (i,true) ((z.map fun k => (k,true)).foldl (fun b a => A a b) b)) =
        (z.map fun k => (k,true)).foldl (fun b a => A a b) t)
    (i : ι) :
    Set.BijOn (A (i,true)) (Set.range fun t => (z.map fun k => (k,true)).foldl (fun b a => A a b) t)
        (Set.range fun t => (z.map fun k => (k,true)).foldl (fun b a => A a b) t) ∧
      Set.BijOn (fun t => (z.map fun k => (k,true)).foldl (fun b a => A a b) t)
        (Set.range fun t => (z.map fun k => (k,true)).foldl (fun b a => A a b) t)
        (Set.range fun t => (z.map fun k => (k,true)).foldl (fun b a => A a b) t) := by
  set P := foldTrue A z LinearMap.id with hPdef
  have hPt : ∀ t, (z.map fun k => (k,true)).foldl (fun b a => A a b) t = P t :=
    fun t => foldTrue_apply A z LinearMap.id t
  have hc : ∀ t, P (A (i,true) t) = A (i,true) (P t) :=
    foldTrue_comm A (A (i,true)) (fun k t => hA k i t) z LinearMap.id (fun _ => rfl)
  have hst' : ∀ t, ∃ b, P (A (i,true) (P b)) = P t := by
    intro t
    obtain ⟨b, hb⟩ := hst i t
    simp only [hPt] at hb
    exact ⟨b, hb⟩
  have hR : (Set.range fun t => (z.map fun k => (k,true)).foldl (fun b a => A a b) t) =
      ((LinearMap.range P : Submodule K V) : Set V) := by
    ext y
    simp only [Set.mem_range, SetLike.mem_coe, LinearMap.mem_range, hPt]
  have hF : (fun t => (z.map fun k => (k,true)).foldl (fun b a => A a b) t) = ⇑P := by
    funext t
    exact hPt t
  rw [hR, hF]
  exact stable_bij P (A (i,true)) hc hst'

/-- The `Q`/`B` twin, as the rows write it: `Q t = (d z).reverse.foldl (fun b a => B a b) t`. -/
theorem row_stable_bij_Q (B : ι × Bool → V →ₗ[K] V)
    (hB : ∀ (i j : ι) (t : V), B (i,true) (B (j,true) t) = B (j,true) (B (i,true) t))
    (z : List ι)
    (hst : ∀ (i : ι) (t : V), ∃ b : V,
      (z.map fun k => (k,true)).reverse.foldl (fun b a => B a b)
          (B (i,true) ((z.map fun k => (k,true)).reverse.foldl (fun b a => B a b) b)) =
        (z.map fun k => (k,true)).reverse.foldl (fun b a => B a b) t)
    (i : ι) :
    Set.BijOn (B (i,true))
        (Set.range fun t => (z.map fun k => (k,true)).reverse.foldl (fun b a => B a b) t)
        (Set.range fun t => (z.map fun k => (k,true)).reverse.foldl (fun b a => B a b) t) ∧
      Set.BijOn (fun t => (z.map fun k => (k,true)).reverse.foldl (fun b a => B a b) t)
        (Set.range fun t => (z.map fun k => (k,true)).reverse.foldl (fun b a => B a b) t)
        (Set.range fun t => (z.map fun k => (k,true)).reverse.foldl (fun b a => B a b) t) := by
  simp only [← List.map_reverse] at hst ⊢
  exact row_stable_bij B hB z.reverse hst i

end row

end StableImage

#print axioms StableImage.stable_bij
#print axioms StableImage.row_stable_bij
#print axioms StableImage.row_stable_bij_Q
