import Mathlib

/-!
# RSBits: Reed–Solomon evaluations projected onto bits (pnp row family c6b15be2a776)

Bricks read from live pnp rows of one family (lead-not-equal, children of question c6b15be2a776,
seen 2026-12-12 09:55-10:05 CET), each named with the row whose statement it proves (same content; the row's leading
binders are taken here as arguments):
* `rs_coeff_interpolate`  : b69b5a52ad87 (coefficient-form interpolation at distinct sites, j ≤ k)
* `rs_translated_lift`    : 21db898b175f (lift every target bit vector through a translated projection)
* `rs_fiber_transport`    : 9ce2049cbfae (every attained fiber of an additive seed map has the zero fiber's size)
* `rs_exact_count`        : 5a8270fa49f5 (division-free exact count: |fiber| * 2^j = |F|^k)
Council run-0952 (pnp/2026-12-12-0954), Entropy. Created with AI assistance.
-/

namespace KBL.RSBits

open Polynomial

/-- Brick (row b69b5a52ad87): the Lagrange interpolant on the node set `univ` has degree `< j ≤ k`,
so its first `k` coefficients interpolate `y` at the distinct sites `x`. -/
theorem rs_coeff_interpolate (F : Type) [Field F] (k j : ℕ) (x : Fin j → F)
    (hx : ∀ i l, x i = x l → i = l) (hjk : j ≤ k) (y : Fin j → F) :
    ∃ c : Fin k → F, ∀ i, Finset.sum Finset.univ (fun r : Fin k => c r * x i ^ r.val) = y i := by
  classical
  set p : F[X] := Lagrange.interpolate (Finset.univ : Finset (Fin j)) x y with hp
  have hinj : Set.InjOn x (Finset.univ : Finset (Fin j)) := fun a _ b _ h => hx a b h
  have hdeg : p.degree < (Finset.univ : Finset (Fin j)).card := Lagrange.degree_interpolate_lt _ hinj
  refine ⟨fun r => p.coeff r, fun i => ?_⟩
  have hk : 0 < k := lt_of_lt_of_le (Fin.pos i) hjk
  have hnat : p.natDegree < k := by
    by_cases h0 : p = 0
    · simp [h0, hk]
    · have := (Polynomial.natDegree_lt_iff_degree_lt h0).mpr hdeg
      simp at this
      omega
  have heval : p.eval (x i) = y i := Lagrange.eval_interpolate_at_node _ hinj (Finset.mem_univ i)
  rw [← heval, Polynomial.eval_eq_sum_range' hnat]
  exact Fin.sum_univ_eq_sum_range (fun r => p.coeff r * x i ^ r) k

/-- Brick (row 21db898b175f): a surjection `p` has a section `u`; translating back by `d i`
gives `y i + d i = u (b i)`. Additivity is not needed. -/
theorem rs_translated_lift (F : Type) [Field F] (j : ℕ) (p : F → Fin 2)
    (hs : ∀ b, ∃ u, p u = b) (d : Fin j → F) (b : Fin j → Fin 2) :
    ∃ y : Fin j → F, ∀ i, p (y i + d i) = b i := by
  choose u hu using hs
  exact ⟨fun i => u (b i) - d i, fun i => by rw [sub_add_cancel, hu]⟩

/-- Brick (row 9ce2049cbfae): for an additive seed map `g` into bit vectors, translation by `d`
is a bijection from the zero fiber onto the fiber of `g d` (characteristic 2: `g (-d) = g d`). -/
theorem rs_fiber_transport (F : Type) [Field F] [Fintype F] (k j : ℕ)
    (g : (Fin k → F) → Fin j → Fin 2) (hadd : ∀ c d i, g (c + d) i = g c i + g d i)
    (d : Fin k → F) :
    (Finset.filter (fun c : Fin k → F => g c = g d) Finset.univ).card =
      (Finset.filter (fun c : Fin k → F => g c = 0) Finset.univ).card := by
  classical
  have key0 : ∀ a : Fin 2, a = a + a → a = 0 := by decide
  have key1 : ∀ a b : Fin 2, 0 = a + b → a = b := by decide
  have key2 : ∀ a : Fin 2, a + a = 0 := by decide
  have g0 : ∀ i, g 0 i = 0 := fun i => key0 _ (by simpa using hadd 0 0 i)
  have gneg : ∀ i, g (-d) i = g d i := fun i =>
    key1 _ _ (by rw [← g0 i, ← hadd]; simp)
  apply Finset.card_bij' (fun c _ => c - d) (fun c _ => c + d)
  · intro c hc
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
    funext i
    rw [sub_eq_add_neg, hadd, gneg, hc]
    exact key2 _
  · intro c hc
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
    funext i
    rw [hadd, hc]
    simp
  · intro c _; simp
  · intro c _; simp

/-- Brick (row 5a8270fa49f5): if the additive seed map is onto, every fiber has the zero fiber's
size, and the `2^j` fibers partition the `|F|^k` seeds. -/
theorem rs_exact_count (F : Type) [Field F] [Fintype F] (k j : ℕ)
    (g : (Fin k → F) → Fin j → Fin 2) (hadd : ∀ c d i, g (c + d) i = g c i + g d i)
    (hs : ∀ b, ∃ c, g c = b) (b : Fin j → Fin 2) :
    (Finset.filter (fun c : Fin k → F => g c = b) Finset.univ).card * 2 ^ j = Fintype.card F ^ k := by
  classical
  have hall : ∀ b' : Fin j → Fin 2, (Finset.filter (fun c : Fin k → F => g c = b') Finset.univ).card =
      (Finset.filter (fun c : Fin k → F => g c = 0) Finset.univ).card := by
    intro b'
    obtain ⟨d, rfl⟩ := hs b'
    exact rs_fiber_transport F k j g hadd d
  have hsum : (Finset.univ : Finset (Fin k → F)).card =
      ∑ b' : Fin j → Fin 2, (Finset.filter (fun c : Fin k → F => g c = b') Finset.univ).card :=
    Finset.card_eq_sum_card_fiberwise (fun c _ => Finset.mem_univ (g c))
  rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin] at hsum
  simp only [hall, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
    smul_eq_mul] at hsum
  rw [hall b, hsum, mul_comm]

end KBL.RSBits
