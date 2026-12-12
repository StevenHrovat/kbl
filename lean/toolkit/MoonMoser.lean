import Mathlib

/-!
# Moon–Moser sharpness bricks: one vertex per block

Bricks read from the pnp hub row 82ee72aa2695 ("Moon and Moser (1965), On cliques in graphs,
Theorem 1. Prove sharpness for n = 3k + 2: the disjoint union of k triangles and one edge has
exactly 2 * 3^k maximal independent sets", owner library-6, feeds B2-10). The row's graph joins two
distinct vertices of `Fin (3k+2)` exactly when they share the block `v / 3`. The row was seated by
another account before our take (council hunt/2026-12-12-1110, run-1109); the proof is staged in
og-neon ready/hunt/ and its statement is proved at the end as `row_82ee72aa2695`.

* `gN`, `enc`: the set that picks, in every block, the vertex at a chosen offset
  (`g : Fin k → Fin 3` for the triangles, `j : Fin 2` for the edge).
* `enc_inj`: different choices give different sets.
* `enc_indep`, `enc_max`: every chosen set is independent and maximal.
* `good_enc`: every maximal independent set is a chosen set (one vertex per block).

DMP reading [I] (rotation lens, kbl docs/LEARNINGS.md 2026-12-11: a step is a size and a turn):
each block is a size (3 or 2) and the chosen offset is its turn; the count is the product of the
sizes. A reading, not a definition. Created with AI assistance.
-/

namespace MoonMoser

/-- offset chosen in block `b`: `g b` for a triangle, `j` for the final edge -/
def gN (k : ℕ) (p : (Fin k → Fin 3) × Fin 2) (b : ℕ) : ℕ :=
  if h : b < k then (p.1 ⟨b, h⟩).val else p.2.val

/-- the set picking, in every block, the vertex at the chosen offset -/
def enc (k : ℕ) (p : (Fin k → Fin 3) × Fin 2) : Finset (Fin (3 * k + 2)) :=
  Finset.univ.filter (fun v => v.val % 3 = gN k p (v.val / 3))

lemma gN_lt (k : ℕ) (p : (Fin k → Fin 3) × Fin 2) (b : ℕ) : gN k p b < 3 := by
  unfold gN; split_ifs
  · exact (p.1 _).isLt
  · have := p.2.isLt; omega

lemma gN_last (k : ℕ) (p : (Fin k → Fin 3) × Fin 2) (b : ℕ) (hb : ¬ b < k) :
    gN k p b < 2 := by
  unfold gN; simp only [hb, dite_false]; exact p.2.isLt

lemma mem_enc {k : ℕ} {p : (Fin k → Fin 3) × Fin 2} {v : Fin (3 * k + 2)} :
    v ∈ enc k p ↔ v.val % 3 = gN k p (v.val / 3) := by
  simp [enc]

lemma enc_inj (k : ℕ) : Function.Injective (enc k) := by
  rintro ⟨g, j⟩ ⟨g', j'⟩ h
  have key : ∀ v, v ∈ enc k (g, j) ↔ v ∈ enc k (g', j') := fun v => by rw [h]
  refine Prod.ext ?_ ?_
  · funext i
    have hi := i.isLt
    have hg := (g i).isLt
    have hv := key ⟨3 * i.val + (g i).val, by omega⟩
    simp only [mem_enc] at hv
    have h1 : (3 * i.val + (g i).val) / 3 = i.val := by omega
    have h2 : (3 * i.val + (g i).val) % 3 = (g i).val := by omega
    rw [h1, h2] at hv
    have hgN : gN k (g, j) i.val = (g i).val := by simp [gN, hi]
    have hgN' : gN k (g', j') i.val = (g' i).val := by simp [gN, hi]
    rw [hgN, hgN'] at hv
    exact Fin.ext (hv.mp rfl)
  · have hj := j.isLt
    have hv := key ⟨3 * k + j.val, by omega⟩
    simp only [mem_enc] at hv
    have h1 : (3 * k + j.val) / 3 = k := by omega
    have h2 : (3 * k + j.val) % 3 = j.val := by omega
    rw [h1, h2] at hv
    have hgN : gN k (g, j) k = j.val := by simp [gN]
    have hgN' : gN k (g', j') k = j'.val := by simp [gN]
    rw [hgN, hgN'] at hv
    exact Fin.ext (hv.mp rfl)

lemma enc_indep (k : ℕ) (p : (Fin k → Fin 3) × Fin 2) :
    ∀ x ∈ enc k p, ∀ y ∈ enc k p, ¬ (x ≠ y ∧ x.val / 3 = y.val / 3) := by
  intro x hx y hy ⟨hne, hb⟩
  rw [mem_enc] at hx hy
  apply hne
  apply Fin.ext
  rw [hb] at hx
  omega

lemma enc_max (k : ℕ) (p : (Fin k → Fin 3) × Fin 2) :
    ∀ v : Fin (3 * k + 2), v ∉ enc k p → ∃ u ∈ enc k p, v ≠ u ∧ v.val / 3 = u.val / 3 := by
  intro v hv
  have hv3 := v.isLt
  have hlt := gN_lt k p (v.val / 3)
  have hbound : 3 * (v.val / 3) + gN k p (v.val / 3) < 3 * k + 2 := by
    by_cases hb : v.val / 3 < k
    · omega
    · have := gN_last k p (v.val / 3) hb; omega
  refine ⟨⟨3 * (v.val / 3) + gN k p (v.val / 3), hbound⟩, ?_, ?_, ?_⟩
  · rw [mem_enc]
    show (3 * (v.val / 3) + gN k p (v.val / 3)) % 3 = gN k p ((3 * (v.val / 3) + gN k p (v.val / 3)) / 3)
    have h1 : (3 * (v.val / 3) + gN k p (v.val / 3)) / 3 = v.val / 3 := by omega
    rw [h1]; omega
  · intro hvu
    apply hv
    rw [hvu, mem_enc]
    show (3 * (v.val / 3) + gN k p (v.val / 3)) % 3 = gN k p ((3 * (v.val / 3) + gN k p (v.val / 3)) / 3)
    have h1 : (3 * (v.val / 3) + gN k p (v.val / 3)) / 3 = v.val / 3 := by omega
    rw [h1]; omega
  · show v.val / 3 = (3 * (v.val / 3) + gN k p (v.val / 3)) / 3
    omega

lemma good_enc (k : ℕ) (I : Finset (Fin (3 * k + 2)))
    (hind : ∀ x ∈ I, ∀ y ∈ I, ¬ (x ≠ y ∧ x.val / 3 = y.val / 3))
    (hmax : ∀ v : Fin (3 * k + 2), v ∉ I → ∃ u ∈ I, v ≠ u ∧ v.val / 3 = u.val / 3) :
    ∃ p, enc k p = I := by
  classical
  have hex : ∀ v : Fin (3 * k + 2), ∃ u ∈ I, u.val / 3 = v.val / 3 := by
    intro v
    by_cases hv : v ∈ I
    · exact ⟨v, hv, rfl⟩
    · obtain ⟨u, hu, -, hb⟩ := hmax v hv
      exact ⟨u, hu, hb.symm⟩
  have huniq : ∀ x ∈ I, ∀ y ∈ I, x.val / 3 = y.val / 3 → x = y := by
    intro x hx y hy hb
    by_contra hne
    exact hind x hx y hy ⟨hne, hb⟩
  let c : Fin k → Fin (3 * k + 2) := fun i =>
    Classical.choose (hex ⟨3 * i.val, by have := i.isLt; omega⟩)
  have hc : ∀ i : Fin k, c i ∈ I ∧ (c i).val / 3 = i.val := by
    intro i
    have := Classical.choose_spec (hex ⟨3 * i.val, by have := i.isLt; omega⟩)
    refine ⟨this.1, ?_⟩
    have h2 := this.2
    simp only at h2
    rw [h2]; omega
  obtain ⟨cj, hcjI, hcj⟩ := hex ⟨3 * k, by omega⟩
  have hcj' : cj.val / 3 = k := by rw [hcj]; simp only; omega
  have hcj2 : cj.val % 3 < 2 := by have := cj.isLt; omega
  let g : Fin k → Fin 3 := fun i => ⟨(c i).val % 3, Nat.mod_lt _ (by norm_num)⟩
  let j : Fin 2 := ⟨cj.val % 3, hcj2⟩
  refine ⟨(g, j), ?_⟩
  have key : ∀ v : Fin (3 * k + 2), ∃ u ∈ I, u.val / 3 = v.val / 3 ∧
      gN k (g, j) (v.val / 3) = u.val % 3 := by
    intro v
    by_cases hb : v.val / 3 < k
    · refine ⟨c ⟨v.val / 3, hb⟩, (hc _).1, (hc _).2, ?_⟩
      simp [gN, hb, g]
    · have hv := v.isLt
      have hbk : v.val / 3 = k := by omega
      refine ⟨cj, hcjI, by rw [hcj', hbk], ?_⟩
      simp [gN, hb, j]
  ext v
  rw [mem_enc]
  obtain ⟨u, huI, hub, hgu⟩ := key v
  rw [hgu]
  constructor
  · intro hm
    have : v = u := Fin.ext (by omega)
    rw [this]; exact huI
  · intro hv
    rw [huniq v hv u huI hub.symm]


theorem row_82ee72aa2695 : ∀ (k : ℕ), let e : Fin (3 * k + 2) → Fin (3 * k + 2) → Bool := fun u v => decide (u ≠ v ∧ (u : ℕ) / 3 = (v : ℕ) / 3); ((Finset.univ : Finset (Fin (3 * k + 2))).powerset.filter (fun I => (∀ x ∈ I, ∀ y ∈ I, e x y = false) ∧ ∀ v : Fin (3 * k + 2), v ∉ I → ∃ u ∈ I, e v u = true)).card = 2 * 3 ^ k := by
  intro k e
  have hset : ((Finset.univ : Finset (Fin (3 * k + 2))).powerset.filter (fun I => (∀ x ∈ I, ∀ y ∈ I, e x y = false) ∧ ∀ v : Fin (3 * k + 2), v ∉ I → ∃ u ∈ I, e v u = true)) = Finset.univ.image (enc k) := by
    ext I
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and,
      Finset.mem_image, Finset.mem_univ, e, decide_eq_false_iff_not, decide_eq_true_eq]
    constructor
    · rintro ⟨hind, hmax⟩
      exact good_enc k I hind hmax
    · rintro ⟨p, rfl⟩
      exact ⟨enc_indep k p, enc_max k p⟩
  rw [hset, Finset.card_image_of_injective _ (enc_inj k)]
  simp [Finset.card_univ, Fintype.card_prod]
  ring

end MoonMoser
