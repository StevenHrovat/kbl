/-
AG25KeyOrder.lean — brick 2le (hunt/2026-12-20-1538, Celestia). Created with AI assistance.
English: the symmetry-breaking key used by the AG25-COVER cut pieces,
  key s = ∑ i ∈ s, 2^i.val   for s : Finset (Fin n),
is the binary code of s: it is injective, strictly below 2^n, monotone under ⊆ and
strictly monotone under ⊂; and it compares by the top differing element (colex):
if m ∈ t, m ∉ s and s, t agree above m, then key s < key t.
So "key a ≤ key (u.map e)" in a piece is a genuine total order on row sets (canonical
lex-min form), and equal keys mean equal row sets.
DMP frame: COUNT 10 lemmas; WHY-LINK key = binary code; TICKS elementary (no bitIndices);
BREAK FIRST: the order is colex (top element first), not lex on sorted lists — the doubt
sits in reading a piece's key, not in these lemmas.
-/
import Mathlib

namespace AG25KeyOrder

/-- the AG25 cut-piece key, verbatim shape: ∑ i ∈ s, (2:ℕ)^i.val -/
def key {n : ℕ} (s : Finset (Fin n)) : ℕ := ∑ i ∈ s, (2 : ℕ) ^ i.val

theorem geom (m : ℕ) : ∑ i ∈ Finset.range m, (2 : ℕ) ^ i + 1 = 2 ^ m := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, pow_succ]; omega

/-- any set of naturals below m has power sum below 2^m -/
theorem sum_lt_of_lt (s : Finset ℕ) (m : ℕ) (h : ∀ i ∈ s, i < m) :
    ∑ i ∈ s, (2 : ℕ) ^ i < 2 ^ m := by
  have hs : s ⊆ Finset.range m := fun i hi => Finset.mem_range.2 (h i hi)
  have := Finset.sum_le_sum_of_subset (f := fun i => (2:ℕ)^i) hs
  have := geom m
  omega

theorem key_low {n : ℕ} (s : Finset (Fin n)) (m : ℕ) (h : ∀ i ∈ s, i.val < m) :
    key s < 2 ^ m := by
  have e : key s = ∑ i ∈ s.map Fin.valEmbedding, (2 : ℕ) ^ i := by
    simp [key, Finset.sum_map]
  rw [e]
  apply sum_lt_of_lt
  intro i hi
  obtain ⟨j, hj, rfl⟩ := Finset.mem_map.1 hi
  exact h j hj

theorem key_split {n : ℕ} (s : Finset (Fin n)) (m : Fin n) :
    key s = key (s.filter (fun i => m < i)) + key (s.filter (fun i => i = m))
      + key (s.filter (fun i => i < m)) := by
  unfold key
  rw [← Finset.sum_filter_add_sum_filter_not s (fun i => m < i)]
  rw [← Finset.sum_filter_add_sum_filter_not (s.filter fun i => ¬ m < i) (fun i => i = m)]
  rw [Finset.filter_filter, Finset.filter_filter]
  have h1 : (s.filter fun i => ¬ m < i ∧ i = m) = s.filter (fun i => i = m) := by
    ext i; simp only [Finset.mem_filter]; constructor
    · rintro ⟨a, _, b⟩; exact ⟨a, b⟩
    · rintro ⟨a, b⟩; exact ⟨a, by subst b; exact lt_irrefl _, b⟩
  have h2 : (s.filter fun i => ¬ m < i ∧ ¬ i = m) = s.filter (fun i => i < m) := by
    ext i; simp only [Finset.mem_filter]; constructor
    · rintro ⟨a, b, c⟩; exact ⟨a, lt_of_le_of_ne (not_lt.1 b) c⟩
    · rintro ⟨a, b⟩; exact ⟨a, not_lt.2 b.le, ne_of_lt b⟩
  rw [h1, h2]; ring

/-- colex comparison by the top differing element -/
theorem key_lt_of_top {n : ℕ} (s t : Finset (Fin n)) (m : Fin n)
    (hmt : m ∈ t) (hms : m ∉ s) (hab : ∀ i, m < i → (i ∈ s ↔ i ∈ t)) : key s < key t := by
  rw [key_split s m, key_split t m]
  have hA : s.filter (fun i => m < i) = t.filter (fun i => m < i) := by
    ext i; simp only [Finset.mem_filter]; constructor
    · rintro ⟨a, b⟩; exact ⟨(hab i b).1 a, b⟩
    · rintro ⟨a, b⟩; exact ⟨(hab i b).2 a, b⟩
  have hM0 : s.filter (fun i => i = m) = ∅ := by
    ext i; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
    intro hi he; subst he; exact hms hi
  have hM1 : t.filter (fun i => i = m) = {m} := by
    ext i; simp only [Finset.mem_filter, Finset.mem_singleton]; constructor
    · rintro ⟨_, b⟩; exact b
    · rintro rfl; exact ⟨hmt, rfl⟩
  have hB : key (s.filter (fun i => i < m)) < 2 ^ m.val :=
    key_low _ _ (fun i hi => (Finset.mem_filter.1 hi).2)
  have hk1 : key ({m} : Finset (Fin n)) = 2 ^ m.val := by simp [key]
  have hk0 : key (∅ : Finset (Fin n)) = 0 := by simp [key]
  rw [hA, hM0, hM1, hk0, hk1]
  omega

theorem key_injective (n : ℕ) : Function.Injective (key (n := n)) := by
  intro s t h
  by_contra hne
  have hne' : (symmDiff s t).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty, Ne, Finset.symmDiff_eq_empty]; exact hne
  set m := (symmDiff s t).max' hne' with hm
  have hmem : m ∈ symmDiff s t := Finset.max'_mem _ _
  have hab : ∀ i, m < i → (i ∈ s ↔ i ∈ t) := by
    intro i hi
    by_contra hc
    have : i ∈ symmDiff s t := by
      rw [Finset.mem_symmDiff]; tauto
    exact absurd (Finset.le_max' _ i this) (not_le.2 hi)
  rw [Finset.mem_symmDiff] at hmem
  rcases hmem with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have := key_lt_of_top t s m h1 h2 (fun i hi => (hab i hi).symm); omega
  · have := key_lt_of_top s t m h1 h2 hab; omega

theorem key_eq_iff {n : ℕ} (s t : Finset (Fin n)) : key s = key t ↔ s = t :=
  (key_injective n).eq_iff

theorem key_mono {n : ℕ} {s t : Finset (Fin n)} (h : s ⊆ t) : key s ≤ key t :=
  Finset.sum_le_sum_of_subset h

theorem key_lt_pow {n : ℕ} (s : Finset (Fin n)) : key s < 2 ^ n :=
  key_low s n (fun i _ => i.isLt)

theorem key_strictMono {n : ℕ} {s t : Finset (Fin n)} (h : s ⊂ t) : key s < key t :=
  lt_of_le_of_ne (key_mono h.subset) (fun e => h.ne (key_injective n e))

end AG25KeyOrder
