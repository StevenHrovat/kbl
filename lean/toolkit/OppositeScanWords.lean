import Mathlib

/-!
DMP / PDL IM Frame (e0f178683006, opposite width-three scans, layout 5: word-level lemmas):
- COUNT: letters L := Option (Fin 3) × Bool (8 letters), words W := List L, colour c : Fin 3.
  The predicates clean, test, short are copied verbatim from the statement of pnp row
  e0f178683006 (and its rest c05965580b0f); reject / forbid are restated over an abstract
  feature map F into any Q-module.
- WHY-LINKS:
  (1) short implies test; the empty word is clean for every colour and short.
  (2) clean is closed under append, sublists and reverse (so stable under the w.reverse used for B).
  (3) reject / forbid are monotone in the rejection schedule D and the success schedule G;
      a clean G-word with zero feature is always forbidden.
  (4) Word counts: 73 words of length at most 2, and each colour has exactly 30 clean short words
      (5 clean letters give 31 words of length at most 2; only the double-blank word fails test).
- OPEN: the ask of e0f178683006 itself (every fit of layout 5 is forbidden) is not proved here.
-/

namespace KBL.OppositeScanWords

abbrev L := Option (Fin 3) × Bool
abbrev W := List L

def clean (c : Fin 3) (w : W) : Prop := ∀ e ∈ w, e.2 = true ∨ e.1 = some c
def test (w : W) : Prop := (w.filter fun e => e.1.isNone).length ≤ 1 ∧ w.length ≤ 3
def short (w : W) : Prop := test w ∧ w.length ≤ 2

theorem short_test {w : W} (h : short w) : test w := h.1

theorem clean_nil (c : Fin 3) : clean c [] := by simp [clean]

theorem short_nil : short [] := by simp [short, test]

theorem clean_append {c : Fin 3} {w v : W} (hw : clean c w) (hv : clean c v) :
    clean c (w ++ v) := by
  intro e he
  rcases List.mem_append.1 he with h | h
  · exact hw e h
  · exact hv e h

theorem clean_reverse_iff (c : Fin 3) (w : W) : clean c w.reverse ↔ clean c w := by
  simp [clean]

theorem clean_sublist {c : Fin 3} {w v : W} (hs : w.Sublist v) (hv : clean c v) :
    clean c w := fun e he => hv e (hs.subset he)

variable {T : Type*} [AddCommGroup T] [Module ℚ T]

def reject (F : W → T) (D : W → Prop) (c : Fin 3) : Submodule ℚ T :=
  Submodule.span ℚ (F '' {w : W | D w ∧ ¬ clean c w})

def forbid (F : W → T) (D G : W → Prop) : Prop :=
  ∃ (c : Fin 3) (w : W), G w ∧ clean c w ∧ F w ∈ reject F D c

theorem reject_mono (F : W → T) {D D' : W → Prop} (h : ∀ w, D w → D' w) (c : Fin 3) :
    reject F D c ≤ reject F D' c := by
  apply Submodule.span_mono
  rintro _ ⟨w, ⟨hd, hc⟩, rfl⟩
  exact ⟨w, ⟨h w hd, hc⟩, rfl⟩

theorem forbid_mono (F : W → T) {D D' G G' : W → Prop}
    (hD : ∀ w, D w → D' w) (hG : ∀ w, G w → G' w) :
    forbid F D G → forbid F D' G' := by
  rintro ⟨c, w, hg, hc, hm⟩
  exact ⟨c, w, hG w hg, hc, reject_mono F hD c hm⟩

theorem forbid_of_zero (F : W → T) (D G : W → Prop) {c : Fin 3} {w : W}
    (hg : G w) (hc : clean c w) (h0 : F w = 0) : forbid F D G :=
  ⟨c, w, hg, hc, by rw [h0]; exact Submodule.zero_mem _⟩

instance (c : Fin 3) (w : W) : Decidable (clean c w) := by unfold clean; infer_instance
instance (w : W) : Decidable (short w) := by unfold short test; infer_instance

def allLetters : List L :=
  [(none, false), (none, true), (some 0, false), (some 0, true),
   (some 1, false), (some 1, true), (some 2, false), (some 2, true)]

theorem allLetters_complete (e : L) : e ∈ allLetters := by
  rcases e with ⟨o, b⟩
  rcases o with _ | i <;> [skip; fin_cases i] <;> cases b <;> simp [allLetters]

theorem allLetters_nodup : allLetters.Nodup := by decide

def wordsLe2 : List W :=
  [[]] ++ allLetters.map (fun a => [a]) ++
    allLetters.flatMap (fun a => allLetters.map (fun b => [a, b]))

theorem card_letters : Fintype.card L = 8 := by decide

theorem wordsLe2_length : wordsLe2.length = 73 := by decide

theorem cleanShort_count (c : Fin 3) :
    (wordsLe2.filter (fun w => decide (short w ∧ clean c w))).length = 30 := by
  fin_cases c <;> decide

end KBL.OppositeScanWords
