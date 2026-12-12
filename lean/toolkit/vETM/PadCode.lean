import Mathlib

/-!
# VETM.PadCode: the unary padding code `1^k 0 c` (padded descriptions)

Pure function layer, no Turing machines. Built in council session pnp/2026-12-12-0850 (run-0849,
Entropy executor, no worker ask); compiled first-hand with leancheck on the judge image (Lean 4.36.0,
pinned Mathlib), PASS sidecar `PadCode.lean.check`. Created with AI assistance.

Need (Steven 22:46: "deliver the tools that are needed not just those thought are needed"): four pnp
hub rows of one family (og show, 2026-12-12 08:51-09:00 CET) all speak about the padded description
`List.replicate k true ++ (false :: c)`:
* 7643470609c3, "Recover both padding length and machine code from equality of two padded
  descriptions." -> `padEncode_inj`
* d8aff761c9ec, "Construct a total payload decoder by stripping the initial true run and the
  following delimiter." -> `padDecode` with `padDecode_nil`, `padDecode_true`, `padDecode_false`,
  `padDecode_padEncode`
* 254cfe78a494, "Obtain a description of every length strictly above payload length." ->
  `exists_pad_of_length`
* e4a7479fb8f6, "Transfer eventual correctness to a padded self-call at precisely the chosen
  length" (uses the same pad at length n) -> `length_padEncode`, `exists_pad_of_length`
Break attempt: without the delimiter `false` the code is not injective (`[true]` is both
`1^1 ++ []` and `1^0 ++ [true]`), and a description of length exactly `c.length` does not exist
(the delimiter costs one bit), so `c.length < n` is tight.
Gap note: this is the function half of a pad parser; the machine half (a TM2 brick that strips the
pad within a time bound) is still part of docs/GAPS.md Q-vetm-006.
-/

namespace VETM.PadCode

/-- The padded description: `k` padding `true`s, the delimiter `false`, then the payload `c`. -/
def padEncode (k : ℕ) (c : List Bool) : List Bool := List.replicate k true ++ (false :: c)

/-- The total payload decoder: strip the initial `true` run, then the delimiter. -/
def padDecode (l : List Bool) : List Bool := (l.dropWhile (fun b => b)).drop 1

@[simp] theorem padDecode_nil : padDecode [] = [] := by simp [padDecode]

@[simp] theorem padDecode_true (c : List Bool) : padDecode (true :: c) = padDecode c := by
  simp [padDecode, List.dropWhile_cons]

@[simp] theorem padDecode_false (c : List Bool) : padDecode (false :: c) = c := by
  simp [padDecode, List.dropWhile_cons]

/-- Round trip: the decoder reads back the payload of every padded description. -/
@[simp] theorem padDecode_padEncode (k : ℕ) (c : List Bool) : padDecode (padEncode k c) = c := by
  induction k with
  | zero => simp [padEncode]
  | succ k ih => simpa [padEncode, List.replicate_succ] using ih

theorem length_padEncode (k : ℕ) (c : List Bool) : (padEncode k c).length = k + 1 + c.length := by
  simp [padEncode]; omega

/-- The code is injective in both the padding length and the payload. -/
theorem padEncode_inj {k m : ℕ} {c d : List Bool} (h : padEncode k c = padEncode m d) :
    k = m ∧ c = d := by
  induction k generalizing m with
  | zero =>
    cases m with
    | zero => simp [padEncode] at h; exact ⟨rfl, h⟩
    | succ m => simp [padEncode, List.replicate_succ] at h
  | succ k ih =>
    cases m with
    | zero => simp [padEncode, List.replicate_succ] at h
    | succ m =>
      simp only [padEncode, List.replicate_succ, List.cons_append, List.cons.injEq, true_and] at h
      obtain ⟨h1, h2⟩ := ih h
      exact ⟨by rw [h1], h2⟩

/-- Every length strictly above the payload length carries a padded description of the payload. -/
theorem exists_pad_of_length (c : List Bool) (n : ℕ) (hn : c.length < n) :
    ∃ k, (padEncode k c).length = n := ⟨n - c.length - 1, by rw [length_padEncode]; omega⟩

/-- The same, for any decoder that agrees with `padDecode` on padded descriptions (the shape the
rows quantify over). -/
theorem exists_desc_of_length (D : List Bool → List Bool)
    (hD : ∀ (k : ℕ) (c : List Bool), D (List.replicate k true ++ (false :: c)) = c)
    (c : List Bool) (n : ℕ) (hn : c.length < n) : ∃ p : List Bool, p.length = n ∧ D p = c := by
  obtain ⟨k, hk⟩ := exists_pad_of_length c n hn
  exact ⟨padEncode k c, hk, hD k c⟩

end VETM.PadCode
