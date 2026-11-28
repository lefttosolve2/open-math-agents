import Mathlib

/-!
# OEIS A286047: positions of 0 in the {011->1}-transform of the Thue-Morse word

Source: https://oeis.org/A286047 (OEIS Foundation, CC BY-SA 4.0).
Formalization: AI-generated with Claude Code (model claude-opus-5-5), submitted by @SulkBash.

Entry (Clark Kimberling, May 2017), offset 1: Positions of 0 in A286046; complement of A286048.
Comment: Conjecture: 2n - a(n) is in {0,1} for n >= 1.
A286046 (offset 1) is the {011->1}-transform of the Thue-Morse word A010060.

Formalization notes:
* `tm n` is A010060(n) (offset 0): the parity of the sum of the binary digits of n, so the
  Thue-Morse word is tm 0, tm 1, tm 2, ... = 0, 1, 1, 0, 1, 0, 0, 1, ...
* `tr` is the {011->1}-transform: the word is read from left to right, and each occurrence of the
  factor 0, 1, 1 met by the scan is replaced by the single letter 1; every other letter is copied.
* `A286046 i` (i >= 1) is the i-th letter of the transform of the infinite word, read off the
  transform of its first 4 i letters. The first i output letters use at most 3 i input letters
  (the scan looks at most two letters ahead), so this prefix is long enough. The first terms are
  1, 0, 1, 0, 1, 0, 0, 1, 1, 0, the entry's data.
* `a n` is the n-th (n >= 1) position i >= 1 with A286046(i) = 0, counted from 1 as in the entry:
  `Nat.nth` of that set of positions at index n - 1. The first terms are 2, 4, 6, 7, 10, 12, 13, 16,
  the entry's data.
* `main` states the conjecture in the integers: 2n - a(n) is 0 or 1 for every n >= 1.
-/

namespace OMA.S_oeis_a286047

/-- A010060: the Thue-Morse sequence, the parity of the binary digit sum. -/
def tm (n : ℕ) : ℕ := (Nat.digits 2 n).sum % 2

/-- The {011->1}-transform of a word, scanning from left to right. -/
def tr : List ℕ → List ℕ
  | 0 :: 1 :: 1 :: t => 1 :: tr t
  | x :: t => x :: tr t
  | [] => []

/-- A286046(i) for i >= 1: the i-th letter of the transform of the Thue-Morse word. -/
def A286046 (i : ℕ) : ℕ := (tr ((List.range (4 * i)).map tm)).getD (i - 1) 0

/-- A286047(n) for n >= 1: the position of the n-th 0 in A286046. -/
noncomputable def a (n : ℕ) : ℕ := Nat.nth (fun i => 1 ≤ i ∧ A286046 i = 0) (n - 1)

/-- Kimberling's conjecture. -/
theorem main : ∀ n : ℕ, 1 ≤ n → (2 * n : ℤ) - a n = 0 ∨ (2 * n : ℤ) - a n = 1 := by
  sorry

end OMA.S_oeis_a286047
