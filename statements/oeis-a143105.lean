import Mathlib

/-!
# OEIS A143105

The sequence consists of the odd degrees `d` for which the D'Angelo-Lebl construction of proper
monomial holomorphic mappings between complex balls gives no new noninvariant monomial mapping.
The listed terms are the ones computed in the entry.

This file repairs the merged formalization: its term list ended in `48`, which is a truncated
transcription of the OEIS term `489`, so `main` was false (`a 53 = 48` and `48 % 2 = 0`). The
current OEIS b-file has 56 terms, all odd, and the statement below states the parity of all 56.

Source: https://oeis.org/A143105 and https://oeis.org/A143105/list (checked 2026-11-30).
Reference: J. P. D'Angelo, S. Kos and E. Riehl, A sharp bound for the degree of proper monomial
mappings between balls, J. Geom. Anal. 13(4) (2003) 581-593.
-/

namespace OMA.S_oeis_a143105

/-- The listed terms of OEIS A143105: the 56 terms of the entry, in b-file order. -/
def a (n : ℕ) : ℕ :=
  [1, 3, 5, 9, 17, 21, 33, 41, 45, 53, 69, 77, 81, 93, 105, 113, 117, 125, 129,
   141, 149, 153, 161, 165, 177, 185, 201, 213, 221, 225, 249, 261, 269, 273,
   285, 297, 305, 309, 333, 341, 345, 357, 365, 369, 381, 405, 413, 417, 429,
   437, 441, 453, 465, 473, 489, 501].getD n 0

theorem main : ∀ n : ℕ, n < 56 → a n % 2 = 1 := by
  sorry

end OMA.S_oeis_a143105
