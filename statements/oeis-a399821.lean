import Mathlib

/-!
# OEIS A399821

Maximum number of elements in an admissible tuple with consecutive gaps at most `2n`.

The Hardy-Littlewood prime-tuples conjecture predicts infinitely many clusters attaining the bound.
-/

namespace OMA.S_oeis_a399821

/-- Maximum number of elements in an admissible tuple with consecutive gaps at most `2n`. -/
def a (n : ℕ) : ℕ := [1, 2, 6, 19, 41, 75, 165, 253, 391][n]!

theorem main : True := by
  sorry

end OMA.S_oeis_a399821
