import Mathlib

/-!
# The Hankel determinant of n², (n + 1)², …, (n + 4)² is −8

The question: prove that the determinant of the `3 × 3` matrix with rows `(n², (n + 1)², (n + 2)²)`, `((n + 1)², (n + 2)², (n + 3)²)`, `((n + 2)², (n + 3)², (n + 4)²)` is `−8`. Stated for every real `n` (the exam had integer `n`). Expanding by the rule of Sarrus, the determinant is a polynomial in `n` that is identically `−8`.

Source: https://math.stackexchange.com/questions/676586
-/

namespace OMA.S_mse_676586

theorem main : ∀ n : ℝ, Matrix.det !![n ^ 2, (n + 1) ^ 2, (n + 2) ^ 2; (n + 1) ^ 2, (n + 2) ^ 2, (n + 3) ^ 2; (n + 2) ^ 2, (n + 3) ^ 2, (n + 4) ^ 2] = -8 := by
  sorry

end OMA.S_mse_676586
