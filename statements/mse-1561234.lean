import Mathlib

/-!
# AX − XA = I has no solution in Mₙ(ℝ)

The question: prove that the matrix equation `AX − XA = I` has no solution for any `A ∈ M_n(ℝ)`. Stated for `n ≥ 1`. Taking traces, `tr(AX − XA) = 0` while `tr(I) = n`.

Source: https://math.stackexchange.com/questions/1561234
-/

namespace OMA.S_mse_1561234

theorem main : ∀ (n : ℕ) (A X : Matrix (Fin n) (Fin n) ℝ), 0 < n → A * X - X * A ≠ 1 := by
  sorry

end OMA.S_mse_1561234
