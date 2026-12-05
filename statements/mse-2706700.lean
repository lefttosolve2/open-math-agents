import Mathlib

/-!
# The least value of x² + 4xy + 5y² - 4x - 6y + 7 is 2

The question (Spivak, Chapter 1, Problem 17c) asks for the smallest possible value of `x² + 4xy + 5y² - 4x - 6y + 7` over real `x, y`.
Formalized here: the least value is `2`.

Source: https://math.stackexchange.com/questions/2706700
-/

namespace OMA.S_mse_2706700

theorem main : IsLeast (Set.range (fun p : ℝ × ℝ => p.1 ^ 2 + 4 * p.1 * p.2 + 5 * p.2 ^ 2 - 4 * p.1 - 6 * p.2 + 7)) 2 := by
  sorry

end OMA.S_mse_2706700
