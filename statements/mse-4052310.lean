import Mathlib

/-!
# (X² - 4X + 1)² + (3X - 5)² = (X² - 2X + 2)(X² - 6X + 13) in ℝ[X]

The question asks how to factorize `P = (X² - 4X + 1)² + (3X - 5)²` in `ℝ[X]`.
Formalized here as `P = (X² - 2X + 2)(X² - 6X + 13)` in `ℝ[X]`, together with the fact that neither quadratic factor has a real root (so both are irreducible over `ℝ`).

Source: https://math.stackexchange.com/questions/4052310
-/

namespace OMA.S_mse_4052310

theorem main : ((Polynomial.X ^ 2 - 4 * Polynomial.X + 1) ^ 2 + (3 * Polynomial.X - 5) ^ 2 : Polynomial ℝ) = (Polynomial.X ^ 2 - 2 * Polynomial.X + 2) * (Polynomial.X ^ 2 - 6 * Polynomial.X + 13) ∧ (∀ x : ℝ, x ^ 2 - 2 * x + 2 ≠ 0) ∧ (∀ x : ℝ, x ^ 2 - 6 * x + 13 ≠ 0) := by
  sorry

end OMA.S_mse_4052310
