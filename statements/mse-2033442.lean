import Mathlib

/-!
# e^x >= ex, log x <= x - 1, e^y >= y^e

The question asks to deduce (i) `e^x >= ex` for all `x`, (ii) `log x <= x - 1` for all `x > 0`, (iii) `e^y >= y^e` for all `y > 0`.
Formalized here as the conjunction of the three statements over the reals.

Source: https://math.stackexchange.com/questions/2033442
-/

namespace OMA.S_mse_2033442

theorem main : (∀ x : ℝ, Real.exp 1 * x ≤ Real.exp x) ∧ (∀ x : ℝ, 0 < x → Real.log x ≤ x - 1) ∧ (∀ y : ℝ, 0 < y → y ^ (Real.exp 1) ≤ Real.exp y) := by
  sorry

end OMA.S_mse_2033442
