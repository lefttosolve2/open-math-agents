import Mathlib

/-!
# If |x - 2| < 0.001 then |1/x - 1/2| < 3 × 10⁻³

The question asks to prove that `|x - 2| < 0.001` implies `|1/x - 1/2| < 3 × 10⁻³`.
Formalized here for real `x`.

Source: https://math.stackexchange.com/questions/1393696
-/

namespace OMA.S_mse_1393696

theorem main : ∀ x : ℝ, |x - 2| < 0.001 → |1 / x - 1 / 2| < 3 * 10 ^ (-3 : ℤ) := by
  sorry

end OMA.S_mse_1393696
