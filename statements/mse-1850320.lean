import Mathlib

/-!
# cos²(π/8) + sin²(15π/8) = 1

The question asks for the exact value of `cos²(π/8) + sin²(15π/8)`.
Formalized here as the equation with value `1`.

Source: https://math.stackexchange.com/questions/1850320
-/

namespace OMA.S_mse_1850320

theorem main : Real.cos (Real.pi / 8) ^ 2 + Real.sin (15 * Real.pi / 8) ^ 2 = 1 := by
  sorry

end OMA.S_mse_1850320
