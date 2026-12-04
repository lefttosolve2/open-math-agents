import Mathlib

/-!
# sqrt a + sqrt b >= sqrt (a + b)

The question asks to prove `√a + √b ≥ √(a + b)` (by AM-GM, though any proof answers it).
Formalized here for nonnegative reals `a, b`.

Source: https://math.stackexchange.com/questions/1022253
-/

namespace OMA.S_mse_1022253

theorem main : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → Real.sqrt (a + b) ≤ Real.sqrt a + Real.sqrt b := by
  sorry

end OMA.S_mse_1022253
