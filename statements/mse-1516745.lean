import Mathlib

/-!
# a^3 + a = b^3 + b implies a = b

The question asks to show that if `a ≠ b` then `a³ + a ≠ b³ + b`.
Formalized here for real numbers as injectivity of `x ↦ x³ + x`.

Source: https://math.stackexchange.com/questions/1516745
-/

namespace OMA.S_mse_1516745

theorem main : Function.Injective (fun x : ℝ => x ^ 3 + x) := by
  sorry

end OMA.S_mse_1516745
