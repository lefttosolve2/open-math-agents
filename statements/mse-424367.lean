import Mathlib

/-!
# For triangle sides, 1/2 < (ab + bc + ca)/(a² + b² + c²) ≤ 1

The question asks: if `a, b, c` are sides of a triangle, show that `1/2 < (ab + bc + ca)/(a² + b² + c²) ≤ 1`.
Formalized here for positive reals satisfying the strict triangle inequalities.

Source: https://math.stackexchange.com/questions/424367
-/

namespace OMA.S_mse_424367

theorem main : ∀ a b c : ℝ, 0 < a → 0 < b → 0 < c → a < b + c → b < c + a → c < a + b → 1 / 2 < (a * b + b * c + c * a) / (a ^ 2 + b ^ 2 + c ^ 2) ∧ (a * b + b * c + c * a) / (a ^ 2 + b ^ 2 + c ^ 2) ≤ 1 := by
  sorry

end OMA.S_mse_424367
