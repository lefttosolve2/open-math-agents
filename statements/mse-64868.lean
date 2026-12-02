import Mathlib

/-!
# a² + b² + c² ≥ ab + bc + ca

The question asks how to prove `a² + b² + c² ≥ ab + bc + ca`.
Formalized here for real numbers.

Source: https://math.stackexchange.com/questions/64868
-/

namespace OMA.S_mse_64868

theorem main : ∀ a b c : ℝ, a ^ 2 + b ^ 2 + c ^ 2 ≥ a * b + b * c + c * a := by
  sorry

end OMA.S_mse_64868
