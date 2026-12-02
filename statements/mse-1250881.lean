import Mathlib

/-!
# The inverse hyperbolic sine as a logarithm

The question asks for a proof that `sinh⁻¹(x) = ln(x + √(x² + 1))`.
Formalized here: if `sinh y = x` for real `x, y`, then `y = log (x + √(x² + 1))`.

Source: https://math.stackexchange.com/questions/1250881
-/

namespace OMA.S_mse_1250881

theorem main : ∀ x y : ℝ, Real.sinh y = x → y = Real.log (x + √(x ^ 2 + 1)) := by
  sorry

end OMA.S_mse_1250881
