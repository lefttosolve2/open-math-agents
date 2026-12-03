import Mathlib

/-!
# |a sin x + b cos x| ≤ sqrt(a² + b²)

The question asks for a proof that `|a sin x + b cos x| ≤ √(a²+b²)`.
Formalized here: for real `a, b, x`.

Source: https://math.stackexchange.com/questions/1834356
-/

namespace OMA.S_mse_1834356

theorem main : ∀ a b x : ℝ, |a * Real.sin x + b * Real.cos x| ≤ Real.sqrt (a ^ 2 + b ^ 2) := by
  sorry

end OMA.S_mse_1834356
