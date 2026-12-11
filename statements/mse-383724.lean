import Mathlib

/-!
# sin(nx) + sin((n+2)x) = 2 cos x sin((n+1)x)

The question: prove that `sin(nx) + sin((n+2)x) = 2 cos(x) sin((n+1)x)`. Formalized for all real `n` and `x` (the question has integer `n`).

Source: https://math.stackexchange.com/questions/383724
-/

namespace OMA.S_mse_383724

theorem main : ∀ n x : ℝ, Real.sin (n * x) + Real.sin ((n + 2) * x) = 2 * Real.cos x * Real.sin ((n + 1) * x) := by
  sorry

end OMA.S_mse_383724
