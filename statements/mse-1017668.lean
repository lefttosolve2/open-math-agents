import Mathlib

/-!
# cos(nx) = 2 cos((n-1)x) cos x - cos((n-2)x)

The question asks for a proof of `cos(nx) = 2 cos((n-1)x) cos(x) - cos((n-2)x)`.
Formalized here: with `n` shifted to `n + 2`, `cos((n+2)x) = 2 cos((n+1)x) cos x - cos(nx)` for natural `n` and real `x`.

Source: https://math.stackexchange.com/questions/1017668
-/

namespace OMA.S_mse_1017668

theorem main : ∀ (n : ℕ) (x : ℝ), Real.cos (((n : ℝ) + 2) * x) = 2 * Real.cos (((n : ℝ) + 1) * x) * Real.cos x - Real.cos ((n : ℝ) * x) := by
  sorry

end OMA.S_mse_1017668
