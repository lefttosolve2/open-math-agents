import Mathlib

/-!
# If the sum of a_k^2 converges then the sum of a_k/k converges

The question asks to show that if `∑ a_k^2` converges then `∑ a_k / k` converges (by comparison rather than Cauchy-Schwarz).
Formalized here as summability over `ℝ` (absolute convergence, which implies convergence) for `k ≥ 0`; the `k = 0` term `a_0 / 0` is `0` in Lean and one extra term does not change convergence.

Source: https://math.stackexchange.com/questions/3076989
-/

namespace OMA.S_mse_3076989

theorem main : ∀ a : ℕ → ℝ, Summable (fun k => a k ^ 2) → Summable (fun k : ℕ => a k / k) := by
  sorry

end OMA.S_mse_3076989
