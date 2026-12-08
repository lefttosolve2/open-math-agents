import Mathlib

/-!
# Σ_{k ≥ 0} k/2ᵏ = 2

The question: what does `Σ_{k=0}^∞ k/2ᵏ` converge to? It converges to `2`; the statement asserts the series has sum `2` (convergence included). From `Σ k rᵏ = r/(1 − r)²` for `|r| < 1`, at `r = 1/2`.

Source: https://math.stackexchange.com/questions/1325254
-/

namespace OMA.S_mse_1325254

theorem main : HasSum (fun k : ℕ => (k : ℝ) / 2 ^ k) 2 := by
  sorry

end OMA.S_mse_1325254
