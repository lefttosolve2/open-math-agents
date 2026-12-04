import Mathlib

/-!
# (1/2)(3/4)...((2n-1)/(2n)) < 1/sqrt(2n+1)

The question asks to prove `(1/2)·(3/4)·(5/6)⋯((2n-1)/(2n)) < 1/(2n+1)^{0.5}`.
Formalized here for natural `n ≥ 1`, with the product over `k = 1, …, n` in the reals.

Source: https://math.stackexchange.com/questions/1940425
-/

namespace OMA.S_mse_1940425

theorem main : ∀ n : ℕ, 1 ≤ n → ∏ k ∈ Finset.Icc 1 n, ((2 * (k : ℝ) - 1) / (2 * (k : ℝ))) < 1 / √(2 * (n : ℝ) + 1) := by
  sorry

end OMA.S_mse_1940425
