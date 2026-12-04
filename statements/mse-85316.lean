import Mathlib

/-!
# sum_{k=1}^n 1/(k^2 + 3k + 1) <= 13/20

The question asks to prove `∑_{k=1}^n 1/(k^2 + 3k + 1) ≤ 13/20` for every `n ≥ 1`.
Formalized here for natural `n ≥ 1` with real values.

Source: https://math.stackexchange.com/questions/85316
-/

namespace OMA.S_mse_85316

theorem main : ∀ n : ℕ, 1 ≤ n → ∑ k ∈ Finset.Icc 1 n, 1 / ((k : ℝ) ^ 2 + 3 * k + 1) ≤ 13 / 20 := by
  sorry

end OMA.S_mse_85316
