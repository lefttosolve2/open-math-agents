import Mathlib

/-!
# Sum of 1/n^2 for n = k..l is at most 1/k^2 + 1/k - 1/l

The question asks to show `∑_{n=k}^{l} 1/n^2 ≤ 1/k^2 + 1/k - 1/l`.
Formalized here over `ℝ` for natural `1 ≤ k ≤ l`, with the sum over `Finset.Icc k l`.

Source: https://math.stackexchange.com/questions/2518804
-/

namespace OMA.S_mse_2518804

theorem main : ∀ k l : ℕ, 1 ≤ k → k ≤ l → ∑ n ∈ Finset.Icc k l, (1 : ℝ) / (n : ℝ) ^ 2 ≤ 1 / (k : ℝ) ^ 2 + 1 / (k : ℝ) - 1 / (l : ℝ) := by
  sorry

end OMA.S_mse_2518804
