import Mathlib

/-!
# Σ_{k=1}^n 1/(4k² - 2k) = Σ_{k=n+1}^{2n} 1/k

The question asks to prove `Σ_{k=1}^n 1/(4k² - 2k) = Σ_{k=n+1}^{2n} 1/k`. The right-hand sum is written as `Σ_{k=0}^{n-1} 1/(n + k + 1)`.

Source: https://math.stackexchange.com/questions/1876148
-/

namespace OMA.S_mse_1876148

theorem main : ∀ n : ℕ, ∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / (4 * (k : ℝ) ^ 2 - 2 * k) = ∑ k ∈ Finset.range n, (1 : ℝ) / ((n : ℝ) + k + 1) := by
  sorry

end OMA.S_mse_1876148
