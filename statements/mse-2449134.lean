import Mathlib

/-!
# Σ_{k=1}^{n} k/(k⁴ + 1/4) = 1 − 1/(2n² + 2n + 1)

The question: evaluate `Sₙ = Σ_{k=1}^{n} k/(k⁴ + 1/4)` (the problem gives `S₁₀ = 220/221`). The closed form is `Sₙ = 1 − 1/(2n² + 2n + 1)` for every natural `n` (the empty sum at `n = 0` is `0`). It telescopes: `k⁴ + 1/4 = (k² − k + 1/2)(k² + k + 1/2)`, so `k/(k⁴ + 1/4) = 1/(2k² − 2k + 1) − 1/(2k² + 2k + 1)`.

Source: https://math.stackexchange.com/questions/2449134
-/

namespace OMA.S_mse_2449134

theorem main : ∀ n : ℕ, ∑ k ∈ Finset.Icc 1 n, (k : ℝ) / ((k : ℝ) ^ 4 + 1 / 4) = 1 - 1 / (2 * (n : ℝ) ^ 2 + 2 * n + 1) := by
  sorry

end OMA.S_mse_2449134
