import Mathlib

/-!
# 1/1! + 1/2! + ⋯ + 1/n! < 5/2 − 1/n

The question asks to prove `1/1! + 1/2! + 1/3! + ⋯ + 1/n! < 5/2 − 1/n` for all `n ∈ ℕ*`.
Formalized here for natural `n ≥ 1`, with the sum computed in `ℝ`.

Source: https://math.stackexchange.com/questions/2531560
-/

namespace OMA.S_mse_2531560

theorem main : ∀ n : ℕ, 1 ≤ n → ∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / (k.factorial : ℝ) < 5 / 2 - 1 / (n : ℝ) := by
  sorry

end OMA.S_mse_2531560
