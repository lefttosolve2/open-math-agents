import Mathlib

/-!
# 1/1³ + 1/2³ + ⋯ + 1/n³ < 3/2

The question asks to prove `1/1³ + 1/2³ + 1/3³ + ⋯ + 1/n³ < 3/2`. Stated for every natural `n ≥ 1`.

Source: https://math.stackexchange.com/questions/959773
-/

namespace OMA.S_mse_959773

theorem main : ∀ n : ℕ, 1 ≤ n → ∑ k ∈ Finset.Icc (1 : ℕ) n, 1 / (k : ℝ) ^ 3 < 3 / 2 := by
  sorry

end OMA.S_mse_959773
