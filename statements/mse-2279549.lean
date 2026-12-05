import Mathlib

/-!
# ∑_{n=1}^{2015} 1/n³ < 5/4

The question: prove `∑_{n=1}^{2015} 1/n³ < 5/4`.

Source: https://math.stackexchange.com/questions/2279549
-/

namespace OMA.S_mse_2279549

theorem main : ∑ n ∈ Finset.Icc (1 : ℕ) 2015, 1 / (n : ℝ) ^ 3 < 5 / 4 := by
  sorry

end OMA.S_mse_2279549
