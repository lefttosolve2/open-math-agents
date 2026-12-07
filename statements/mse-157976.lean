import Mathlib

/-!
# 1/3 = 0.333…

The question: give a rigorous proof that `1/3 = 0.333…`. The decimal `0.333…` is the series `∑_{i≥1} 3·10^{−i}`, written over `i = 0, 1, …` as `3·(1/10)^{i+1}`. The geometric series gives `∑_{i≥0} (1/10)^{i+1} = (1/10)/(1 − 1/10) = 1/9`.

Source: https://math.stackexchange.com/questions/157976
-/

namespace OMA.S_mse_157976

theorem main : ∑' i : ℕ, (3 : ℝ) * (1 / 10) ^ (i + 1) = 1 / 3 := by
  sorry

end OMA.S_mse_157976
