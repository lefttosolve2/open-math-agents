import Mathlib

/-!
# |sin(n²)/(n+1)| ≤ 1/2 for every natural n

The question: show the sequence `a_n = sin(n²)/(n+1)` is bounded by `1/2` and `−1/2`. Stated for every natural `n` (including `n = 0`, where `a_0 = 0`). `|sin(n²)| ≤ 1` and `n + 1 ≥ 2` for `n ≥ 1`.

Source: https://math.stackexchange.com/questions/1465179
-/

namespace OMA.S_mse_1465179

theorem main : ∀ n : ℕ, |Real.sin ((n : ℝ) ^ 2) / ((n : ℝ) + 1)| ≤ 1 / 2 := by
  sorry

end OMA.S_mse_1465179
