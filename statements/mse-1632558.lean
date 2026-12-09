import Mathlib

/-!
# ((n + 1)/(n − 2))^√n → 1

The question: find `lim_{n→∞} ((n + 1)/(n − 2))^√n`. The limit is `1`. For `n ≥ 4` the base `b = (n + 1)/(n − 2)` is `≥ 1`, and `log b ≤ b − 1 = 3/(n − 2) ≤ 6/n`, so `1 ≤ b^√n ≤ exp(6/√n) → 1`. The power is the real power `rpow`.

Source: https://math.stackexchange.com/questions/1632558
-/

namespace OMA.S_mse_1632558

theorem main : Filter.Tendsto (fun n : ℕ => (((n : ℝ) + 1) / ((n : ℝ) - 2)) ^ Real.sqrt n) Filter.atTop (nhds 1) := by
  sorry

end OMA.S_mse_1632558
