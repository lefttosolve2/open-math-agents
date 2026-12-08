import Mathlib

/-!
# Σ_{n ≥ 1} 1/(n(n + 2)(n + 4)) = 11/96

The question: evaluate `Σ_{n=1}^∞ 1/(n(n + 2)(n + 4))`; the expected result is `11/96`. With `h(n) = 1/(n(n + 2))`, the term is `(h(n) − h(n + 2))/4`, so the sum telescopes to `(h(1) + h(2))/4 = (1/3 + 1/8)/4 = 11/96`. The index is shifted to start at `0`.

Source: https://math.stackexchange.com/questions/1433583
-/

namespace OMA.S_mse_1433583

theorem main : HasSum (fun n : ℕ => 1 / (((n : ℝ) + 1) * ((n : ℝ) + 3) * ((n : ℝ) + 5))) (11 / 96) := by
  sorry

end OMA.S_mse_1433583
