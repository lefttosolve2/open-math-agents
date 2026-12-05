import Mathlib

/-!
# lim (n^(1/n) - 1)^n = 0

The question: evaluate `lim_{n→∞} (n^{1/n} - 1)^n`. Answer: `0`. Formalized over natural `n` with the real power `n^(1/n)`.

Source: https://math.stackexchange.com/questions/576009
-/

namespace OMA.S_mse_576009

theorem main : Filter.Tendsto (fun n : ℕ => ((n : ℝ) ^ (1 / (n : ℝ)) - 1) ^ n) Filter.atTop (nhds 0) := by
  sorry

end OMA.S_mse_576009
