import Mathlib

/-!
# (e^(2n) − 1)^(1/n) → e²

The question: evaluate `lim_{n→∞} (e^(2n) − 1)^(1/n)`. The limit is `e²`: for `n ≥ 1`, `e^(2n)/2 ≤ e^(2n) − 1 ≤ e^(2n)`, so `e²·(1/2)^(1/n) ≤ (e^(2n) − 1)^(1/n) ≤ e²`, and `(1/2)^(1/n) → 1`. The power is the real power `rpow`, and `n` is a natural number.

Source: https://math.stackexchange.com/questions/1280532
-/

namespace OMA.S_mse_1280532

theorem main : Filter.Tendsto (fun n : ℕ => (Real.exp (2 * n) - 1) ^ (1 / (n : ℝ))) Filter.atTop (nhds (Real.exp 2)) := by
  sorry

end OMA.S_mse_1280532
