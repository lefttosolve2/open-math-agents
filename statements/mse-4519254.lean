import Mathlib

/-!
# ∑_{n≥1} (1/n − 1/(n + 2)) = 3/2

The question: show that `∑_{n=1}^{∞} (1/n − 1/(n + 2))` converges and find its sum. Indexed from `0` with `n + 1` in place of `n`. The partial sums telescope to `3/2 − 1/(N + 1) − 1/(N + 2)`, which tend to `3/2`.

Source: https://math.stackexchange.com/questions/4519254
-/

namespace OMA.S_mse_4519254

theorem main : HasSum (fun n : ℕ => 1 / ((n : ℝ) + 1) - 1 / ((n : ℝ) + 3)) (3 / 2) := by
  sorry

end OMA.S_mse_4519254
