import Mathlib

/-!
# For 0 < p < q < r, p/q + q/r + r/p > q/p + r/q + p/r

The question: if `0 < p < q < r` are reals, then `p/q + q/r + r/p > q/p + r/q + p/r`. The difference of the two sides is `(q − p)(r − q)(r − p)/(pqr) > 0`.

Source: https://math.stackexchange.com/questions/2923057
-/

namespace OMA.S_mse_2923057

theorem main : ∀ p q r : ℝ, 0 < p → p < q → q < r → q / p + r / q + p / r < p / q + q / r + r / p := by
  sorry

end OMA.S_mse_2923057
