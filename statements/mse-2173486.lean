import Mathlib

/-!
# No geometric series sums to 1/4

The question asks whether some `r` makes `∑_{k≥0} r^k = 1/4`. The series converges only for `|r| < 1`, where its sum exceeds `1/2`.
Formalized here: no real `r` has `HasSum (fun k => r ^ k) (1/4)`.

Source: https://math.stackexchange.com/questions/2173486
-/

namespace OMA.S_mse_2173486

theorem main : ¬ ∃ r : ℝ, HasSum (fun k : ℕ => r ^ k) (1 / 4) := by
  sorry

end OMA.S_mse_2173486
