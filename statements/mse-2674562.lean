import Mathlib

/-!
# a^(log_b c) = c^(log_b a)

The question asks for a proof of `a^(log_b c) = c^(log_b a)`.
Formalized here: for positive reals `a, c`, with `Real.logb` and real powers.

Source: https://math.stackexchange.com/questions/2674562
-/

namespace OMA.S_mse_2674562

theorem main : ∀ a b c : ℝ, 0 < a → 0 < c → a ^ Real.logb b c = c ^ Real.logb b a := by
  sorry

end OMA.S_mse_2674562
