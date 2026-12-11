import Mathlib

/-!
# n! > (n/e)^n for n > 1

The question asks to prove `n! > (n/e)^n` for `n > 1`.
Formalized here for natural `n > 1`, in the reals.

Source: https://math.stackexchange.com/questions/2094083
-/

namespace OMA.S_mse_2094083

theorem main : ∀ n : ℕ, 1 < n → ((n : ℝ) / Real.exp 1) ^ n < n.factorial := by
  sorry

end OMA.S_mse_2094083
