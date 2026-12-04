import Mathlib

/-!
# (n-1)! > 2^n for all n >= 6

The question asks to prove by induction that `(n-1)! > 2^n` for all `n ≥ 6`.
Formalized here for natural `n ≥ 6`.

Source: https://math.stackexchange.com/questions/2185171
-/

namespace OMA.S_mse_2185171

theorem main : ∀ n : ℕ, 6 ≤ n → 2 ^ n < (n - 1).factorial := by
  sorry

end OMA.S_mse_2185171
