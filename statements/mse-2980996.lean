import Mathlib

/-!
# 10^n = 3m + 1

The question asks: to show by induction that `10^n = 3m + 1` for some `m`.
Formalized here as the statement below.

Source: https://math.stackexchange.com/questions/2980996
-/

namespace OMA.S_mse_2980996

theorem main : ∀ n : ℕ, ∃ m : ℕ, 10 ^ n = 3 * m + 1 := by
  sorry

end OMA.S_mse_2980996
