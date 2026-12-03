import Mathlib

/-!
# 7 divides 2^(3n) − 1

The question asks: to prove by induction that `7 ∣ 2^(3n) − 1`.
Formalized here as the statement below.

Source: https://math.stackexchange.com/questions/584686
-/

namespace OMA.S_mse_584686

theorem main : ∀ n : ℕ, 7 ∣ 2 ^ (3 * n) - 1 := by
  sorry

end OMA.S_mse_584686
