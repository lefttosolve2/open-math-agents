import Mathlib

/-!
# 8 divides 3^(2n) − 1

The question asks: to prove by induction that `8 ∣ 3^(2n) − 1`.
Formalized here as the statement below.

Source: https://math.stackexchange.com/questions/734642
-/

namespace OMA.S_mse_734642

theorem main : ∀ n : ℕ, 8 ∣ 3 ^ (2 * n) - 1 := by
  sorry

end OMA.S_mse_734642
