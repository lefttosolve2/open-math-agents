import Mathlib

/-!
# If 2n+1 and 3n+1 are squares then 8 divides n

The question asks for a proof that if `2n+1` and `3n+1` are both perfect squares then `n` is
divisible by `8`.
Formalized here: that statement for natural numbers.

Source: https://math.stackexchange.com/questions/1526979
-/

namespace OMA.S_mse_1526979

theorem main : ∀ n a b : ℕ, 2 * n + 1 = a ^ 2 → 3 * n + 1 = b ^ 2 → 8 ∣ n := by
  sorry

end OMA.S_mse_1526979
