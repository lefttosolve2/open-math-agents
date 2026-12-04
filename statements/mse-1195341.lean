import Mathlib

/-!
# 2^(4n) + 1 is not prime if 3 divides n

The question asks to prove that `2^{4n} + 1` cannot be a prime if `3 ∣ n` and `n > 0`.
Formalized here for natural `n`.

Source: https://math.stackexchange.com/questions/1195341
-/

namespace OMA.S_mse_1195341

theorem main : ∀ n : ℕ, 0 < n → 3 ∣ n → ¬ (2 ^ (4 * n) + 1).Prime := by
  sorry

end OMA.S_mse_1195341
