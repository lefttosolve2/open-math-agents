import Mathlib

/-!
# 5 divides 3^(2n+1) + 2^(2n+1)

The question asks for a proof that `5` is a factor of `3^(2n+1) + 2^(2n+1)`.
Formalized here: that divisibility for every natural number `n`.

Source: https://math.stackexchange.com/questions/461037
-/

namespace OMA.S_mse_461037

theorem main : ∀ n : ℕ, 5 ∣ 3 ^ (2 * n + 1) + 2 ^ (2 * n + 1) := by
  sorry

end OMA.S_mse_461037
