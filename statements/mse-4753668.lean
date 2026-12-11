import Mathlib

/-!
# 2^n > n

The question asks for a proof that `2^n > n` and a proof of a second inequality involving `n!`.
Formalized here: `n < 2^n` for every natural number `n`.

Source: https://math.stackexchange.com/questions/4753668
-/

namespace OMA.S_mse_4753668

theorem main : ∀ n : ℕ, n < 2 ^ n := by
  sorry

end OMA.S_mse_4753668
