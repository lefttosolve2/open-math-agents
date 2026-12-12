import Mathlib

/-!
# (7n + 1) 6^n + (-1)^(n+1) is divisible by 49

The question asks to prove by induction that `(7n + 1) 6^n + (-1)^(n+1)` is divisible by `49` for positive integers `n`.
Formalized here for every natural number `n` (the case `n = 0` also holds).

Source: https://math.stackexchange.com/questions/4791761
-/

namespace OMA.S_mse_4791761

theorem main : ∀ n : ℕ, (49 : ℤ) ∣ (7 * (n : ℤ) + 1) * 6 ^ n + (-1) ^ (n + 1) := by
  sorry

end OMA.S_mse_4791761
