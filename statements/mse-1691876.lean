import Mathlib

/-!
# The n with 2^n ∣ n!

The question asks for which natural numbers `n` the power `2^n` divides `n!`. The answer is only `n = 0`, since `ν₂(n!) = n - s₂(n) < n` for `n ≥ 1`.

Source: https://math.stackexchange.com/questions/1691876
-/

namespace OMA.S_mse_1691876

theorem main : ∀ n : ℕ, 2 ^ n ∣ Nat.factorial n ↔ n = 0 := by
  sorry

end OMA.S_mse_1691876
