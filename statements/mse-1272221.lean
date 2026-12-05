import Mathlib

/-!
# If a divides n then a^2 divides (n+1)(n-1) + 1

The question asks to prove that if `a ∣ n` then `a² ∣ (n + 1)(n − 1) + 1`.
Formalized here for integers `a`, `n`.

Source: https://math.stackexchange.com/questions/1272221
-/

namespace OMA.S_mse_1272221

theorem main : ∀ a n : ℤ, a ∣ n → a ^ 2 ∣ (n + 1) * (n - 1) + 1 := by
  sorry

end OMA.S_mse_1272221
