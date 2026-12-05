import Mathlib

/-!
# If a + b + c divides abc then a + b + c is composite

The question asks: if `a, b, c` are positive integers and `a + b + c ∣ abc`, then `a + b + c` must be composite. Since `a + b + c ≥ 3`, composite here means not prime.

Source: https://math.stackexchange.com/questions/2363330
-/

namespace OMA.S_mse_2363330

theorem main : ∀ a b c : ℕ, 0 < a → 0 < b → 0 < c → (a + b + c) ∣ a * b * c → ¬ (a + b + c).Prime := by
  sorry

end OMA.S_mse_2363330
