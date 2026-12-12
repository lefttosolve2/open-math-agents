import Mathlib

/-!
# If a ∣ b and a ∣ c then a ∣ a² + 3b − 2ᵇc

The question asks: if `a ∣ b` and `a ∣ c`, prove `a ∣ a² + 3b − 2ᵇc`.
Formalized here for integers `a`, `c` and a natural number `b` (it is an exponent in `2ᵇ`).

Source: https://math.stackexchange.com/questions/2646405
-/

namespace OMA.S_mse_2646405

theorem main : ∀ (a c : ℤ) (b : ℕ), a ∣ (b : ℤ) → a ∣ c → a ∣ a ^ 2 + 3 * (b : ℤ) - 2 ^ b * c := by
  sorry

end OMA.S_mse_2646405
