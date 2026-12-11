import Mathlib

/-!
# Remainders 1 or 4 mod 5 are closed under multiplication

Part (a) of the question asks to show that if `a, b ∈ ℕ` have remainders in `{1, 4}` after division by `5`, then so does their product.

Source: https://math.stackexchange.com/questions/1919445
-/

namespace OMA.S_mse_1919445

theorem main : ∀ a b : ℕ, (a % 5 = 1 ∨ a % 5 = 4) → (b % 5 = 1 ∨ b % 5 = 4) → (a * b % 5 = 1 ∨ a * b % 5 = 4) := by
  sorry

end OMA.S_mse_1919445
