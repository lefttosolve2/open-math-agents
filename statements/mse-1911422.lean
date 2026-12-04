import Mathlib

/-!
# If a, b are positive integers and ab divides a^2 + b^2, then a = b

The question asks to prove: if `a, b` are positive integers and `ab ∣ a^2 + b^2`, then `a = b`.

Source: https://math.stackexchange.com/questions/1911422
-/

namespace OMA.S_mse_1911422

theorem main : ∀ a b : ℕ, 0 < a → 0 < b → a * b ∣ a ^ 2 + b ^ 2 → a = b := by
  sorry

end OMA.S_mse_1911422
