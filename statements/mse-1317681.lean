import Mathlib

/-!
# b^4 + b + 1 = a^4 has no positive integer solutions

The question asks to prove that there are no positive integers `a` and `b` with `b^4 + b + 1 = a^4`: the left side lies strictly between `b^4` and `(b + 1)^4`.

Source: https://math.stackexchange.com/questions/1317681
-/

namespace OMA.S_mse_1317681

theorem main : ∀ a b : ℕ, 0 < a → 0 < b → b ^ 4 + b + 1 ≠ a ^ 4 := by
  sorry

end OMA.S_mse_1317681
