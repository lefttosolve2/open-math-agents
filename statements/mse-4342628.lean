import Mathlib

/-!
# 252 divides (a^6 + b^6 - 1)(a^6 + b^6 - 2) for coprime integers a, b

The question asks to prove that `(a^6 + b^6 - 1)(a^6 + b^6 - 2)` is divisible by `252` whenever `a` and `b` are coprime integers.

Source: https://math.stackexchange.com/questions/4342628
-/

namespace OMA.S_mse_4342628

theorem main : ∀ a b : ℤ, IsCoprime a b → (252 : ℤ) ∣ (a ^ 6 + b ^ 6 - 1) * (a ^ 6 + b ^ 6 - 2) := by
  sorry

end OMA.S_mse_4342628
