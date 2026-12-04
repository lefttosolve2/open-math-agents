import Mathlib

/-!
# a^2/3^3 + b^2/4^3 + c^2/5^3 >= (a+b+c)^2/6^3

The question asks to prove `a^2/3^3 + b^2/4^3 + c^2/5^3 ≥ (a+b+c)^2/6^3` for positive reals `a, b, c`.
Formalized here for real `a, b, c > 0`.

Source: https://math.stackexchange.com/questions/2943999
-/

namespace OMA.S_mse_2943999

theorem main : ∀ a b c : ℝ, 0 < a → 0 < b → 0 < c → (a + b + c) ^ 2 / 6 ^ 3 ≤ a ^ 2 / 3 ^ 3 + b ^ 2 / 4 ^ 3 + c ^ 2 / 5 ^ 3 := by
  sorry

end OMA.S_mse_2943999
