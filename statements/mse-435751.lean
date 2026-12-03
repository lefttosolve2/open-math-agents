import Mathlib

/-!
# a^b · a^c = a^(b+c) for real exponents and a > 1

The question asks to prove the exponent law `a^b · a^c = a^(b+c)` for real `a > 1` and real `b, c`.
Formalized here with real powers.

Source: https://math.stackexchange.com/questions/435751
-/

namespace OMA.S_mse_435751

theorem main : ∀ a b c : ℝ, 1 < a → a ^ b * a ^ c = a ^ (b + c) := by
  sorry

end OMA.S_mse_435751
