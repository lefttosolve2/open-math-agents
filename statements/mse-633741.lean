import Mathlib

/-!
# a^b * a^c = a^(b+c)

The question asks why `a^b · a^c = a^(b+c)`.
Formalized here: for a positive real `a` and real exponents `b c`, `a ^ b * a ^ c = a ^ (b + c)` with real powers.

Source: https://math.stackexchange.com/questions/633741
-/

namespace OMA.S_mse_633741

theorem main : ∀ a b c : ℝ, 0 < a → a ^ b * a ^ c = a ^ (b + c) := by
  sorry

end OMA.S_mse_633741
