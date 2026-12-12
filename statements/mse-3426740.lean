import Mathlib

/-!
# a + b + c ≤ a³/(bc) + b³/(ac) + c³/(ab)

The question asks for a proof that `a + b + c ≤ a³/(bc) + b³/(ac) + c³/(ab)`.
Formalized here: for positive reals `a, b, c`.

Source: https://math.stackexchange.com/questions/3426740
-/

namespace OMA.S_mse_3426740

theorem main : ∀ a b c : ℝ, 0 < a → 0 < b → 0 < c → a + b + c ≤ a ^ 3 / (b * c) + b ^ 3 / (a * c) + c ^ 3 / (a * b) := by
  sorry

end OMA.S_mse_3426740
