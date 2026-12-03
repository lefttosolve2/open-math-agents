import Mathlib

/-!
# a < b iff a^r < b^r for positive rational r

The question asks for a proof that for positive reals `a, b` and positive rational `r`, `a < b` iff `a^r < b^r`.
Formalized here: that equivalence, with real powers `a ^ (r : ℝ)`.

Source: https://math.stackexchange.com/questions/2956105
-/

namespace OMA.S_mse_2956105

theorem main : ∀ a b : ℝ, 0 < a → 0 < b → ∀ r : ℚ, 0 < r → (a < b ↔ a ^ (r : ℝ) < b ^ (r : ℝ)) := by
  sorry

end OMA.S_mse_2956105
