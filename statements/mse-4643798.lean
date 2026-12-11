import Mathlib

/-!
# (x^r)^s = x^(rs) for x > 0

The question asks to prove `(x^r)^s = x^(rs)` for `x > 0` and real `r, s`.
Formalized here with real powers.

Source: https://math.stackexchange.com/questions/4643798
-/

namespace OMA.S_mse_4643798

theorem main : ∀ x r s : ℝ, 0 < x → (x ^ r) ^ s = x ^ (r * s) := by
  sorry

end OMA.S_mse_4643798
