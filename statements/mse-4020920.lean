import Mathlib

/-!
# If r, s are distinct positive roots of x^3 - cx + d then r + s is a root of x^3 - cx - d

The question asks to show that if `r` and `s` are positive roots of `x³ - cx + d = 0`, then `r + s` is a root of `x³ - cx - d = 0`; its own derivation uses `r ≠ s`.
Formalized here for real `c, d` and distinct positive roots `r ≠ s` (for `r = s` the claim fails, e.g. `c = 2, d = 1, r = s = 1`).

Source: https://math.stackexchange.com/questions/4020920
-/

namespace OMA.S_mse_4020920

theorem main : ∀ c d r s : ℝ, 0 < r → 0 < s → r ≠ s → r ^ 3 - c * r + d = 0 → s ^ 3 - c * s + d = 0 → (r + s) ^ 3 - c * (r + s) - d = 0 := by
  sorry

end OMA.S_mse_4020920
