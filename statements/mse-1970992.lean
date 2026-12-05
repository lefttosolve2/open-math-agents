import Mathlib

/-!
# If a/b < c/d < e/f and af − be = −1 then d ≥ b + f

The question asks: for natural numbers with `a/b < c/d < e/f` and `af − be = −1`, show that `d ≥ b + f`.
Formalized here with `b, d, f > 0` (so the fractions are defined), the fractions compared in `ℚ`, and `af − be` computed in `ℤ`.

Source: https://math.stackexchange.com/questions/1970992
-/

namespace OMA.S_mse_1970992

theorem main : ∀ a b c d e f : ℕ, 0 < b → 0 < d → 0 < f → (a : ℚ) / b < c / d → (c : ℚ) / d < e / f → (a : ℤ) * f - b * e = -1 → b + f ≤ d := by
  sorry

end OMA.S_mse_1970992
