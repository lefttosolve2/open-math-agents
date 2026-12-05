import Mathlib

/-!
# A quadratic has at most 2 roots

The question asks why a quadratic equation can have only 2 roots.
Formalized here: `a x² + b x + c` has at most 2 roots (counted with multiplicity) over the reals.

Source: https://math.stackexchange.com/questions/2049871
-/

namespace OMA.S_mse_2049871

theorem main : ∀ a b c : ℝ, (Polynomial.C a * Polynomial.X ^ 2 + Polynomial.C b * Polynomial.X + Polynomial.C c).roots.card ≤ 2 := by
  sorry

end OMA.S_mse_2049871
