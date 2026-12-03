import Mathlib

/-!
# R x R is not ring isomorphic to the complex numbers

The question asks for a proof that `ℝ ⊕ ℝ` is not ring isomorphic to `ℂ`.
Formalized here: there is no ring isomorphism between `ℝ × ℝ` and `ℂ`.

Source: https://math.stackexchange.com/questions/86271
-/

namespace OMA.S_mse_86271

theorem main : ¬ Nonempty (ℝ × ℝ ≃+* ℂ) := by
  sorry

end OMA.S_mse_86271
