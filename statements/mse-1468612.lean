import Mathlib

/-!
# arcsin x + arccos x = π/2

The question asks for a formula relating `arcsin x` and `arccos x`.
Formalized here: `arcsin x + arccos x = π/2` for every real `x`.

Source: https://math.stackexchange.com/questions/1468612
-/

namespace OMA.S_mse_1468612

theorem main : ∀ x : ℝ, Real.arcsin x + Real.arccos x = Real.pi / 2 := by
  sorry

end OMA.S_mse_1468612
