import Mathlib

/-!
# sin^2 x - sin^2 y = cos^2 y - cos^2 x

The question asks how to verify the identity `sin^2 x - sin^2 y = cos^2 y - cos^2 x`.
Formalized here: the identity for all real `x` and `y`.

Source: https://math.stackexchange.com/questions/596864
-/

namespace OMA.S_mse_596864

theorem main : ∀ x y : ℝ, Real.sin x ^ 2 - Real.sin y ^ 2 = Real.cos y ^ 2 - Real.cos x ^ 2 := by
  sorry

end OMA.S_mse_596864
