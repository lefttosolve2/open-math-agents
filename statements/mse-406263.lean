import Mathlib

/-!
# The transpose of a rotation matrix is its inverse

The question: let `A_α` be the rotation matrix by angle `α`. Prove `A_αᵀ = A_α⁻¹`. Here `A_α = [[cos α, −sin α], [sin α, cos α]]`; the product `A_αᵀ A_α` is the identity because `sin² α + cos² α = 1`.

Source: https://math.stackexchange.com/questions/406263
-/

namespace OMA.S_mse_406263

theorem main : ∀ α : ℝ, Matrix.transpose (!![Real.cos α, -Real.sin α; Real.sin α, Real.cos α]) = (!![Real.cos α, -Real.sin α; Real.sin α, Real.cos α])⁻¹ := by
  sorry

end OMA.S_mse_406263
