import Mathlib

/-!
# The adjoint of the adjoint is the map itself

The question asks for a proof that `(f*)* = f` for a linear map `f` between finite-dimensional
inner product spaces.
Formalized here: that identity over the reals.

Source: https://math.stackexchange.com/questions/465090
-/

namespace OMA.S_mse_465090

theorem main : ∀ (E F : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] (f : E →ₗ[ℝ] F),
    LinearMap.adjoint (LinearMap.adjoint f) = f := by
  sorry

end OMA.S_mse_465090
