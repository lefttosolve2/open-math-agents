import Mathlib

/-!
# If A is self-adjoint and A²x = 0, then Ax = 0

The question: `X` is a finite-dimensional inner product space and `A : X → X` is linear and self-adjoint; if `A²x = 0`, show `Ax = 0`. Stated over `ℝ` or `ℂ` (`RCLike`) with `A` symmetric. `⟨Ax, Ax⟩ = ⟨A²x, x⟩ = 0`.

Source: https://math.stackexchange.com/questions/1833998
-/

namespace OMA.S_mse_1833998

theorem main : ∀ (𝕜 E : Type) [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E] (A : E →ₗ[𝕜] E), A.IsSymmetric → ∀ x : E, A (A x) = 0 → A x = 0 := by
  sorry

end OMA.S_mse_1833998
