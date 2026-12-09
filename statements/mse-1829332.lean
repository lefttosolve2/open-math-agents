import Mathlib

/-!
# If f ∘ f = −id on a finite-dimensional real space, its dimension is even

The question: `f : V → V` is linear with `f(f(v)) = −v`; prove that if `V` is a finite-dimensional real vector space, `dim V` is even. `det(f)² = det(f ∘ f) = det(−id) = (−1)^{dim V}`, and a real square is not `−1`.

Source: https://math.stackexchange.com/questions/1829332
-/

namespace OMA.S_mse_1829332

theorem main : ∀ (V : Type) [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V] (f : V →ₗ[ℝ] V), (∀ v, f (f v) = -v) → Even (Module.finrank ℝ V) := by
  sorry

end OMA.S_mse_1829332
