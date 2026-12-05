import Mathlib

/-!
# dim L(V, W) = dim V * dim W

The question asks to show that the space `L(V, W)` of linear maps has dimension `dim V · dim W`.
Formalized here: for finite-dimensional vector spaces `V, W` over a field `K`, `finrank K (V →ₗ[K] W) = finrank K V * finrank K W`.

Source: https://math.stackexchange.com/questions/2215789
-/

namespace OMA.S_mse_2215789

theorem main : ∀ (K V W : Type) [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W] [Module.Finite K V] [Module.Finite K W], Module.finrank K (V →ₗ[K] W) = Module.finrank K V * Module.finrank K W := by
  sorry

end OMA.S_mse_2215789
