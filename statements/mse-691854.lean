import Mathlib

/-!
# V is isomorphic to U × (V/U)

If `U` is a subspace of a vector space `V`, then `V` is isomorphic to `U × (V / U)`.

Source: https://math.stackexchange.com/questions/691854
-/

namespace OMA.S_mse_691854

theorem main : ∀ (K V : Type) [Field K] [AddCommGroup V] [Module K V] (U : Submodule K V), Nonempty (V ≃ₗ[K] U × (V ⧸ U)) := by
  sorry

end OMA.S_mse_691854
