import Mathlib

/-!
# If f² = 0 and dim E = 2 rank f, then im f = ker f

The question: let `f` be a linear map from `E` to `E`, with `E` of finite dimension `n`; prove that if `f² = 0` and `n = 2 rank f`, then `im f = ker f`. `f² = 0` gives `im f ⊆ ker f`, and rank–nullity gives `dim ker f = n − rank f = rank f = dim im f`, so the two subspaces are equal.

Source: https://math.stackexchange.com/questions/2833753
-/

namespace OMA.S_mse_2833753

theorem main : ∀ (K V : Type) [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V] (f : V →ₗ[K] V), f ∘ₗ f = 0 → Module.finrank K V = 2 * Module.finrank K (LinearMap.range f) → LinearMap.range f = LinearMap.ker f := by
  sorry

end OMA.S_mse_2833753
