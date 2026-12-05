import Mathlib

/-!
# A linear map cannot be onto if its domain has smaller dimension

The question asks for a proof that a linear transformation `T : V → W` of finite-dimensional vector
spaces cannot be onto if `dim V < dim W`.
Formalized here: if `T` is surjective then `dim W ≤ dim V`.

Source: https://math.stackexchange.com/questions/923285
-/

namespace OMA.S_mse_923285

theorem main : ∀ (K V W : Type) [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W] [FiniteDimensional K V]
    (T : V →ₗ[K] W), Function.Surjective T → Module.finrank K W ≤ Module.finrank K V := by
  sorry

end OMA.S_mse_923285
