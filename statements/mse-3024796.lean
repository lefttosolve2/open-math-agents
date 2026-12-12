import Mathlib

/-!
# T^2 = I and -1 not an eigenvalue imply T = I

The question asks how to prove that a linear map `T` with `T^2 = I` for which `-1` is not an eigenvalue equals the identity.
Formalized here: for a linear map `T` on a vector space over a field with `T * T = 1` and no nonzero `v` with `T v = -v`, `T = 1`.

Source: https://math.stackexchange.com/questions/3024796
-/

namespace OMA.S_mse_3024796

theorem main : ∀ (K V : Type) [Field K] [AddCommGroup V] [Module K V] (T : V →ₗ[K] V), T * T = 1 → (∀ v : V, T v = -v → v = 0) → T = 1 := by
  sorry

end OMA.S_mse_3024796
