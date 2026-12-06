import Mathlib

/-!
# If T³ = 0, then I − T is invertible with inverse I + T + T²

The question: for a linear map `T : V → V` on a finite-dimensional space with `T³ = 0` (and some `v` with `T²v ≠ 0`), prove `I − T` is an isomorphism and find `(I − T)⁻¹`. The extra hypothesis `T²v ≠ 0` is not needed and is dropped; the field is arbitrary. The inverse is `I + T + T²`, since `(I − T)(I + T + T²) = (I + T + T²)(I − T) = I − T³ = I`.

Source: https://math.stackexchange.com/questions/2329900
-/

namespace OMA.S_mse_2329900

theorem main : ∀ (K V : Type) [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V] (T : Module.End K V), T ^ 3 = 0 → IsUnit (1 - T) ∧ (1 - T) * (1 + T + T ^ 2) = 1 ∧ (1 + T + T ^ 2) * (1 - T) = 1 := by
  sorry

end OMA.S_mse_2329900
