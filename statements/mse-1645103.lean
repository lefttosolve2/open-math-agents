import Mathlib

/-!
# The inverse of a bijective linear map is linear

The question asks for a proof that the inverse of a bijective linear map is a linear map.
Formalized here: for a bijective linear map `f : V → W` of vector spaces over a field there is a linear map
`g : W → V` with `g ∘ f = id` and `f ∘ g = id`.

Source: https://math.stackexchange.com/questions/1645103
-/

namespace OMA.S_mse_1645103

theorem main : ∀ (K V W : Type) [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    (f : V →ₗ[K] W), Function.Bijective f →
    ∃ g : W →ₗ[K] V, g.comp f = LinearMap.id ∧ f.comp g = LinearMap.id := by
  sorry

end OMA.S_mse_1645103
