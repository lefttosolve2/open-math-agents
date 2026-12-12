import Mathlib

/-!
# ker psi is contained in ker (psi ∘ psi)

The question asks for a proof that `ker ψ ⊆ ker (ψ ∘ ψ)`.
Formalized here: for a linear map `ψ` from a vector space `V` to itself, `LinearMap.ker ψ ≤ LinearMap.ker (ψ.comp ψ)`.

Source: https://math.stackexchange.com/questions/143283
-/

namespace OMA.S_mse_143283

theorem main : ∀ (K V : Type) [Field K] [AddCommGroup V] [Module K V] (ψ : V →ₗ[K] V), LinearMap.ker ψ ≤ LinearMap.ker (ψ.comp ψ) := by
  sorry

end OMA.S_mse_143283
