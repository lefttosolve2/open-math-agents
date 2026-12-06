import Mathlib

/-!
# If ker(ST) = {0} on a finite-dimensional space, then ker S = {0}

The question: let `V` be finite-dimensional and `S, T : V → V` linear with `ker(ST) = {0}`; prove `ker S = {0}`. Stated over an arbitrary field. `T` is injective, hence surjective since `V` is finite-dimensional; if `Sx = Sy`, write `x = Tx′`, `y = Ty′`, so `STx′ = STy′` and `x′ = y′`.

Source: https://math.stackexchange.com/questions/2353783
-/

namespace OMA.S_mse_2353783

theorem main : ∀ (K V : Type) [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V] (S T : Module.End K V), LinearMap.ker (S * T) = ⊥ → LinearMap.ker S = ⊥ := by
  sorry

end OMA.S_mse_2353783
