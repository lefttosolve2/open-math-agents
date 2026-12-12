import Mathlib

/-!
# dim(U₁ ∩ U₂ ∩ U₃) ≥ dim U₁ + dim U₂ + dim U₃ − 2n

The question: `U₁, U₂, U₃` are subspaces of an `n`-dimensional vector space `V`; prove `dim(U₁ ∩ U₂ ∩ U₃) ≥ dim U₁ + dim U₂ + dim U₃ − 2n`. Any field; dimensions are compared in `ℤ`. Apply `dim(S + T) + dim(S ∩ T) = dim S + dim T` to `U₁, U₂` and then to `U₁ ∩ U₂, U₃`, with `dim(S + T) ≤ n`.

Source: https://math.stackexchange.com/questions/4330168
-/

namespace OMA.S_mse_4330168

theorem main : ∀ (K V : Type) [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V] (U₁ U₂ U₃ : Submodule K V), (Module.finrank K U₁ : ℤ) + Module.finrank K U₂ + Module.finrank K U₃ - 2 * Module.finrank K V ≤ Module.finrank K ↥(U₁ ⊓ U₂ ⊓ U₃) := by
  sorry

end OMA.S_mse_4330168
