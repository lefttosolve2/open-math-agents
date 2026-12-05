import Mathlib

/-!
# Two 3-dimensional subspaces of K⁴ meet in dimension at least 2

The question: show that `dim(U ∩ V) ≥ 2` if `U` and `V` are `3`-dimensional subspaces of `K⁴`. Stated for a field `K` with `K⁴ = Fin 4 → K`. `dim(U + V) + dim(U ∩ V) = dim U + dim V = 6` and `dim(U + V) ≤ 4`.

Source: https://math.stackexchange.com/questions/837218
-/

namespace OMA.S_mse_837218

theorem main : ∀ (K : Type) [Field K] (U V : Submodule K (Fin 4 → K)), Module.finrank K U = 3 → Module.finrank K V = 3 → 2 ≤ Module.finrank K ↥(U ⊓ V) := by
  sorry

end OMA.S_mse_837218
