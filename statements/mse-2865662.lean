import Mathlib

/-!
# ℤ³ is not a subspace of ℝ³

The question: show that `S = {(x, y, z) : x, y, z ∈ ℤ}` is not a subspace of `ℝ³`. No real subspace has exactly these points: `(1, 1, 1) ∈ S`, so `(1/2)(1, 1, 1)` would be in it, but `1/2` is not an integer.

Source: https://math.stackexchange.com/questions/2865662
-/

namespace OMA.S_mse_2865662

theorem main : ¬ ∃ S : Submodule ℝ (Fin 3 → ℝ), (S : Set (Fin 3 → ℝ)) = {v | ∀ i, ∃ z : ℤ, v i = (z : ℝ)} := by
  sorry

end OMA.S_mse_2865662
