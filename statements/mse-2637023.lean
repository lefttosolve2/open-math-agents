import Mathlib

/-!
# Two three-dimensional subspaces of ℝ⁴ meet in dimension at least 2

The question asks whether `dim(S ∩ T) ≥ 2` for three-dimensional subspaces `S, T` of `ℝ^4`.
Formalized here: for submodules `S, T` of `Fin 4 → ℝ` of finrank `3`, `2 ≤ finrank (S ⊓ T)`.

Source: https://math.stackexchange.com/questions/2637023
-/

namespace OMA.S_mse_2637023

theorem main : ∀ S T : Submodule ℝ (Fin 4 → ℝ), Module.finrank ℝ S = 3 → Module.finrank ℝ T = 3 → 2 ≤ Module.finrank ℝ (S ⊓ T : Submodule ℝ (Fin 4 → ℝ)) := by
  sorry

end OMA.S_mse_2637023
