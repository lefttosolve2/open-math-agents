import Mathlib

/-!
# Changing coordinates from [-1, 1] to [0, 1]

The question asks for a change of coordinates taking the codomain `[-1, 1]` to `[0, 1]`.
Formalized here: `x ↦ (x + 1)/2` is a bijection from `[-1, 1]` onto `[0, 1]`.

Source: https://math.stackexchange.com/questions/135461
-/

namespace OMA.S_mse_135461

theorem main : Set.BijOn (fun x : ℝ => (x + 1) / 2) (Set.Icc (-1) 1) (Set.Icc 0 1) := by
  sorry

end OMA.S_mse_135461
