import Mathlib

/-!
# cot α (1 - cos 2α) = sin 2α

The question asks to simplify `cot α (1 - cos 2α)`; the answer is `sin 2α`.
Formalized here with `cot α = cos α / sin α` for real `α` with `sin α ≠ 0`.

Source: https://math.stackexchange.com/questions/3745241
-/

namespace OMA.S_mse_3745241

theorem main : ∀ α : ℝ, Real.sin α ≠ 0 → Real.cos α / Real.sin α * (1 - Real.cos (2 * α)) = Real.sin (2 * α) := by
  sorry

end OMA.S_mse_3745241
