import Mathlib

/-!
# |tx + sy|^p ≤ t|x|^p + (1-t)|y|^p for p ≥ 1

The question asks for a proof that for real `x, y`, `p ≥ 1`, `t ∈ [0,1]` and `s = 1 - t`, `|tx + sy|^p ≤ t|x|^p + (1-t)|y|^p`.
Formalized here: the inequality with `s` replaced by `1 - t` and real powers.

Source: https://math.stackexchange.com/questions/296152
-/

namespace OMA.S_mse_296152

theorem main : ∀ x y p t : ℝ, 1 ≤ p → 0 ≤ t → t ≤ 1 → |t * x + (1 - t) * y| ^ p ≤ t * |x| ^ p + (1 - t) * |y| ^ p := by
  sorry

end OMA.S_mse_296152
