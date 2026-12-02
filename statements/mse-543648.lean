import Mathlib

/-!
# |sin x| ≤ |x| on [-1, 0]

The question asks how to show `|sin x| ≤ |x|` on `[-1, 0]`.
Formalized here: for real `x` with `-1 ≤ x ≤ 0`.

Source: https://math.stackexchange.com/questions/543648
-/

namespace OMA.S_mse_543648

theorem main : ∀ x : ℝ, -1 ≤ x → x ≤ 0 → |Real.sin x| ≤ |x| := by
  sorry

end OMA.S_mse_543648
