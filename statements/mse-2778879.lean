import Mathlib

/-!
# (ln n)^(ln n) = n^(ln ln n)

The question asks how to show `(ln n)^(ln n) = n^(ln (ln n))`.
Formalized here: for real `n > 1`, with real powers.

Source: https://math.stackexchange.com/questions/2778879
-/

namespace OMA.S_mse_2778879

theorem main : ∀ n : ℝ, 1 < n → Real.log n ^ Real.log n = n ^ Real.log (Real.log n) := by
  sorry

end OMA.S_mse_2778879
