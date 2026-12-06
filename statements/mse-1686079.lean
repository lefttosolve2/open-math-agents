import Mathlib

/-!
# x^{ln ln x} = (ln x)^{ln x}

The question: show that `n^{ln(ln n)} = ln(n)^{ln n}`. Stated for real `x > 1`, where `ln x > 0` and both powers are defined. Both sides equal `e^{ln x · ln(ln x)}`.

Source: https://math.stackexchange.com/questions/1686079
-/

namespace OMA.S_mse_1686079

theorem main : ∀ x : ℝ, 1 < x → x ^ Real.log (Real.log x) = Real.log x ^ Real.log x := by
  sorry

end OMA.S_mse_1686079
