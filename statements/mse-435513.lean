import Mathlib

/-!
# sin a + sin b = 2 implies sin(a + b) = 0

The question: if `sin a + sin b = 2`, show that `sin(a + b) = 0`. Since both sines are at most `1`, both equal `1`, so both cosines are `0`, and `sin(a + b) = sin a cos b + cos a sin b = 0`.

Source: https://math.stackexchange.com/questions/435513
-/

namespace OMA.S_mse_435513

theorem main : ∀ a b : ℝ, Real.sin a + Real.sin b = 2 → Real.sin (a + b) = 0 := by
  sorry

end OMA.S_mse_435513
