import Mathlib

/-!
# Every absolute value on a finite field is trivial

The question: show that on a finite field the only absolute value is the trivial one (`|x| = 1` for `x ≠ 0`). Absolute values are Mathlib `AbsoluteValue F ℝ`. With `q = |F|`, `x^{q−1} = 1` for `x ≠ 0`, so `|x|^{q−1} = 1` with `q − 1 ≥ 1` and `|x| ≥ 0`, giving `|x| = 1`.

Source: https://math.stackexchange.com/questions/2410561
-/

namespace OMA.S_mse_2410561

theorem main : ∀ (F : Type) [Field F] [Fintype F] (abv : AbsoluteValue F ℝ) (x : F), x ≠ 0 → abv x = 1 := by
  sorry

end OMA.S_mse_2410561
