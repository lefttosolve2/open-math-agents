import Mathlib

/-!
# The product of nonzero elements of a field is nonzero

The question asks how to prove from the field axioms that `x ≠ 0` and `y ≠ 0` imply `x·y ≠ 0`.
Formalized here: that statement for any field.

Source: https://math.stackexchange.com/questions/3198059
-/

namespace OMA.S_mse_3198059

theorem main : ∀ (K : Type) [Field K] (x y : K), x ≠ 0 → y ≠ 0 → x * y ≠ 0 := by
  sorry

end OMA.S_mse_3198059
