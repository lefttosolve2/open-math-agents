import Mathlib

/-!
# Of ab, ac, bc for nonzero integers, at least one is positive

The question asks to prove that for every three non-zero integers `a, b, c`, at least one of the three products `ab, ac, bc` is positive.

Source: https://math.stackexchange.com/questions/1527843
-/

namespace OMA.S_mse_1527843

theorem main : ∀ a b c : ℤ, a ≠ 0 → b ≠ 0 → c ≠ 0 → 0 < a * b ∨ 0 < a * c ∨ 0 < b * c := by
  sorry

end OMA.S_mse_1527843
