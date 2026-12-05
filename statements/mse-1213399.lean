import Mathlib

/-!
# 24 divides 5^(2n) + 12n^2 - 36n - 1

The question asks to prove by induction that `24 ∣ 5^(2n) + 12n^2 - 36n - 1`. Formalized for every natural `n`, with the expression computed in `ℤ` so that the subtraction is ordinary subtraction.

Source: https://math.stackexchange.com/questions/1213399
-/

namespace OMA.S_mse_1213399

theorem main : ∀ n : ℕ, (24 : ℤ) ∣ 5 ^ (2 * n) + 12 * (n : ℤ) ^ 2 - 36 * n - 1 := by
  sorry

end OMA.S_mse_1213399
