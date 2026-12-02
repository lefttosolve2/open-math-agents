import Mathlib

/-!
# 4 divides 5^n + 9^n + 2

The question asks for a proof by induction that `4` divides `5^n + 9^n + 2`.
Formalized here: that divisibility for every natural number `n`.

Source: https://math.stackexchange.com/questions/1570786
-/

namespace OMA.S_mse_1570786

theorem main : ∀ n : ℕ, 4 ∣ 5 ^ n + 9 ^ n + 2 := by
  sorry

end OMA.S_mse_1570786
