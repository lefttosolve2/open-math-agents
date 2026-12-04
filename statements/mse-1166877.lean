import Mathlib

/-!
# 17 does not divide 5n^2 + 15 for any integer n

The question asks to prove that `17` does not divide `5n^2 + 15` for any integer `n`.

Source: https://math.stackexchange.com/questions/1166877
-/

namespace OMA.S_mse_1166877

theorem main : ∀ n : ℤ, ¬ (17 : ℤ) ∣ 5 * n ^ 2 + 15 := by
  sorry

end OMA.S_mse_1166877
