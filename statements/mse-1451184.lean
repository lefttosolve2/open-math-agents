import Mathlib

/-!
# Increasing geometric progression with a_1 + ⋯ + a_5 = 93 and a_2 + a_4 = 30

The question asks for the terms of an increasing geometric progression with `a_1 + a_2 + a_3 + a_4 + a_5 = 93` and `a_2 + a_4 = 30`.
Formalized here with `a_k = a q^(k-1)` over `ℝ` and "increasing" as `a_1 < a_2 < ⋯ < a_5`: then `a = 3` and `q = 2`, i.e. the terms are `3, 6, 12, 24, 48`.

Source: https://math.stackexchange.com/questions/1451184
-/

namespace OMA.S_mse_1451184

theorem main : ∀ a q : ℝ, a < a * q → a * q < a * q ^ 2 → a * q ^ 2 < a * q ^ 3 → a * q ^ 3 < a * q ^ 4 → a + a * q + a * q ^ 2 + a * q ^ 3 + a * q ^ 4 = 93 → a * q + a * q ^ 3 = 30 → a = 3 ∧ q = 2 := by
  sorry

end OMA.S_mse_1451184
