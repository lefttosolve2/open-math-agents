import Mathlib

/-!
# 2730 divides n¹³ − n

The question asks to show that `2730 ∣ n¹³ − n` for every natural number `n`.
Formalized here for every integer `n`, which includes the natural numbers.

Source: https://math.stackexchange.com/questions/596074
-/

namespace OMA.S_mse_596074

theorem main : ∀ n : ℤ, (2730 : ℤ) ∣ n ^ 13 - n := by
  sorry

end OMA.S_mse_596074
