import Mathlib

/-!
# If the tens digit of n² is odd, its last digit is 6

The question asks: the next to last digit of the square of a natural number is odd; prove that its last digit is `6`.

Source: https://math.stackexchange.com/questions/4431300
-/

namespace OMA.S_mse_4431300

theorem main : ∀ n : ℕ, Odd (n ^ 2 / 10 % 10) → n ^ 2 % 10 = 6 := by
  sorry

end OMA.S_mse_4431300
