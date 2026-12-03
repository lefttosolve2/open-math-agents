import Mathlib

/-!
# The sum of squares of two odd integers is not a perfect square

The question asks to prove that the sum of the squares of two odd integers cannot be a perfect square.
Formalized here: for odd integers `a b` and any integer `c`, `a ^ 2 + b ^ 2 ≠ c ^ 2`.

Source: https://math.stackexchange.com/questions/1354723
-/

namespace OMA.S_mse_1354723

theorem main : ∀ a b c : ℤ, Odd a → Odd b → a ^ 2 + b ^ 2 ≠ c ^ 2 := by
  sorry

end OMA.S_mse_1354723
