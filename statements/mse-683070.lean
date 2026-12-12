import Mathlib

/-!
# If a and b are odd then a^2 + b^2 is not a perfect square

The question asks for a proof that if `a` and `b` are odd then `a² + b²` is not a perfect square.
Formalized here: for integers `a b c` with `a` and `b` odd, `a ^ 2 + b ^ 2 ≠ c ^ 2`.

Source: https://math.stackexchange.com/questions/683070
-/

namespace OMA.S_mse_683070

theorem main : ∀ a b c : ℤ, Odd a → Odd b → a ^ 2 + b ^ 2 ≠ c ^ 2 := by
  sorry

end OMA.S_mse_683070
