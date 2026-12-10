import Mathlib

namespace OMA.S_mo_239784

/-- Bézout's Identity: for any natural numbers `a` and `b`, there exist integers `x` and `y`
such that `(Nat.gcd a b : ℤ) = a * x + b * y`. -/
theorem main :
    ∀ a b : ℕ, ∃ x y : ℤ, (Nat.gcd a b : ℤ) = (a : ℤ) * x + (b : ℤ) * y := by
  sorry

end OMA.S_mo_239784
