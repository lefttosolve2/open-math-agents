import Mathlib

namespace OMA.S_mo_208645

/-!
MathOverflow 208645: Divisors of p^4 + 1 of the form k*p + 1
https://mathoverflow.net/questions/208645

For any prime p, there is no proper divisor a of p^4 + 1 (1 < a < p^4 + 1)
of the form a = k * p + 1 for some k > 0.
-/

theorem main :
    ∀ (p : ℕ), Nat.Prime p →
      ¬ ∃ (a k : ℕ), 1 < a ∧ a < p ^ 4 + 1 ∧ a ∣ (p ^ 4 + 1) ∧ a = k * p + 1 := by
  sorry

end OMA.S_mo_208645
