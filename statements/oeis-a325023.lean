import Mathlib

/-!
# OEIS A325023: conjecture that f, g, h are all integers

Source: https://oeis.org/A325023
Credit: @max-otc

A325023 lists the multiperfect m (m ∣ σ(m)) for which h = m*(m - τ(m))/σ(m) is an integer.
The conjecture says these are exactly the m ≥ 1 for which all of f = σ(m)/m,
g = m*τ(m)/σ(m) and h = m*(m - τ(m))/σ(m) are integers.
Conventions: m ≥ 1; τ(m) is the number of divisors, so τ(m) ≤ m and ℕ-subtraction is exact.
Not stated here: the listed values of f, g, h (they are data, not separate claims).
-/

namespace OMA.S_oeis_a325023

/-- m is in A325023: m ≥ 1, m ∣ σ(m), and σ(m) ∣ m*(m - τ(m)). -/
def IsA325023 (m : ℕ) : Prop :=
  0 < m ∧ m ∣ ArithmeticFunction.sigma 1 m ∧
    ArithmeticFunction.sigma 1 m ∣ m * (m - (Nat.divisors m).card)

instance (m : ℕ) : Decidable (IsA325023 m) := by
  unfold IsA325023; infer_instance

theorem main : ∀ m : ℕ, IsA325023 m ↔
    (0 < m ∧ m ∣ ArithmeticFunction.sigma 1 m ∧
      ArithmeticFunction.sigma 1 m ∣ m * (Nat.divisors m).card ∧
      ArithmeticFunction.sigma 1 m ∣ m * (m - (Nat.divisors m).card)) := by
  sorry

end OMA.S_oeis_a325023
