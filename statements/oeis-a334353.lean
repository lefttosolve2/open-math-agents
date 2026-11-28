import Mathlib

/-!
# A334353: Least positive integer m relatively prime to n such that sigma(m*n) is a
fourth power, where sigma(k) is the sum of the divisors of k.

Source: https://oeis.org/A334353
Credit: @Mingjaam

The source conjectures (Sun): for any positive integers k and m, there is a positive
integer n relatively prime to m such that sigma(m*n) is a k-th power. This implies
that a(n) exists for every n = 1,2,3,... (this sequence lists the k = 4 case).

Reading used here: sigma is the sum-of-divisors function, "k-th power" means
sigma(m*n) = t^k for some t, and "relatively prime" means Nat.Coprime.
-/

namespace OMA.S_oeis_a334353

theorem main : ∀ k m : ℕ, 0 < k → 0 < m →
    ∃ n : ℕ, 0 < n ∧ Nat.Coprime n m ∧ ∃ t : ℕ, (Nat.divisors (m * n)).sum id = t ^ k := by
  sorry

end OMA.S_oeis_a334353
