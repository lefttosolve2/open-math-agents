import Mathlib

namespace OMA.S_mo_381456

/-!
MathOverflow 381456: What is the simplest proof that the density of primes goes to zero?
https://mathoverflow.net/questions/381456

The natural density of prime numbers is zero: for every `ε > 0`, there exists `N : ℕ`
such that for all `n ≥ N`, `((Finset.range n).filter Nat.Prime).card / n < ε`.
-/

theorem main :
    ∀ ε : ℝ, 0 < ε →
      ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
        (((Finset.range n).filter Nat.Prime).card : ℝ) / (n : ℝ) < ε := by
  sorry

end OMA.S_mo_381456
