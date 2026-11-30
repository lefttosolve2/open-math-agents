import Mathlib

/-!
# A386425: Odd composites k such that sigma(k) has the same powerful part as k.

Source: https://oeis.org/A386425
-- Credit: @max-otc
-/

namespace OMA.S_oeis_a386425

/-- The powerful part of n. -/
def pp (n : ℕ) : ℕ := ∏ p ∈ n.primeFactors.filter (fun p => 2 ≤ n.factorization p),
    p ^ n.factorization p

/-- The terms of A386425 are odd composites whose divisor sum has the same powerful part. -/
def IsTerm (k : ℕ) : Prop :=
  ¬ 2 ∣ k ∧ ¬ k.Prime ∧
    pp (∑ d ∈ k.divisors, d) = pp k

theorem main : ∀ k : ℕ, IsTerm k ↔
    ¬ 2 ∣ k ∧ ¬ k.Prime ∧ pp (∑ d ∈ k.divisors, d) = pp k := by
  sorry

end OMA.S_oeis_a386425
