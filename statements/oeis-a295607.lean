import Mathlib

namespace OMA.S_oeis_a295607

/-- Membership in A001567, the odd Fermat pseudoprimes to base two. -/
def pseudoprime (n : ℕ) : Prop :=
  1 < n ∧ Odd n ∧ ¬ Nat.Prime n ∧ 2 ^ (n - 1) % n = 1

/-- A295607 does not take every positive integer value. -/
theorem main : ∃ d : ℕ, 0 < d ∧
    ¬ ∃ n : ℕ, pseudoprime n ∧ n - 2 ^ n.log2 = d := by
  sorry

end OMA.S_oeis_a295607
