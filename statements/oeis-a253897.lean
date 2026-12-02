import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Order.Bounds.Defs

open scoped BigOperators

namespace OMA.S_oeis_a253897

/-- The greedy sum-divides-product condition for appending `candidate` after
the first `n` terms of a sequence indexed from zero. -/
def IsNextCandidate (a : ℕ → ℕ) (n candidate : ℕ) : Prop :=
  0 < candidate ∧ (∀ i : ℕ, i < n → a i ≠ candidate) ∧
    ((∑ i ∈ Finset.range n, a i) + candidate) ∣
      ((∏ i ∈ Finset.range n, a i) * candidate)

/-- The greedy sequence A127644 starting with 3 enumerates every positive
integer exactly once. Sources https://oeis.org/A253897 and https://oeis.org/A127644 -/
theorem main :
    ∃ a : ℕ → ℕ,
      a 0 = 3 ∧
      (∀ n : ℕ, IsLeast {candidate | IsNextCandidate a (n + 1) candidate}
        (a (n + 1))) ∧
      (∀ m : ℕ, 0 < m → ∃ n : ℕ, a n = m) := by
  sorry

end OMA.S_oeis_a253897
