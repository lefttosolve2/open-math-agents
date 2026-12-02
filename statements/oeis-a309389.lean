import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Order.Bounds.Defs

namespace OMA.S_oeis_a309389

/-- The positive unused divisors eligible for position `n` in the
one-indexed sequence `A(p)`. -/
def IsNextCandidate (p : ℕ) (a : ℕ → ℕ) (n d : ℕ) : Prop :=
  0 < d ∧ d ∣ p * ((n - 1) * n / 2) ∧
    ∀ i : ℕ, 0 < i → i < n → a i ≠ d

/-- For all sufficiently large odd primes `p`, every odd prime other than
`p` is a fixed point of the greedy sequence `A(p)`.
Sources https://oeis.org/A309389 and https://arxiv.org/abs/1907.10023, Conjecture 6.1. -/
theorem main :
    ∃ threshold : ℕ, ∀ p : ℕ, threshold ≤ p → p.Prime → 2 < p →
      ∃ a : ℕ → ℕ,
        (∀ n : ℕ, 0 < n →
          IsLeast {d | IsNextCandidate p a n d} (a n)) ∧
        (∀ q : ℕ, q.Prime → 2 < q → q ≠ p → a q = q) := by
  sorry

end OMA.S_oeis_a309389
