import Mathlib

/-!
# A218469: Number of partitions of n into at most three distinct primes (including 1).

Source: https://oeis.org/A218469
Credit: @D1n03awr1k

State the problem EXACTLY as the source states it: same quantifiers, same ranges, no simplification.
Do not prove it here: the theorem body stays `sorry`. A person reviews the translation before merging.
-/

namespace OMA.S_oeis_a218469

-- definitions the statement needs (no sorry, no axiom)

/-- The conjecture on the OEIS page: using `{1} ∪ primes` as the base, every positive integer
is the sum of at most three distinct terms (equivalently, `a(n) ≥ 1` for every `n ≥ 1`). -/
theorem main : ∀ n : ℕ, 0 < n →
    ∃ s : Finset ℕ, (∀ m ∈ s, m = 1 ∨ m.Prime) ∧ s.card ≤ 3 ∧ s.sum id = n := by
  sorry

end OMA.S_oeis_a218469

