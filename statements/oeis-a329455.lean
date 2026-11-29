import Mathlib

/-!
# OEIS A329455: exactly three primes among the pairwise sums of five consecutive terms

Source: https://oeis.org/A329455
-- Credit: @max-otc

The source defines the sequence (offset 0) as follows: there are exactly three primes in
`{a(n+i) + a(n+j), 0 <= i < j <= 4}` for any `n >= 0`, and `a` is the lexicographically
earliest such sequence of distinct nonnegative integers. The claim stated here is that this
sequence is well defined for all `n`: such a lexicographically earliest infinite sequence
exists. It need not be computable greedily.

Conventions:
* The primes are counted over the index pairs `(i, j)` with `0 <= i < j <= 4`, so equal prime
  sums coming from different pairs are counted separately. The listed data requires this:
  in the window `6, 3, 10, 14, 11` the prime sums are `13`, `17` and `17`.
* "Distinct nonnegative integers" means that `a : ℕ → ℕ` is injective. The sequence is not
  required to take every nonnegative integer as a value.
* "Lexicographically earliest" means that every other admissible sequence `b` is larger than
  `a` at the first index where the two differ.
-/

namespace OMA.S_oeis_a329455

/-- The number of index pairs `0 ≤ i < j ≤ 4` such that `a (n + i) + a (n + j)` is prime. -/
def primePairCount (a : ℕ → ℕ) (n : ℕ) : ℕ :=
  ((Finset.range 5 ×ˢ Finset.range 5).filter
    (fun p => p.1 < p.2 ∧ Nat.Prime (a (n + p.1) + a (n + p.2)))).card

/-- A sequence of distinct nonnegative integers in which every window of five consecutive
terms has exactly three prime pairwise sums. -/
def IsAdmissible (a : ℕ → ℕ) : Prop :=
  Function.Injective a ∧ ∀ n : ℕ, primePairCount a n = 3

/-- There is a lexicographically earliest admissible sequence. -/
theorem main :
    ∃ a : ℕ → ℕ, IsAdmissible a ∧
      ∀ b : ℕ → ℕ, IsAdmissible b → b ≠ a →
        ∃ k : ℕ, (∀ i < k, a i = b i) ∧ a k < b k := by
  sorry

end OMA.S_oeis_a329455
