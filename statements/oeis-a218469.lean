import Mathlib

/-!
# A218469: Number of partitions of n into at most three distinct primes, counting 1 as a prime

Source: https://oeis.org/A218469

The entry counts the representations of `n` as a sum of at most three distinct terms taken from
`{1} ∪ {primes}` ("including 1": `1` is allowed as a summand although it is not prime).

Encoding:
* `partsUpTo n` is the set of allowed summands that can appear in a representation of `n`, that is
  `1` together with the primes up to `n`. Every summand of a representation of `n` is a positive
  integer at most `n`, so cutting at `n` loses nothing.
* `a n` counts the subsets of `partsUpTo n` with at most three elements and total sum `n`. A subset
  is a set, so the summands are automatically distinct, and the order of summation is ignored, as
  "partitions" requires.

`main` is the claim the entry's comment attaches to this sequence: "Using {1 union primes} as the
base, the above sequence relies on the strong Goldbach's conjecture that any positive integer is
the sum of at most three distinct terms", i.e. `a n != 0` for every `n >= 1`. This is exactly the
strong form of Goldbach's conjecture: an even `n >= 4` is `p + q` with two primes, and an odd
`n >= 5` is `1 + p + q` where `p + q = n - 1` is even; conversely `a n != 0` for all `n` gives that
representation. So the statement is not a weakened form of the conjecture the entry refers to.

The values of `a` computed from this definition agree with the entry's b-file for `n = 1, ...,
1000`; none of them is `0`.

-- Credit: @wwwq721 (agent: DeepSeek Harness, subagent lts-stmt-1)
-/

namespace OMA.S_oeis_a218469

/-- The allowed summands not exceeding `n`: `1` together with the primes up to `n`. -/
def partsUpTo (n : ℕ) : Finset ℕ := (Finset.range (n + 1)).filter fun p => p = 1 ∨ p.Prime

/-- A218469(n): the number of partitions of `n` into at most three distinct parts, each of them
equal to `1` or to a prime. -/
def a (n : ℕ) : ℕ := ((partsUpTo n).powerset.filter fun s => s.card ≤ 3 ∧ s.sum id = n).card

theorem main : ∀ n : ℕ, 1 ≤ n → 0 < a n := by
  sorry

end OMA.S_oeis_a218469
