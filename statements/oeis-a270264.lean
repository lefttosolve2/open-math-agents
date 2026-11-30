import Mathlib

/-!
# OEIS A270264: lexicographically earliest sequence whose cumulative digit sums give the primes

Source: https://oeis.org/A270264
Credit: @V-Moscarda

The entry defines the sequence as the lexicographically earliest sequence of distinct positive
integers such that for every n >= 1, the sum of the DECIMAL DIGITS of the first n terms equals
the n-th prime. Since the digit sum of the n-th term is then forced to be the n-th prime gap
(the first term's digit sum being forced to 2), "lexicographically earliest with distinct
terms" is exactly the greedy rule implemented below: a n is the smallest positive integer with
digit sum d n that does not occur among a 0, ..., a (n-1), where d 0 = 2 and
d n = p_n - p_(n-1) for n >= 1. We verified this greedy rule reproduces the entry's first 40
terms with exact computation before writing this file.

To keep every definition proof-free (as the statement-file format requires), the two searches
use explicit provably-sufficient bounds, documented here for the reviewer:

* `nthPrime n` enumerates the primes below 2^(n+2); Bertrand's postulate applied inductively
  (p_(k+1) <= 2 p_k, p_0 = 2) gives p_n < 2^(n+2) for every n, so the n-th element of that
  finite list is the n-th prime.

* `nextVal` searches below 10^(dn + used.length + 1): writing dn = 9q + r, the number whose
  decimal digits are r followed by q nines has digit sum dn and is < 10^(dn+1); the values
  obtained from it by appending j zeros, j = 0..used.length, all have digit sum dn and are
  pairwise distinct, so one of them avoids the finite `used` list, and it is
  < 10^(dn + used.length + 1). Hence the bounded minimum equals the true minimum.

The conjecture (Chai Wah Wu, in the entry's comments) is that the sequence equals
{1} union A054683, where A054683 is the set of numbers whose digit sum is even, and that this
is equivalent to Polignac's conjecture. Convention: A054683 lists 0 first, but the sequence
consists of positive integers, so we state equality of sets of positive integers (m ≠ 0);
1 has odd digit sum 1 and is adjoined separately, exactly as in the entry's wording.
-/

namespace OMA.S_oeis_a270264

/-- Sum of decimal digits of `n`. -/
def digitSum (n : ℕ) : ℕ := (Nat.digits 10 n).sum

/-- The `n`-th prime, 0-indexed (`nthPrime 0 = 2`). See the header note for why the bound
`2 ^ (n + 2)` suffices. -/
def nthPrime (n : ℕ) : ℕ := ((List.range (2 ^ (n + 2))).filter (fun p => Nat.Prime p)).getD n 0

/-- The required digit sum at step `n`: `2` for `n = 0`, the `n`-th prime gap otherwise. -/
def d (n : ℕ) : ℕ := if n = 0 then 2 else nthPrime n - nthPrime (n - 1)

/-- The smallest positive integer with digit sum `dn` that is not in `used`. See the header note
for why the search bound suffices. -/
def nextVal (used : List ℕ) (dn : ℕ) : ℕ :=
  ((List.range (10 ^ (dn + used.length + 1))).filter
      (fun m => 1 ≤ m ∧ digitSum m = dn ∧ m ∉ used)).head?.getD 0

/-- The list `[a 0, ..., a (n-1)]` of the first `n` greedy values. -/
def greedy : ℕ → List ℕ
  | 0 => []
  | n + 1 => greedy n ++ [nextVal (greedy n) (d n)]

/-- The greedy sequence: `a n` is the smallest positive integer with digit sum `d n` that does
not occur among `a 0, ..., a (n-1)`. -/
def a (n : ℕ) : ℕ := (greedy (n + 1)).getD n 0

/-- Conjecture (equivalent to Polignac's conjecture, per the source): the sequence takes exactly
the values `{1}` union A054683, i.e. `1` and the positive integers with even digit sum. -/
theorem main : Set.range a = {1} ∪ {m : ℕ | m ≠ 0 ∧ Even (digitSum m)} := by
  sorry

end OMA.S_oeis_a270264
