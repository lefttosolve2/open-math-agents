import Mathlib

/-!
# OEIS A343017: a(1)=1; a(n) is the n-th positive integer after a(n-1) that is not a sum of distinct preceding terms

Source: https://oeis.org/A343017
-- Credit: @max-otc

A343017 (offset 1): a(1) = 1. For n > 1, a(n) is the n-th positive integer after a(n-1)
which cannot be written as a sum of distinct preceding terms a(1), ..., a(n-1).

Claim (Theorem, Matthew R. Maas, Apr 21 2021): for n >= 6,
`a(n) < (Sum_{i=1..n-1} a(i)) - a(n-3)`.

Conventions: `rep l m` tests whether `m` is the sum of some sub-list of `l` (the preceding
terms, which are distinct). `search` scans upward from a candidate `m`, skipping representable
numbers and counting the non-representable ones until the required count is reached; the fuel
`l.sum + n` is always enough, because every number above `l.sum` is non-representable.
`terms k` is the list `[a 1, ..., a k]`. The inequality is stated in `ℤ`.
-/

namespace OMA.S_oeis_a343017

/-- `m` is a sum of distinct terms (a sub-list sum) of `l`. -/
def rep (l : List ℕ) (m : ℕ) : Bool := (l.sublists.map List.sum).contains m

/-- Scan from `m` upward, returning the `k`-th non-representable number found. -/
def search (l : List ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, m, _ => m
  | fuel + 1, m, k =>
    if rep l m then search l fuel (m + 1) k
    else if k = 1 then m
    else search l fuel (m + 1) (k - 1)

/-- The list `[a 1, ..., a k]`. -/
def terms : ℕ → List ℕ
  | 0 => []
  | k + 1 =>
    match terms k with
    | [] => [1]
    | l@(_ :: _) => l ++ [search l (l.sum + (k + 1)) (l.getLastD 0 + 1) (k + 1)]

/-- A343017(n) (offset 1). -/
def a (n : ℕ) : ℕ := (terms n).getLastD 0

theorem main : ∀ n : ℕ, 6 ≤ n →
    (a n : ℤ) < (∑ i ∈ Finset.Icc 1 (n - 1), (a i : ℤ)) - (a (n - 3) : ℤ) := by
  sorry

end OMA.S_oeis_a343017
