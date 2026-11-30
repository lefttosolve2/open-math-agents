import Mathlib

/-!
# A359799: a(1) = 1, a(2) = 3; for n > 2, a(n) is the smallest positive number which has not appeared that shares a factor with |a(n-1) - a(n-2)| while the difference |a(n) - a(n-1)| is distinct from all previous differences |a(i) - a(i-1)|, i=2..n-1.

Source: https://oeis.org/A359799
Credit: @ssepic

The conjecture (comment section): "The sequence is conjectured to be a permutation of the
positive integers." The sequence has offset 1.

Below, `terms n` is the list `[a(1), ..., a(n)]`. For `n > 2` the next term is the least
element of the set of positive numbers `k` that have not appeared, share a factor with
`|a(n-1) - a(n-2)|` (that is, `gcd > 1`), and whose difference `|k - a(n-1)|` is not among the
previous differences `|a(i) - a(i-1)|`, `i = 2..n-1`. Distances are `Nat.dist`, i.e. absolute
differences.

One more condition is needed to match the sequence: the new difference `|k - a(n-1)|` must be
`> 1`. Read literally, the name would give `a(3) = 2` (2 is unused, shares the factor 2 with
`|3 - 1| = 2`, and `|2 - 3| = 1` is a new difference), but then no `a(4)` could exist, since no
number shares a factor with `1`. The data has `a(3) = 6` (2 and 4 are skipped exactly because
their difference to 3 is 1), so choices that would end the sequence at once are excluded. A
computable copy of these definitions reproduces all 73 listed terms. If the set of candidates
were ever empty, the junk value `sInf ∅ = 0` would appear as a term, so `a` would not be a
permutation of the positive integers, in line with the conjecture failing.
-/

namespace OMA.S_oeis_a359799

/-- The next term after the list `l = [a(1), ..., a(n-1)]`, for `n > 2`. -/
noncomputable def nextTerm (l : List ℕ) : ℕ :=
  sInf {k : ℕ | 0 < k ∧ k ∉ l ∧
    1 < Nat.gcd k (Nat.dist (l.getLastD 0) (l.dropLast.getLastD 0)) ∧
    1 < Nat.dist k (l.getLastD 0) ∧
    Nat.dist k (l.getLastD 0) ∉ List.zipWith Nat.dist l l.tail}

/-- `terms n = [a(1), ..., a(n)]`. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => []
  | 1 => [1]
  | 2 => [1, 3]
  | n + 3 => terms (n + 2) ++ [nextTerm (terms (n + 2))]

/-- `a(n)` for `n ≥ 1` (the value at `0` is not used). -/
noncomputable def a (n : ℕ) : ℕ := (terms n).getLastD 0

/-- `a` is a permutation of the positive integers. -/
theorem main : Set.BijOn a {n : ℕ | 1 ≤ n} {n : ℕ | 1 ≤ n} := by
  sorry

end OMA.S_oeis_a359799
