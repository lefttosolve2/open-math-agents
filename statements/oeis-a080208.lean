import Mathlib

/-!
# OEIS A080208: least k such that (k+1)^(2^n) + k^(2^n) is prime

Source: https://oeis.org/A080208
-- Credit: @max-otc

A080208(n) is the least `k` such that the generalized Fermat number
`(k+1)^(2^n) + k^(2^n)` is prime (offset 0). The listed data are
1, 1, 1, 1, 1, 8, 95, 31, 85, 59, 1078, 754, 311, 3508, 1828, 49957, 22844
(for n = 0, ..., 16).

Conventions: `a n` is `sInf` of the set of natural numbers `k` for which
`(k+1)^(2^n) + k^(2^n)` is prime. The claim is that the listed terms
are the values of `a n` for `n = 0, ..., 16`.
-/

namespace OMA.S_oeis_a080208

/-- A080208(n): the least `k` such that `(k+1)^(2^n) + k^(2^n)` is prime. -/
noncomputable def a (n : ℕ) : ℕ :=
  sInf {k : ℕ | Nat.Prime ((k + 1) ^ (2 ^ n) + k ^ (2 ^ n))}

theorem main : ∀ n : ℕ, n < 17 →
    a n = [1, 1, 1, 1, 1, 8, 95, 31, 85, 59, 1078, 754, 311, 3508, 1828, 49957, 22844].getD n 0 := by
  sorry

end OMA.S_oeis_a080208
