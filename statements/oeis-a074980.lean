import Mathlib

/-!
# A074980: numbers not of the form `m^p - n^q` with `p, q ∈ {2, 3}`

Source: https://oeis.org/A074980
Credit: @gaudinfrederic

Definition (OEIS): "Numbers which are not of the form m^p - n^q where
p = 2 or 3, q = 2 or 3."

Comments (verbatim in the entry): "This is a famous hard problem and
the terms shown are only conjectured values"; checked for squares and
cubes through 1.134 * 10^25.

`main` states the conjectured completeness: the positive integers `k`
with no representation `m^p = n^q + k` for `p, q ∈ {2,3}` are exactly
the 55 listed terms.

## Encoding

* `m^p - n^q = k` with `k > 0` is written `m ^ p = n ^ q + k` over
  `ℕ`; bases are positive, matching the source. `k = 0` is excluded
  since `1 ^ 2 = 1 ^ 2 + 0`.
-/

namespace OMA.S_oeis_a074980

/-- The conjectured completeness of A074980: `k` is not a difference
of a square or cube and a square or cube iff `k` is one of the 55
listed terms. -/
theorem main :
    {k : ℕ | ∀ m n : ℕ, 0 < m → 0 < n →
      m ^ 2 ≠ n ^ 2 + k ∧ m ^ 2 ≠ n ^ 3 + k ∧
      m ^ 3 ≠ n ^ 2 + k ∧ m ^ 3 ≠ n ^ 3 + k} =
      {6, 10, 14, 34, 42, 46, 50, 58, 62, 66, 70, 78, 82, 86, 90, 102,
       110, 114, 122, 130, 134, 158, 162, 166, 178, 182, 194, 202, 206,
       210, 214, 226, 230, 234, 238, 246, 250, 254, 258, 266, 274, 278,
       290, 302, 306, 310, 314, 322, 326, 330, 338, 354, 358, 374,
       378} := by
  sorry

end OMA.S_oeis_a074980
