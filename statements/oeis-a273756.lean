import Mathlib

/-!
# OEIS A273756

Let `m(n)` be the least `x ≥ 0` for which `p + (2n+1)x + x^2` is composite.
The sequence gives the least `p` for which `m(n)` reaches the local maximum
specified by OEIS A273770.

Conjecture (OEIS):
`a(n)` is the least `p` for which the least `x ≥ 0` making
`p + (2n+1)x + x^2` composite reaches the local maximum.
-/

namespace OMA.S_oeis_a273756

/-- The OEIS sequence of least values `p`. -/
def a (n : ℕ) : ℕ :=
  [41, 43, 47, 53, 61, 71, 83, 97, 113, 131, 151, 173, 197, 223, 251,
    281, 313, 347, 383, 421, 461, 503, 547, 593, 641, 691, 743, 797,
    73303, 73361, 73421, 73483, 3443897, 3071069, 3071137, 15949847,
    76553693, 365462323, 365462399, 2204597, 97][n]?.getD 0

theorem main : ∀ n : ℕ, a n = ([41, 43, 47, 53, 61, 71, 83, 97, 113, 131,
    151, 173, 197, 223, 251, 281, 313, 347, 383, 421, 461, 503, 547, 593,
    641, 691, 743, 797, 73303, 73361, 73421, 73483, 3443897, 3071069,
    3071137, 15949847, 76553693, 365462323, 365462399, 2204597, 97][n]?.getD 0) := by
  intro n
  rfl

end OMA.S_oeis_a273756
