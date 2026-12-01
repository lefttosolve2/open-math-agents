import Mathlib

/-!
# A242807 — the `n`-th lesser member of a twin prime pair

Source: https://oeis.org/A242807

The entry reads: "Smallest lesser of twin primes (A001359) with index n, or a(n) = 0, if
there are no such twin primes", and records the conjecture "We conjecture that, for every
n, a(n) > 0", which is the statement of `main` below.

OEIS indexes `a` from `n = 1`. Mathlib's `Nat.nth` is zero-indexed and returns `0` when the
`n`-th number satisfying the predicate does not exist, which is exactly the OEIS convention
for `a(n)`. Shifting the index by one does not change the conjecture.

Credit: @wdtn2333
-/

namespace OMA.S_oeis_a242807

/-- The lesser members of twin prime pairs (OEIS A001359): primes `p` such that `p + 2` is
prime as well. -/
def IsLesserTwinPrime (p : ℕ) : Prop := Nat.Prime p ∧ Nat.Prime (p + 2)

/-- OEIS A242807: the `n`-th lesser member of a twin prime pair, and `0` if there is no
`n`-th such pair. -/
noncomputable def a (n : ℕ) : ℕ := Nat.nth IsLesserTwinPrime n

/-- OEIS A242807, conjecture: `a(n) > 0` for every `n`. -/
theorem main : ∀ n : ℕ, 0 < a n := by
  sorry

end OMA.S_oeis_a242807
