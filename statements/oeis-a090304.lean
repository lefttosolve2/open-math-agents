import Mathlib

/-!
# A090304: Indices of 0's in A090303.

Source: https://oeis.org/A090304
Credit: @Need17Bread

For each positive integer `n`, repeatedly subtract the primes `2, 3, 5, ...`
from `n`. A090303 gives the largest prime remainder encountered, or zero if
there is no prime remainder. A090304 lists the positive indices where this
value is zero and conjectures that there are only finitely many.
-/

namespace OMA.S_oeis_a090304

/-- The remainder after subtracting the first `k + 1` primes from `n`. -/
noncomputable def remainder (n k : Nat) : Nat :=
  n - Finset.sum (Finset.range (k + 1)) (fun i => Nat.nth Nat.Prime i)

/-- A090303, using its one-based input convention. The first prime remainder
is the largest because the remainders decrease as more primes are subtracted. -/
noncomputable def a090303 (n : Nat) : Nat := by
  classical
  exact if h : exists k, Nat.Prime (remainder n k) then
    remainder n (Nat.find h)
  else 0

theorem main : {n : Nat | a090303 (n + 1) = 0}.Finite := by sorry

end OMA.S_oeis_a090304
