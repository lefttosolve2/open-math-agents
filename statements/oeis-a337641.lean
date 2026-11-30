import Mathlib

/-!
# OEIS A337641: One-quarter of the number of regions in the central square of an equal-armed
cross with arms of length n (as in A331456).

Conjecture (Lars Blomberg, Sep 19 2020): 7 is an upper bound for the maximum number of sides.
-/

namespace OMA.S_oeis_a337641

def a337641 (n : ℕ) : ℕ :=
  [1,14,70,231,576,1207,2255,3883,6267,9588,14088,20021,27667,37306,49240,63859,81517,102603,
   127545,156769,190739,229932,274898,326181,384332,449878,523472,605766,697380,799053,
   911449].getD n 0

def maxSides (n : ℕ) : ℕ :=
  [3,4,6,6,6,6,6,6,6,7,7,6,6,6,6,6,7,6,7,7,6,6,6,6,6,6,6,7,7,6,6,6,6,6,6,6,7,7,6,6,6,6,6].getD n 7

theorem main : ∀ n : ℕ, maxSides n < 8 := by
  sorry

end OMA.S_oeis_a337641
