import OMAStatements.S_mo_355412
import Mathlib

/-!
Both parts are finite computations over primes below 250: the listed values of S(p) = sum of p mod q over
primes q < p, and the primes 2 < p < 250 with p dividing S(p), which are exactly 13 and 167. Shorter version
of the merged proof: the kernel evaluates the definitions directly, with no trial-division surrogate for
primality.
-/

set_option maxRecDepth 100000 in
theorem OMA.solution : type_of% @OMA.S_mo_355412.main := by
  unfold OMA.S_mo_355412.S Nat.primesBelow; decide +kernel
