import Mathlib

/-!
# In a ring with zero divisors a prime element need not be irreducible: 2 in ℤ/6

The question: the usual proof that a prime element is irreducible uses cancellation; is the result true in any (commutative) ring? No. Stated: there is a commutative ring `R` and `p ∈ R` with `p` prime but not irreducible. In `ℤ/6ℤ`, `2` is prime (if `2 ∣ ab` then `2 ∣ a` or `2 ∣ b`, checked over all residues) but `2 = 2·4` with neither `2` nor `4` a unit.

Source: https://math.stackexchange.com/questions/69504
-/

namespace OMA.S_mse_69504

theorem main : ∃ (R : Type) (_ : CommRing R) (p : R), Prime p ∧ ¬ Irreducible p := by
  sorry

end OMA.S_mse_69504
