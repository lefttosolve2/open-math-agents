import OMAStatements.S_oeis_a337036

-- Problem: A337036: both conjectures are false
-- Original proof credit: @renatocastro33
-- Counterexample: 54101, 56503, 69709 are primes and 1 + 54101^3 + 56503^3 = 69709^3.
-- Shorter version: the divisors of their product are computed with Nat.divisors_mul and
-- Nat.Prime.divisors, after which IsTerm is checked by the kernel. The product is odd.

open OMA.S_oeis_a337036 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a337036.main) := by
  intro h
  have := h.1 (54101 * 56503 * 69709)
  unfold IsTerm U at this
  rw [Nat.divisors_mul, Nat.divisors_mul, Nat.Prime.divisors (by norm_num),
    Nat.Prime.divisors (by norm_num), Nat.Prime.divisors (by norm_num)] at this
  exact absurd (this (by decide +kernel)) (by decide)
