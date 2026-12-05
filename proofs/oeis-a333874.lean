import OMAStatements.S_oeis_a333874

/-!
k = 232158949 = 11^2 * 29 * 66161 and k + 1 = 2 * 5^2 * 401 * 11579 both have f = 18524800, which is not
divisible by 12. Shorter version of the merged proof: both factorisations come from Mathlib's
`Nat.primeFactorsList_ofNat` simproc.
-/

open OMA.S_oeis_a333874 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a333874.main) := by
  intro h
  have := h 232158949 (by norm_num) (by simp only [f, Nat.primeFactors, Nat.reduceAdd, Nat.primeFactorsList_ofNat]; decide)
  simp only [f, Nat.primeFactors, Nat.primeFactorsList_ofNat] at this
  exact absurd this (by decide)
