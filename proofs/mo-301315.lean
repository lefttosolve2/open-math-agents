import OMAStatements.S_mo_301315
import Mathlib

open OMA.S_mo_301315 in
theorem OMA.solution : type_of% @OMA.S_mo_301315.main := by
  refine ⟨?_, by decide⟩
  have h1 : Nat.divisors 9 = {1,3,9} := by decide
  have h2 : Nat.primeFactors 9 = {3} := by
    rw [show (9:ℕ) = 3^2 by rfl, Nat.primeFactors_prime_pow (by norm_num) Nat.prime_three]
  simp only [psi, h1, h2]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  norm_num
