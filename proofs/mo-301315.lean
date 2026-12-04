import OMAStatements.S_mo_301315
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_301315.main := by
  refine ⟨?_, by decide⟩
  unfold OMA.S_mo_301315.psi
  have hp : Nat.primeFactors 9 = {3} := by
    rw [show (9 : ℕ) = 3 ^ 2 by norm_num, Nat.primeFactors_prime_pow (by norm_num) Nat.prime_three]
  rw [show Nat.divisors 9 = {1, 3, 9} by decide, hp]
  simp only [Finset.sum_insert, Finset.sum_singleton, Finset.mem_insert, Finset.mem_singleton, Finset.card_singleton]
  norm_num
