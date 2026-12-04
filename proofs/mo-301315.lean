import OMAStatements.S_mo_301315
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_301315.main := by

  refine ⟨?_, by decide⟩
  have h1 : Nat.divisors 9 = {1, 3, 9} := by decide +kernel
  have h2 : Nat.primeFactors 9 = {3} := by decide +kernel
  have h3 : jacobiSym 2 3 = -1 := by norm_num
  have h4 : jacobiSym 2 9 = 1 := by norm_num
  simp only [OMA.S_mo_301315.psi, h1, h2]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  simp [h3, h4]
