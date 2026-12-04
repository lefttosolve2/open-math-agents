import OMAStatements.S_mo_275306
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_275306.main := by
  intro a N ha hb hN
  have h1 : 1-a ≠ 0 := by linarith
  have h2 : 2-a ≠ 0 := by linarith
  rw [integral_rpow (r := -a) (Or.inl (by linarith)), integral_rpow (r := 1-a) (Or.inl (by linarith))]
  rw [show -a+1 = 1-a by ring, show 1-a+1 = 2-a by ring, Real.zero_rpow h1, Real.zero_rpow h2, sub_zero, sub_zero]
  have hp : N ^ (2-a) = N ^ (1-a) * N := by
    rw [show 2-a = (1-a)+1 by ring, Real.rpow_add hN, Real.rpow_one]
  rw [hp]
  field_simp
  ring
