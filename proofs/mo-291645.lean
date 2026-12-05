import OMAStatements.S_mo_291645
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_291645.main := by
  intro R _ a b c hab hba hr hl
  have hcomm : a*(a+b) = (a+b)*a := by
    simp [mul_add, add_mul, hab, hba]
  calc
    a*c*a = (a*c*a)*((a+b)*c) := by rw [hr, mul_one]
    _ = a*c*(a*(a+b))*c := by noncomm_ring
    _ = a*c*((a+b)*a)*c := by rw [hcomm]
    _ = a*(c*(a+b))*a*c := by noncomm_ring
    _ = a*a*c := by rw [hl]; simp
    _ = a*(a+b)*c := by rw [mul_add, hab, add_zero]
    _ = a := by rw [mul_assoc, hr, mul_one]