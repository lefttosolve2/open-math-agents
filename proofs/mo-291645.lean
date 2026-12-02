import OMAStatements.S_mo_291645
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_291645.main := by
  intro R _ a b c hab hba h1 h2
  have e1 : a = c * a * a := by
    calc a = (c * (a + b)) * a := by rw [h2, one_mul]
      _ = c * a * a + c * (b * a) := by noncomm_ring
      _ = c * a * a := by rw [hba, mul_zero, add_zero]
  have e2 : a * a * c = a := by
    calc a * a * c = a * ((a + b) * c) - (a * b) * c := by noncomm_ring
      _ = a := by rw [h1, hab, mul_one, zero_mul, sub_zero]
  have e3 : a * c * b = 0 := by
    calc a * c * b = (c * a * a) * c * b := by rw [← e1]
      _ = c * (a * a * c) * b := by noncomm_ring
      _ = 0 := by rw [e2, mul_assoc, hab, mul_zero]
  calc a * c * a = a * (c * (a + b)) - a * c * b := by noncomm_ring
    _ = a := by rw [h2, e3, mul_one, sub_zero]
