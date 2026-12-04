import OMAStatements.S_mo_291645
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_291645.main := by
  intro R _ a b c hab hba h1 h2
  have hl : a*(a+b) = a*a := by rw [mul_add, hab, add_zero]
  have hr : (a+b)*a = a*a := by rw [add_mul, hba, add_zero]
  have e1 : a = a*a*c := by
    calc a = a*((a+b)*c) := by rw [h1, mul_one]
      _ = a*a*c := by rw [← mul_assoc, hl]
  have hc : a*c = c*a := by
    calc a*c = (c*(a+b))*a*c := by rw [h2, one_mul]
      _ = c*((a+b)*a)*c := by noncomm_ring
      _ = c*(a*(a+b))*c := by rw [hl, hr]
      _ = c*a*((a+b)*c) := by noncomm_ring
      _ = c*a := by rw [h1, mul_one]
  calc a*c*a = a*(c*a) := by rw [mul_assoc]
    _ = a*(a*c) := by rw [hc]
    _ = a := by rw [← mul_assoc]; exact e1.symm
