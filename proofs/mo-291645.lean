import OMAStatements.S_mo_291645
import Mathlib

/-!
With `s = a + b`, the hypotheses `ab = ba = 0` give `a s = a a = s a`, so `a` commutes with `s`
and hence with its inverse `c`. Also `a = c s a = c a a`. Therefore `a c a = c a a = a`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_291645.main := by
  intro R _ a b c hab hba hc1 hc2
  have hs1 : a * (a + b) = (a + b) * a := by rw [mul_add, add_mul, hab, hba]
  have hca : c * a = a * c := calc
    c * a = c * a * ((a + b) * c) := by rw [hc1, mul_one]
    _ = c * (a * (a + b)) * c := by simp only [mul_assoc]
    _ = c * ((a + b) * a) * c := by rw [hs1]
    _ = (c * (a + b)) * a * c := by simp only [mul_assoc]
    _ = a * c := by rw [hc2, one_mul]
  have ha : a = c * a * a := calc
    a = (c * (a + b)) * a := by rw [hc2, one_mul]
    _ = c * ((a + b) * a) := by rw [mul_assoc]
    _ = c * (a * a) := by rw [add_mul, hba, add_zero]
    _ = c * a * a := by rw [mul_assoc]
  calc a * c * a = c * a * a := by rw [hca]
    _ = a := ha.symm
