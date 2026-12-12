import OMAStatements.S_mse_4375994
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_4375994.main := by
  have hpos : 0 < 5 / Real.sqrt 28 := by positivity
  have hs28 : Real.sqrt 28 ^ 2 = 28 := Real.sq_sqrt (by norm_num)
  have hs28p : 0 < Real.sqrt 28 := by positivity
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have e1 : Real.arccos (5 / Real.sqrt 28) = Real.arctan (Real.sqrt 3 / 5) := by
    rw [Real.arccos_eq_arctan hpos]
    congr 1
    rw [div_pow, hs28, show (1 : ℝ) - 5 ^ 2 / 28 = 3 / 28 by norm_num, Real.sqrt_div' 3 (by norm_num : (0 : ℝ) ≤ 28)]
    field_simp
  have hprod : Real.sqrt 3 / 5 * (Real.sqrt 3 / 2) = 3 / 10 := by
    rw [div_mul_div_comm, ← sq, h3]
    norm_num
  have e2 : Real.arctan (Real.sqrt 3 / 5) + Real.arctan (Real.sqrt 3 / 2) = Real.arctan (Real.sqrt 3) := by
    rw [Real.arctan_add (by rw [hprod]; norm_num)]
    congr 1
    rw [hprod]
    first | (field_simp; ring) | field_simp
  have e3 : Real.arctan (Real.sqrt 3) = Real.pi / 3 := by
    rw [← Real.tan_pi_div_three, Real.arctan_tan] <;> linarith [Real.pi_pos]
  rw [e1]
  linarith [e2, e3]
