import OMAStatements.S_mo_506109
import Mathlib

open OMA.S_mo_506109 in
theorem OMA.solution : type_of% @OMA.S_mo_506109.main := by
  intro u hu h1
  have hu2 : 0 < u ^ 2 := by positivity
  have hl : Real.log u ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one hu h1
  have hlog2 : Real.log (u ^ 2) = 2 * Real.log u := by
    rw [Real.log_pow]
    norm_num
  have hl2 : Real.log (u ^ 2) ≠ 0 := by
    rw [hlog2]
    exact mul_ne_zero two_ne_zero hl
  have hd : HasDerivAt P (-(u ^ 2)⁻¹ / Real.log (u ^ 2) ^ 2) (u ^ 2) := by
    have h := (Real.hasDerivAt_log hu2.ne').inv hl2
    have e : P = fun x => (Real.log x)⁻¹ := by
      funext x
      simp [P]
    rw [e]
    exact h
  rw [hd.deriv]
  simp only [P]
  rw [hlog2]
  field_simp
