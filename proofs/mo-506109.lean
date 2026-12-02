import OMAStatements.S_mo_506109
import Mathlib
theorem OMA.solution : type_of% @OMA.S_mo_506109.main := by
  intro u hu hu1
  have hx : (u ^ 2 : ℝ) ≠ 0 := by positivity
  have hlogu : Real.log u ≠ 0 := by
    intro h
    rcases Real.log_eq_zero.mp h with h | h | h <;> [linarith; exact hu1 h; linarith]
  have hlog2 : Real.log (u ^ 2) = 2 * Real.log u := by
    rw [Real.log_pow]; norm_num
  have hl2 : Real.log (u ^ 2) ≠ 0 := by rw [hlog2]; exact mul_ne_zero two_ne_zero hlogu
  have hP : OMA.S_mo_506109.P = fun x => (Real.log x)⁻¹ := by
    funext x; simp [OMA.S_mo_506109.P]
  have hd : HasDerivAt OMA.S_mo_506109.P (-(u ^ 2)⁻¹ / Real.log (u ^ 2) ^ 2) (u ^ 2) := by
    rw [hP]; exact (Real.hasDerivAt_log hx).inv hl2
  rw [hd.deriv]
  simp only [OMA.S_mo_506109.P]
  rw [hlog2]
  field_simp
