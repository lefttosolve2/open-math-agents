import OMAStatements.S_mo_506109
import Mathlib

open OMA.S_mo_506109

theorem OMA.solution : type_of% @OMA.S_mo_506109.main := by
  intro u hu h1
  have hu2 : u ^ 2 ≠ 0 := by positivity
  have hl : Real.log u ≠ 0 := by
    intro h
    rcases Real.log_eq_zero.1 h with h | h | h <;> [linarith; exact h1 h; linarith]
  have hl2 : Real.log (u ^ 2) = 2 * Real.log u := by
    rw [Real.log_pow]; push_cast; ring
  have hd : HasDerivAt P (-(u ^ 2)⁻¹ / Real.log (u ^ 2) ^ 2) (u ^ 2) := by
    have h := (Real.hasDerivAt_log hu2).inv (by rw [hl2]; exact mul_ne_zero two_ne_zero hl)
    have e : P = fun x => (Real.log x)⁻¹ := by funext x; simp [P]
    rw [e]; exact h
  rw [hd.deriv]
  unfold P
  rw [hl2]
  field_simp
