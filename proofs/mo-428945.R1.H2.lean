import OMAReductions.R_mo_428945_R1
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

open OMA.S_mo_428945

/-- Positive bends make the multiplicative factor positive, so the same
bilinear test detects both a strict gap and a contact. -/
theorem OMA.solution : OMA.R_mo_428945_R1.H2 := by
  intro x y b d w v hb hd hw hv
  rw [dist_eq_norm, norm_sub_sq_real, norm_smul, norm_smul,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hb),
    abs_of_pos (inv_pos.mpr hd), real_inner_smul_left, real_inner_smul_right]
  have hx : ‖x‖ ^ 2 = b*w+1 := by linarith
  have hy : ‖y‖ ^ 2 = d*v+1 := by linarith
  simp only [mul_pow, hx, hy]
  field_simp
  ring
