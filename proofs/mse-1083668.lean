import OMAStatements.S_mse_1083668
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1083668.main := by
  intro x hx
  have hx0 : 0 < x := by linarith
  have hx1 : 0 < x - 1 := by linarith
  have hx0' : x ≠ 0 := hx0.ne'
  have hx1' : x - 1 ≠ 0 := hx1.ne'
  have hpos : 0 < (x - 1) / x := div_pos hx1 hx0
  have h1 : 1 + 1 / (x - 1) = ((x - 1) / x)⁻¹ := by
    first | (rw [inv_div]; field_simp; ring) | (rw [inv_div]; field_simp) | (field_simp; ring) | field_simp
  have h2 := Real.log_le_sub_one_of_pos hpos
  have h3 : (x - 1) / x - 1 = -(1 / x) := by
    first | (field_simp; ring) | field_simp
  rw [h1, Real.log_inv]
  linarith
