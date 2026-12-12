import OMAStatements.S_mse_3014929
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3014929.main := by
  intro y
  have htp : 0 < Real.exp y := Real.exp_pos y
  set t := Real.exp y with ht
  have hd : 0 < t ^ 2 + 1 := by positivity
  have hd' : t ^ 2 + 1 ≠ 0 := hd.ne'
  have hx1 : (t ^ 2 - 1) / (t ^ 2 + 1) < 1 := by
    rw [div_lt_iff₀ hd]
    linarith
  have hx0 : -1 < (t ^ 2 - 1) / (t ^ 2 + 1) := by
    rw [lt_div_iff₀ hd]
    nlinarith [mul_pos htp htp]
  refine ⟨(t ^ 2 - 1) / (t ^ 2 + 1), ⟨hx0, hx1⟩, ?_⟩
  have hne : 1 - (t ^ 2 - 1) / (t ^ 2 + 1) ≠ 0 := (sub_pos.mpr hx1).ne'
  have h1 : (1 + (t ^ 2 - 1) / (t ^ 2 + 1)) / (1 - (t ^ 2 - 1) / (t ^ 2 + 1)) = t ^ 2 := by
    rw [div_eq_iff hne]
    first | (field_simp; ring) | field_simp
  rw [h1, Real.sqrt_sq htp.le, ht, Real.log_exp]
