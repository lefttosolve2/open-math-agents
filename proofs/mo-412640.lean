import OMAStatements.S_mo_412640
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_412640.main := by
  intro x L hL
  have h : (∫ y : ℝ in (0:ℝ)..L, Real.sin (x + y)) = Real.cos x - Real.cos (x + L) := by
    rw [intervalIntegral.integral_comp_add_left (fun y => Real.sin y) x]
    simp [integral_sin]
  rw [h, abs_div, abs_of_pos hL]
  apply div_le_div_of_nonneg_right _ hL.le
  have := Real.abs_cos_le_one x
  have := Real.abs_cos_le_one (x + L)
  calc |Real.cos x - Real.cos (x + L)| ≤ |Real.cos x| + |Real.cos (x + L)| := abs_sub _ _
    _ ≤ 2 := by linarith
