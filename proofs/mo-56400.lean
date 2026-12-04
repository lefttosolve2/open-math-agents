import OMAStatements.S_mo_56400
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_56400.main := by
  intro C hC
  have hL : (0 : ℝ) < C + 1 := by linarith
  refine ⟨C + 1, hL, by simp, ?_⟩
  have hs : 0 < Real.sqrt (C + 1) := Real.sqrt_pos.mpr hL
  have h1 : C / (C + 1) < 1 := by
    rw [div_lt_one hL]
    linarith
  nlinarith [mul_pos (sub_pos.mpr h1) hs]
