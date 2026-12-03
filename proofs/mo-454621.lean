import OMAStatements.S_mo_454621
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_454621.main := by
  dsimp only
  have h2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hp : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hp1 : 1 < Real.sqrt 2 := by nlinarith
  have hp2 : Real.sqrt 2 < 2 := by nlinarith
  refine ⟨by linarith, by linarith, ?_, by ring⟩
  rw [show 2 + (Real.sqrt 2 - 1) = Real.sqrt 2 + 1 by ring]
  have hpos : (0 : ℝ) < Real.sqrt 2 + 1 := by positivity
  field_simp [hpos.ne']
  nlinarith
