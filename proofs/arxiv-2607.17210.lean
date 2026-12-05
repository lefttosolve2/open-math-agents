import OMAStatements.S_arxiv_2607_17210
import Mathlib

open OMA.S_arxiv_2607_17210 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2607_17210.main := by
  intro V _ _ R α E X Y hX hY hXY
  have hYX : inner ℝ Y X = 0 := by rw [real_inner_comm]; exact hXY
  have hEX : inner ℝ E X = inner ℝ X E := real_inner_comm X E
  simp only [directionalCurvature, inner_add_left, inner_sub_left, inner_smul_left, hX, hY, hXY,
    hYX, hEX, conj_trivial]
  ring
