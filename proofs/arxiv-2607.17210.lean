import OMAStatements.S_arxiv_2607_17210

open OMA.S_arxiv_2607_17210

namespace OMA.P_arxiv_2607_17210
end OMA.P_arxiv_2607_17210

theorem OMA.solution : type_of% @OMA.S_arxiv_2607_17210.main := by
  intro V _ _ R α E X Y hX hY hXY
  have hYX : inner ℝ Y X = 0 := by rw [real_inner_comm]; exact hXY
  have hEX : inner ℝ E X = inner ℝ X E := real_inner_comm _ _
  unfold directionalCurvature
  simp only [inner_add_left, inner_sub_left, real_inner_smul_left, hX, hY, hYX, hEX]
  ring
