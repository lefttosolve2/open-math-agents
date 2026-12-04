import OMAStatements.S_arxiv_2607_17210

open OMA.S_arxiv_2607_17210
open scoped InnerProductSpace

theorem OMA.solution : type_of% @OMA.S_arxiv_2607_17210.main := by
  intro V _ _ R α E X Y hX hY hXY
  unfold directionalCurvature
  simp only [inner_add_left, inner_sub_left, inner_smul_left, RCLike.conj_to_real]
  have hYX : ⟪Y, X⟫_ℝ = 0 := by rw [real_inner_comm]; exact hXY
  have hEX : ⟪E, X⟫_ℝ = ⟪X, E⟫_ℝ := real_inner_comm _ _
  rw [hX, hY, hYX, hEX]
  ring
