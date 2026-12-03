import OMAStatements.S_arxiv_2607_17210

open OMA.S_arxiv_2607_17210
open scoped InnerProductSpace

theorem OMA.solution : type_of% @OMA.S_arxiv_2607_17210.main := by
  intro V _ _ R α E X Y hX hY hXY
  have hyx : ⟪Y, X⟫_ℝ = 0 := (real_inner_comm X Y).trans hXY
  simp only [directionalCurvature, inner_add_left, inner_sub_left, real_inner_smul_left,
    hX, hY, hXY, hyx]
  rw [real_inner_comm X E]
  ring
