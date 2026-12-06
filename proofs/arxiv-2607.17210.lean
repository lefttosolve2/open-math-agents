import OMAStatements.S_arxiv_2607_17210
import Mathlib

open scoped InnerProductSpace

theorem OMA.solution : type_of% @OMA.S_arxiv_2607_17210.main := by
  intro V _ _ R α E X Y hX hY hXY
  unfold OMA.S_arxiv_2607_17210.directionalCurvature
  have h2 : ⟪Y, X⟫_ℝ = 0 := by rw [real_inner_comm]; exact hXY
  simp only [inner_add_left, inner_sub_left, inner_smul_left, hX, hY, h2, hXY,
    RCLike.conj_to_real]
  rw [real_inner_comm E X]
  ring
