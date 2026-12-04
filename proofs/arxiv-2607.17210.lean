import OMAStatements.S_arxiv_2607_17210
import Mathlib

/-!
Expand the inner product with `X` term by term by bilinearity, then use `⟪X, X⟫ = ⟪Y, Y⟫ = 1`,
`⟪X, Y⟫ = ⟪Y, X⟫ = 0` and the symmetry `⟪E, X⟫ = ⟪X, E⟫`.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2607_17210.main := by
  intro V _ _ R α E X Y hX hY hXY
  have hYX : inner ℝ Y X = 0 := by
    rw [real_inner_comm]
    exact hXY
  have hEX : inner ℝ E X = inner ℝ X E := real_inner_comm X E
  unfold OMA.S_arxiv_2607_17210.directionalCurvature
  simp only [inner_add_left, inner_sub_left, real_inner_smul_left, hX, hY, hYX, hEX]
  ring
