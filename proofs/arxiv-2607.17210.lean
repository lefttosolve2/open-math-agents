import OMAStatements.S_arxiv_2607_17210

namespace OMA.P_arxiv_2607_17210
open OMA.S_arxiv_2607_17210
open scoped InnerProductSpace

theorem solution : ∀ {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (R : V → V → V → V) (α : V → V → V) (E X Y : V)
    (hX : ⟪X, X⟫_ℝ = 1) (hY : ⟪Y, Y⟫_ℝ = 1) (hXY : ⟪X, Y⟫_ℝ = 0),
    ⟪directionalCurvature R α E X Y Y, X⟫_ℝ =
      ⟪R X Y Y, X⟫_ℝ + ⟪Y, E⟫_ℝ ^ 2 + ⟪X, E⟫_ℝ ^ 2 -
        ⟪E, E⟫_ℝ - ⟪Y, α Y E⟫_ℝ - ⟪α X E, X⟫_ℝ := by
  intro V _ _ R α E X Y hX hY hXY
  have hYX : ⟪Y, X⟫_ℝ = 0 := by rw [real_inner_comm, hXY]
  have hEX : ⟪E, X⟫_ℝ = ⟪X, E⟫_ℝ := real_inner_comm X E
  simp only [directionalCurvature, inner_add_left, inner_sub_left, inner_smul_left,
    RCLike.conj_to_real, hX, hY, hXY, hYX, hEX]
  ring

end OMA.P_arxiv_2607_17210

theorem OMA.solution : type_of% @OMA.S_arxiv_2607_17210.main := OMA.P_arxiv_2607_17210.solution
