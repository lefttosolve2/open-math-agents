import OMAReductions.R_Erdos101_erdos_101_R1_H2_R2_H2_R2_H2_R2_H3_R1

-- Step Erdos101.erdos_101.R1.H2.R2.H2.R2.H2.R2.H3.R1.H2
-- Credit: @filandra

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R2_H2_R2_H2_R2_H3_R1.H2 := by
  intro c S h
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  refine ⟨(EuclideanSpace.equiv (𝕜 := ℝ) (ι := Fin 2)).symm ![0, c],
    (EuclideanSpace.equiv (𝕜 := ℝ) (ι := Fin 2)).symm ![1, 0], fun p hp => ⟨p 0, ?_⟩⟩
  have hp1 := h p hp
  ext i
  fin_cases i <;> simp [hp1, EuclideanSpace.equiv]

