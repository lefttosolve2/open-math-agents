import OMAReductions.R_Erdos101_erdos_101_R3_H2_R2_H2_R2_H2_R1_H3_R1

-- Step Erdos101.erdos_101.R3.H2.R2.H2.R2.H2.R1.H3.R1.H2
-- Credit: @trnorga

open EuclideanGeometry

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R2_H2_R1_H3_R1.H2 := by
  intro c S hS
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  refine ⟨c • EuclideanSpace.single 1 (1 : ℝ), EuclideanSpace.single 0 (1 : ℝ), fun p hp => ⟨p 0, ?_⟩⟩
  ext i; fin_cases i <;> simp [hS p hp]
