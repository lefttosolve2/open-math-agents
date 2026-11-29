import OMAReductions.R_Erdos101_erdos_101_R1_H2_R3_H2_R1_H2_R1_H3_R1

-- Step Erdos101.erdos_101.R1.H2.R3.H2.R1.H2.R1.H3.R1.H2: hypothesis H2 of reduction Erdos101.erdos_101.R1.H2.R3.H2.R1.H2.R1.H3.R1
-- Credit: @nickolasnielsen23
-- H2 := ∀ (c : ℝ) (S : Set ℝ²), (∀ p ∈ S, p 1 = c) → Collinear ℝ S

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R3_H2_R1_H2_R1_H3_R1.H2 := by
  intro c S hS
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  refine ⟨EuclideanSpace.single 1 c, EuclideanSpace.single 0 1, fun p hp => ⟨p 0, ?_⟩⟩
  ext i
  fin_cases i <;> simp [hS p hp]

