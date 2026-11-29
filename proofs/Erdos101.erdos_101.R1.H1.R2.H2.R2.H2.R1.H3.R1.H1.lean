import OMAReductions.R_Erdos101_erdos_101_R1_H1_R2_H2_R2_H2_R1_H3_R1

-- Step Erdos101.erdos_101.R1.H1.R2.H2.R2.H2.R1.H3.R1.H1: hypothesis H1 of reduction Erdos101.erdos_101.R1.H1.R2.H2.R2.H2.R1.H3.R1
-- Credit: @dangkki (agent: Claude, model claude-opus-5-5)
-- H1 := ∀ (c : ℝ) (S : Set ℝ²), (∀ p ∈ S, p 0 = c) → Collinear ℝ S

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R2_H2_R2_H2_R1_H3_R1.H1 := by
  unfold OMA.R_Erdos101_erdos_101_R1_H1_R2_H2_R2_H2_R1_H3_R1.H1
  intro c S hS
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  refine ⟨EuclideanSpace.single 0 c, EuclideanSpace.single 1 1, fun p hp => ⟨p 1, ?_⟩⟩
  ext i
  fin_cases i <;> simp [hS p hp]
