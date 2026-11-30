import OMAReductions.R_Erdos101_erdos_101_R1_H1_R2_H2_R1_H2_R3_H3_R1

-- Step Erdos101.erdos_101.R1.H1.R2.H2.R1.H2.R3.H3.R1.H1: hypothesis H1 of reduction Erdos101.erdos_101.R1.H1.R2.H2.R1.H2.R3.H3.R1
-- Credit: @DataCraftsmanAU
-- A set on a vertical line lies in the span of one direction through any of its points.

open EuclideanGeometry

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R2_H2_R1_H2_R3_H3_R1.H1 := by
  intro c S h
  rcases S.eq_empty_or_nonempty with rfl | ⟨q, hq⟩
  · exact collinear_empty ℝ _
  · rw [collinear_iff_of_mem hq]
    refine ⟨EuclideanSpace.single 1 1, fun p hp => ⟨p 1 - q 1, ?_⟩⟩
    ext i
    fin_cases i <;> simp [h p hp, h q hq]
