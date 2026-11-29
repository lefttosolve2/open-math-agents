import OMAReductions.R_Erdos101_erdos_101_R2_H1_R2_H2_R2_H2_R1_H3_R1

-- Step Erdos101.erdos_101.R2.H1.R2.H2.R2.H2.R1.H3.R1.H1: hypothesis H1 of reduction Erdos101.erdos_101.R2.H1.R2.H2.R2.H2.R1.H3.R1
-- Credit: @nickolasnielsen23
-- H1 := ∀ (c : ℝ) (S : Set ℝ²), (∀ p ∈ S, p 0 = c) → Collinear ℝ S

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R2_H1_R2_H2_R2_H2_R1_H3_R1.H1 := by
  intro c S hS
  rcases S.eq_empty_or_nonempty with rfl | ⟨p₀, hp₀⟩
  · exact collinear_empty ℝ _
  · rw [collinear_iff_of_mem hp₀]
    refine ⟨EuclideanSpace.single 1 1, fun p hp => ⟨p 1 - p₀ 1, ?_⟩⟩
    have h0 : p 0 = p₀ 0 := (hS p hp).trans (hS p₀ hp₀).symm
    ext i
    fin_cases i <;> simp [h0]

