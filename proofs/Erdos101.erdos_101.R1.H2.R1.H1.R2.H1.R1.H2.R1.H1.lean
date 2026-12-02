import OMAReductions.R_Erdos101_erdos_101_R1_H2_R1_H1_R2_H1_R1_H2_R1

theorem OMA.solution :
    OMA.R_Erdos101_erdos_101_R1_H2_R1_H1_R2_H1_R1_H2_R1.H1 := by
  intro c S hS
  rcases S.eq_empty_or_nonempty with rfl | ⟨p0, hp0⟩
  · exact collinear_empty (k := ℝ) (P := EuclideanSpace ℝ (Fin 2))
  · refine (collinear_iff_of_mem hp0).2 ?_
    refine ⟨EuclideanSpace.single 1 (1 : ℝ), ?_⟩
    intro p hp
    refine ⟨p 1 - p0 1, ?_⟩
    ext i
    fin_cases i <;>
      simp [EuclideanSpace.single_apply, hS p hp, hS p0 hp0, vadd_eq_add]
