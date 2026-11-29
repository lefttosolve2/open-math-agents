import OMAReductions.R_Erdos101_erdos_101_R1_H2_R2_H2_R2_H2_R3_H3_R1

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R2_H2_R2_H2_R3_H3_R1.H1 := by
  intro c S hS
  rcases S.eq_empty_or_nonempty with h | ⟨q, hq⟩
  · rw [h]; exact collinear_empty _ _
  · rw [collinear_iff_of_mem hq]
    refine ⟨EuclideanSpace.single 1 1, fun p hp => ⟨p 1 - q 1, ?_⟩⟩
    have h1 := hS p hp
    have h2 := hS q hq
    ext i
    fin_cases i <;> (try simp [EuclideanSpace.single_apply]) <;> linarith
