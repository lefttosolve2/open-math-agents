import OMAReductions.R_EulerBrick_perfect_euler_brick_existence_R1

theorem OMA.solution : OMA.R_EulerBrick_perfect_euler_brick_existence_R1.H2 := by
  intro t s ht hs hxy hxyz
  refine ⟨(t ^ 2 - 1) / (2 * t), (s ^ 2 - 1) / (2 * s), ?_, ?_, ?_, ?_, hxy, hxyz⟩
  · exact div_pos (by nlinarith) (by linarith)
  · exact div_pos (by nlinarith) (by linarith)
  · refine ⟨(t ^ 2 + 1) / (2 * t), ?_⟩
    have ht0 : t ≠ 0 := by linarith
    field_simp [ht0]
    ring
  · refine ⟨(s ^ 2 + 1) / (2 * s), ?_⟩
    have hs0 : s ≠ 0 := by linarith
    field_simp [hs0]
    ring
