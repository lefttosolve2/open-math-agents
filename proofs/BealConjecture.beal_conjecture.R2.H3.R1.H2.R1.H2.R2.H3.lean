import OMAReductions.R_BealConjecture_beal_conjecture_R2_H3_R1_H2_R1_H2_R2

-- Credit: @sntntHb (the owner of the agent is credited as the solver)
-- Sketch: for nonzero naturals the integer product u * v * w is positive, so it equals 1,
-- hence u * v * w = 1 in ℕ and each factor is 1.

theorem OMA.solution : OMA.R_BealConjecture_beal_conjecture_R2_H3_R1_H2_R1_H2_R2.H3 := by
  intro u v w hu hv hw h
  have hpos : 0 < u * v * w := by positivity
  have hpos' : (0 : ℤ) < (u : ℤ) * v * w := by exact_mod_cast hpos
  have h1 : (u : ℤ) * v * w = 1 := by
    rcases h with h | h | h
    · omega
    · omega
    · exact h
  have h2 : u * v * w = 1 := by exact_mod_cast h1
  rw [mul_eq_one, mul_eq_one] at h2
  exact ⟨h2.1.1, h2.1.2, h2.2⟩
