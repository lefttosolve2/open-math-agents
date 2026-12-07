import OMAReductions.R_Erdos396_erdos_396_R1_H2_R3_H2_R1_H2_R1_H3_R3_H3_R3

-- Shorter proof: ported from the twin step Erdos396.erdos_396.R1.H2.R3.H2.R1.H2.R1.H3.R3.H3.R1.H2.R3.H1 (identical hypothesis statement).
theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R1_H2_R1_H3_R3_H3_R3.H1 := by
  intro m p hp hpm hm
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨k, rfl⟩ := hpm
  have hk : k ≠ 0 := by rintro rfl; simp at hm
  rw [Nat.mul_div_cancel_left _ hp.pos, padicValNat.mul hp.ne_zero hk, padicValNat_self, add_comm]
