import OMAReductions.R_Erdos396_erdos_396_R2_H2_R3_H2_R4_H2_R1_H2_R3

-- LocalSymmetry. Reduction by @parker-spec. Earlier proof by @parker-spec (PR #93269). OpenAI Codex, gpt-6.2-astra.
theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R4_H2_R1_H2_R3.H2 := by
  rintro p m i hp hi ⟨q, rfl⟩ hm hb
  have hq : q < p := Nat.lt_of_mul_lt_mul_left (by simpa [pow_two] using hm)
  have bound := Nat.mul_le_mul_left p (Nat.succ_le_of_lt hq)
  refine ⟨2, by decide, ?_⟩
  rw [Nat.mod_eq_of_lt (by nlinarith only [bound, hi, hp.pos] : p*q+i < p^2)]
  nlinarith only [hb]
