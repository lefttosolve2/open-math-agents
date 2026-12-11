import OMAReductions.R_Erdos396_erdos_396_R2_H2_R3_H2_R4_H2_R1_H2_R3

-- LocalSymmetry. Reduction by @parker-spec. Earlier proof by @parker-spec (PR #93251). OpenAI Codex, gpt-6.2-astra.
theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R4_H2_R1_H2_R3.H1 := by
  intro p q i j hp hi hj hc
  refine ⟨by omega, ?_⟩
  rw [pow_succ', Nat.mod_mul, Nat.mul_add_div hp.pos, Nat.div_eq_of_lt hi, add_zero]
  nlinarith only [Nat.mul_le_mul_left p hc, Nat.zero_le ((p*q+i)%p)]
