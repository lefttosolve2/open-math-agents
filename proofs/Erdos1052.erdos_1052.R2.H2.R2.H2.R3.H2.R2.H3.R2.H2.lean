import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R3_H2_R2_H3_R2

-- Shorter proof: ported from the twin step Erdos1052.erdos_1052.R2.H2.R2.H2.R1.H1.R3.H2.R2.H2 (identical hypothesis statement).
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R3_H2_R2_H3_R2.H2 := by
  rintro p e - - h ⟨j, rfl⟩
  apply (Nat.prime_two.pow_dvd_iff_le_factorization (by positivity)).mp
  have hm : p ^ (2*j+1) % 4 = 3 := by
    simp [← two_mul, pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod, h]
  rw [Nat.dvd_iff_mod_eq_zero]
  norm_num
  omega
