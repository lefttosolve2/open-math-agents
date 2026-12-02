import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R3_H2_R2_H3_R2
-- Step Erdos1052.erdos_1052.R2.H1.R1.H1.R3.H2.R2.H3.R2.H2
-- Credit: @quenzburn

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R3_H2_R2_H3_R2.H2 := by
  rintro p e hp hp2 h4 ⟨k, rfl⟩
  have h2 : p ^ 2 % 4 = 1 := by rw [Nat.pow_mod, h4]
  have h : p ^ (2 * k + 1) % 4 = 3 := by
    rw [pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod, h2, h4] <;> norm_num
  exact (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two (by omega)).1 (by omega)
