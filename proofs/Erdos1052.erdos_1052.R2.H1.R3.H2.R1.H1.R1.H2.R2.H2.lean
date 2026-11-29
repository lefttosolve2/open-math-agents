import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R1_H1_R1_H2_R2

-- Step Erdos1052.erdos_1052.R2.H1.R3.H2.R1.H1.R1.H2.R2.H2
-- Credit: @brandgoett2001

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R1_H1_R1_H2_R2.H2 := by
  unfold OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R1_H1_R1_H2_R2.H2
  intro p e hp hne h3 he
  obtain ⟨k, rfl⟩ := he
  have hsq : p ^ 2 % 4 = 1 := by rw [Nat.pow_mod, h3]; all_goals norm_num
  have hpe : p ^ (2 * k + 1) % 4 = 3 := by
    rw [pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod, hsq, h3]; all_goals norm_num
  generalize p ^ (2 * k + 1) = y at hpe ⊢
  have h4 : 2 ^ 2 ∣ 1 + y := by norm_num; omega
  exact (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two (by omega)).mp h4
