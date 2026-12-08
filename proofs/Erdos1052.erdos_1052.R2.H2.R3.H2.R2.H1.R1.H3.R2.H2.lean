import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H1_R1_H3_R2

lemma oma_three_pow_odd_mod_four (k : ℕ) : 3 ^ (2 * k + 1) % 4 = 3 := by
  induction k with
  | zero => norm_num
  | succ n ih =>
    rw [show 2 * (n + 1) + 1 = (2 * n + 1) + 2 by ring, pow_add, Nat.mul_mod, ih]
    norm_num

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H1_R1_H3_R2.H2 := by
  intro p e _ _ hp4 he
  obtain ⟨k, rfl⟩ := he
  have hpk : p ^ (2 * k + 1) % 4 = 3 := by
    rw [Nat.pow_mod, hp4]
    exact oma_three_pow_odd_mod_four k
  have h4 : 2 ^ 2 ∣ 1 + p ^ (2 * k + 1) := by
    apply Nat.dvd_of_mod_eq_zero
    generalize p ^ (2 * k + 1) = x at hpk
    omega
  exact (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two (by positivity)).mp h4
