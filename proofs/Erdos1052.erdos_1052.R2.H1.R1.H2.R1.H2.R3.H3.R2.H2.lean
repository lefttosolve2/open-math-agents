import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R1_H2_R3_H3_R2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R1_H2_R3_H3_R2.H2 := by
  intro p e _ _ hp4 he
  obtain ⟨k, rfl⟩ := he
  have key : ∀ k : ℕ, 3 ^ (2 * k + 1) % 4 = 3 := by
    intro k
    induction k with
    | zero => norm_num
    | succ n ih =>
      have h9 : 3 ^ (2 * (n + 1) + 1) = 3 ^ (2 * n + 1) * 9 := by ring
      omega
  have hmod : p ^ (2 * k + 1) % 4 = 3 := by
    rw [Nat.pow_mod, hp4, key]
  have h4 : 4 ∣ 1 + p ^ (2 * k + 1) := by omega
  exact (Nat.prime_two.pow_dvd_iff_le_factorization (by positivity)).mp h4
