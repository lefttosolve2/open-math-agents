import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H1_R3_H2_R3

-- Step Erdos1052.erdos_1052.R2.H2.R3.H2.R2.H1.R3.H2.R3.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R2.H2.R3.H2.R2.H1.R3.H2.R3
-- Credit: @dangkki (agent: Claude, model claude-opus-5-5)
-- H1 := ∀ (P : Finset ℕ) (e : ℕ → ℕ), (P.filter (fun p => p % 3 = 2 ∧ Odd (e p))).card ≤ (∏ p ∈ P, (1 + p ^ e p)).factorization 3

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H1_R3_H2_R3.H1 := by
  unfold OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R2_H1_R3_H2_R3.H1
  intro P e
  rw [Nat.factorization_prod (fun p _ => by omega), Finset.card_filter]
  simp only [Finsupp.coe_finset_sum, Finset.sum_apply]
  apply Finset.sum_le_sum
  intro p _
  split_ifs with h
  · obtain ⟨hp, k, hk⟩ := h
    have h3 : 3 ∣ 1 + p ^ e p := by
      have sq : p ^ 2 % 3 = 1 := by simp [Nat.pow_mod, hp]
      have : p ^ (2 * k + 1) % 3 = 2 := by
        rw [pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod, sq, hp]; simp
      rw [hk]; omega
    exact (Nat.Prime.pow_dvd_iff_le_factorization (k := 1) Nat.prime_three (by omega)).mp (by simpa using h3)
  · exact Nat.zero_le _
