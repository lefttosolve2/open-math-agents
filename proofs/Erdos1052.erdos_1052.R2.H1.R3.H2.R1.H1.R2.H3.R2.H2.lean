import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R1_H1_R2_H3_R2

-- Step Erdos1052.erdos_1052.R2.H1.R3.H2.R1.H1.R2.H3.R2.H2: hypothesis H2 of reduction Erdos1052.erdos_1052.R2.H1.R3.H2.R1.H1.R2.H3.R2
-- Credit: @benfavre
-- H2 := ∀ p e : ℕ, p.Prime → p ≠ 2 → p % 4 = 3 → Odd e → 2 ≤ (1 + p ^ e).factorization 2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R1_H1_R2_H3_R2.H2 := by
  intro p e hp hp2 h4 ⟨k, hk⟩
  have hmod : p ^ e % 4 = 3 := by
    subst hk
    rw [pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod, Nat.pow_mod p, h4]
    norm_num
  have h4d : 2 ^ 2 ∣ 1 + p ^ e := by
    apply Nat.dvd_of_mod_eq_zero; norm_num; omega
  exact (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two (by omega)).mp h4d

