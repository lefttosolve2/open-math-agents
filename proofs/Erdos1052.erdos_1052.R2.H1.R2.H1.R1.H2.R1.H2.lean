import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R1_H2_R1

-- Step Erdos1052.erdos_1052.R2.H1.R2.H1.R1.H2.R1.H2: hypothesis H2 of reduction Erdos1052.erdos_1052.R2.H1.R2.H1.R1.H2.R1
-- Credit: @Oceanswave

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R1_H2_R1.H2 := by
  intro p e hp hp2 hcond
  have hp_odd : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two hp2)
  have hpe_mod4 : p ^ e % 4 = 1 := by
    rcases hcond with ⟨k, rfl⟩ | hp4
    · rw [← two_mul, pow_mul, Nat.pow_mod]
      have hsq : p ^ 2 % 4 = 1 := by
        rw [Nat.pow_mod]
        have : p % 4 = 1 ∨ p % 4 = 3 := by omega
        rcases this with h | h <;> simp [h]
      rw [hsq]
      simp
    · rw [Nat.pow_mod, hp4]
      simp
  have h1mod4 : (1 + p ^ e) % 4 = 2 := by omega
  have h2dvd : 2 ^ 1 ∣ 1 + p ^ e := by
    rw [pow_one, Nat.dvd_iff_mod_eq_zero]
    omega
  have h4ndvd : ¬ 2 ^ 2 ∣ 1 + p ^ e := by
    rw [show (2 : ℕ) ^ 2 = 4 by norm_num, Nat.dvd_iff_mod_eq_zero]
    omega
  have hge1 : 1 ≤ (1 + p ^ e).factorization 2 :=
    (Nat.prime_two.pow_dvd_iff_le_factorization (by positivity)).mp h2dvd
  have hlt2 : ¬ 2 ≤ (1 + p ^ e).factorization 2 := fun h =>
    h4ndvd ((Nat.prime_two.pow_dvd_iff_le_factorization (by positivity)).mpr h)
  omega
