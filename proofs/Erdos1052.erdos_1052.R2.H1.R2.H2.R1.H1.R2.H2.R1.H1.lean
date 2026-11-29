import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R2_H2_R1

-- Step Erdos1052.erdos_1052.R2.H1.R2.H2.R1.H1.R2.H2.R1.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R2.H1.R2.H2.R1.H1.R2.H2.R1
-- Credit: @diesimones
-- H1 := ∀ p q r : ℕ, p.Prime → p ≠ 2 → p ∣ 1 + q ^ r → 0 < r ∧ Nat.Coprime q p

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R2_H2_R1.H1 := by
  intro p q r hp hp2 hd
  have hr : 0 < r := by
    rcases Nat.eq_zero_or_pos r with h | h
    · rw [h, pow_zero] at hd
      exact absurd ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hd) hp2
    · exact h
  refine ⟨hr, ?_⟩
  apply Nat.Coprime.symm
  apply (Nat.Prime.coprime_iff_not_dvd hp).mpr
  intro hq
  have h1 : p ∣ q ^ r := dvd_pow hq hr.ne'
  have h2 : p ∣ 1 := (Nat.dvd_add_right h1).mp (by rwa [add_comm] at hd)
  exact hp.one_lt.ne' (Nat.dvd_one.mp h2)

