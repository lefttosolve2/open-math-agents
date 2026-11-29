import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H1_R3_H2_R2

-- Step Erdos1052.erdos_1052.R2.H2.R3.H1.R2.H1.R3.H2.R2.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R2.H2.R3.H1.R2.H1.R3.H2.R2
-- Credit: @diesimones
-- H1 := ∀ m D : ℕ, D < m.minFac → Nat.Coprime m D.factorial

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H1_R3_H2_R2.H1 := by
  intro m D hD
  rw [Nat.Coprime, Nat.gcd_comm]
  by_contra h
  obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd h
  have h1 : p ∣ D.factorial := hpd.trans (Nat.gcd_dvd_left _ _)
  have h2 : p ∣ m := hpd.trans (Nat.gcd_dvd_right _ _)
  have h3 : p ≤ D := (Nat.Prime.dvd_factorial hp).mp h1
  have h4 : m.minFac ≤ p := Nat.minFac_le_of_dvd hp.two_le h2
  omega
