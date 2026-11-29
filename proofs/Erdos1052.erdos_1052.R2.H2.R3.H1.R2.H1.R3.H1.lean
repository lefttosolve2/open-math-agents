import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H1_R3

-- Step Erdos1052.erdos_1052.R2.H2.R3.H1.R2.H1.R3.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R2.H2.R3.H1.R2.H1.R3
-- Credit: @heftystepon123-bit

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H1_R3.H1 := by
  intro m D hm1 h2ndvd
  have hmf_prime : m.minFac.Prime := Nat.minFac_prime (by omega)
  have hmf_dvd : m.minFac ∣ m := Nat.minFac_dvd m
  have hmf_ne2 : m.minFac ≠ 2 := fun h => h2ndvd (h ▸ hmf_dvd)
  constructor
  · intro hall
    by_contra hle
    exact hall m.minFac hmf_prime hmf_ne2 (by omega) hmf_dvd
  · intro hlt r hr _ hrD hrd
    have hmin := Nat.minFac_le_of_dvd hr.two_le hrd
    omega
