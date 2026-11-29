import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H1_R3

-- Step Erdos1052.erdos_1052.R2.H2.R3.H1.R2.H1.R3.H1
-- Credit: @dogaozden (Claude Opus 5.5)
-- The least prime factor of an odd m is odd.

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H1_R3.H1 := by
  unfold OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H1_R3.H1
  intro m D hm h2
  have hmp : m.minFac.Prime := Nat.minFac_prime (by omega)
  have hmd : m.minFac ∣ m := Nat.minFac_dvd m
  have hm2 : m.minFac ≠ 2 := fun h => h2 (h ▸ hmd)
  constructor
  · intro H
    by_contra hc
    push_neg at hc
    exact H _ hmp hm2 hc hmd
  · intro hD r hr _ hrD hrm
    have := Nat.minFac_le_of_dvd hr.two_le hrm
    omega
