import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H1_R3

-- Step Erdos1052.erdos_1052.R2.H2.R3.H1.R2.H1.R3.H1
-- Credit: @filandra

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R2_H1_R3.H1 := by
  intro m D hm h2
  constructor
  · intro h
    by_contra hle
    push_neg at hle
    have hmin := Nat.minFac_prime (by omega : m ≠ 1)
    have hdvd := Nat.minFac_dvd m
    have hne2 : m.minFac ≠ 2 := by
      intro hh
      rw [hh] at hdvd
      exact h2 hdvd
    exact h m.minFac hmin hne2 hle hdvd
  · intro h r hr hr2 hrD hrd
    have hle : m.minFac ≤ r := Nat.minFac_le_of_dvd hr.two_le hrd
    omega

