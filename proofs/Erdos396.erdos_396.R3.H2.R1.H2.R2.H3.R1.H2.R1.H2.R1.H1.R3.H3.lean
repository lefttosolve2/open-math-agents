import OMAReductions.R_Erdos396_erdos_396_R3_H2_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R3

theorem OMA.solution :
    OMA.R_Erdos396_erdos_396_R3_H2_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R3.H3 := by
  intro B k u hk hB
  have hfac : k + 1 ≤ B.factorial :=
    le_trans (Nat.self_le_factorial (k + 1)) (Nat.factorial_le hB)
  have htwo : 2 ≤ B.factorial := by
    have : 2 ≤ k + 1 := by omega
    exact le_trans this hfac
  have hsq : B.factorial * 2 ≤ B.factorial ^ (k + 1) := by
    have hexp : 2 ≤ k + 1 := by omega
    calc
      B.factorial * 2 ≤ B.factorial * B.factorial := Nat.mul_le_mul_left _ htwo
      _ = B.factorial ^ 2 := by rw [Nat.pow_two]
      _ ≤ B.factorial ^ (k + 1) :=
        Nat.pow_le_pow_right (Nat.factorial_pos B) hexp
  have hprod : (k + 1) * 2 ≤ B.factorial ^ (k + 1) * (u + 1) := by
    calc
      (k + 1) * 2 ≤ B.factorial * 2 := Nat.mul_le_mul_right _ hfac
      _ ≤ B.factorial ^ (k + 1) := hsq
      _ ≤ B.factorial ^ (k + 1) * (u + 1) :=
        Nat.le_mul_of_pos_right _ (by omega : 0 < u + 1)
  have : k + 1 < B.factorial ^ (k + 1) * (u + 1) := by omega
  omega
