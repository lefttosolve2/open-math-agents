import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1.H1 := by
  intro x p hp hdv
  constructor
  · intro hle
    rw [pow_two]
    calc
      p * p ≤ p * (2 * (x / p)) := Nat.mul_le_mul_left _ hle
      _ = 2 * (p * (x / p)) := Nat.mul_left_comm _ _ _
      _ = 2 * x := by rw [Nat.mul_div_cancel' hdv]
  · intro hsq
    rw [pow_two] at hsq
    have : p * p ≤ p * (2 * (x / p)) := by
      calc
        p * p ≤ 2 * x := hsq
        _ = 2 * (p * (x / p)) := by rw [Nat.mul_div_cancel' hdv]
        _ = p * (2 * (x / p)) := (Nat.mul_left_comm _ _ _).symm
    exact Nat.le_of_mul_le_mul_left this hp
