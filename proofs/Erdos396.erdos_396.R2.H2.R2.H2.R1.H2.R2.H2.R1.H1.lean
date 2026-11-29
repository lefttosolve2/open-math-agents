import OMAReductions.R_Erdos396_erdos_396_R2_H2_R2_H2_R1_H2_R2_H2_R1

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R1_H2_R2_H2_R1.H1 := by
  intro n p a _ hdigit
  rw [pow_succ, Nat.mod_mul]
  have h := Nat.mul_le_mul_left (p ^ a) hdigit.le
  calc
    p ^ a * p ≤ p ^ a * (2 * ((n / p ^ a) % p)) := h
    _ = 2 * (p ^ a * ((n / p ^ a) % p)) := by ac_rfl
    _ ≤ _ := Nat.mul_le_mul_left 2 (Nat.le_add_left _ _)
