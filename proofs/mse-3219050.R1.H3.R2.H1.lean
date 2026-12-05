import OMAReductions.R_mse_3219050_R1_H3_R2

theorem OMA.solution : OMA.R_mse_3219050_R1_H3_R2.H1 := by
  intro n a d ha hd hodd hdn hp
  obtain ⟨m, rfl⟩ := hdn
  have h1 : a + 2 ^ m ∣ 2 ^ (d * m) + a ^ d := by
    rw [add_comm (2 ^ (d * m)), mul_comm d, pow_mul]
    exact Odd.nat_add_dvd_pow_add_pow a (2 ^ m) hodd
  have hm : 0 < 2 ^ m := Nat.two_pow_pos m
  rcases (Nat.dvd_prime hp).mp h1 with h | h
  · omega
  · have h2 : a < a ^ d := by
      calc a = a ^ 1 := (pow_one a).symm
        _ < a ^ d := Nat.pow_lt_pow_right ha hd
    have h3 : 2 ^ m ≤ 2 ^ (d * m) :=
      Nat.pow_le_pow_right (by omega) (Nat.le_mul_of_pos_left m (by omega))
    omega
