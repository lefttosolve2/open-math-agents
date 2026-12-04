import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R4_H1_R1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R4_H1_R1.H1 := by
  intro n c b P hc hcop hd
  rw [Nat.mul_assoc] at hd
  have hprod : n ∣ c * P := hcop.dvd_of_dvd_mul_left hd
  have hg := Nat.dvd_gcd (show n ∣ n * P from ⟨P, rfl⟩) hprod
  rw [Nat.gcd_mul_right] at hg
  apply (Nat.div_dvd_iff_dvd_mul (Nat.gcd_dvd_left n c) (Nat.gcd_pos_of_pos_right n hc)).2
  simpa only [Nat.mul_comm] using hg
