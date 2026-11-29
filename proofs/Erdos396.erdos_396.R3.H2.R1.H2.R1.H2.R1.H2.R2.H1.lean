import OMAReductions.R_Erdos396_erdos_396_R3_H2_R1_H2_R1_H2_R1_H2_R2

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R1_H2_R1_H2_R1_H2_R2.H1 := by
intro n p j hp
  have hq : 0 < p ^ j := pow_pos hp j
  have hdm := Nat.div_add_mod n (p ^ j)
  have hlt := Nat.mod_lt n hq
  have h2 : 2 * n = 2 * (n % p ^ j) + p ^ j * (2 * (n / p ^ j)) := by
    calc 2 * n = 2 * (p ^ j * (n / p ^ j) + n % p ^ j) := by rw [hdm]
      _ = 2 * (n % p ^ j) + p ^ j * (2 * (n / p ^ j)) := by ring
  have h3 : 2 * n / p ^ j = 2 * (n % p ^ j) / p ^ j + 2 * (n / p ^ j) := by
    rw [h2, Nat.add_mul_div_left _ _ hq]
  have h4 : 2 * (n % p ^ j) / p ^ j < 2 := by
    rw [Nat.div_lt_iff_lt_mul hq]
    omega
  omega
