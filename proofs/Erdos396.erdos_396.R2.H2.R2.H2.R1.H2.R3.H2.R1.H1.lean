import OMAReductions.R_Erdos396_erdos_396_R2_H2_R2_H2_R1_H2_R3_H2_R1

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R1_H2_R3_H2_R1.H1 := by
  intro p q i a hp hi hd
  have hdiv : (p * q + i) / p = q := by
    rw [Nat.mul_add_div (by omega : 0 < p), Nat.div_eq_of_lt hi, Nat.add_zero]
  have hpow : p ^ (a + 2) = p * (p ^ a * p) := by ring
  rw [hpow, Nat.mod_mul, hdiv, Nat.mod_mul (a := p ^ a) (b := p)]
  have hscaled := Nat.mul_le_mul_left (p * p ^ a) hd
  nlinarith only [hscaled, Nat.zero_le ((p * q + i) % p), Nat.zero_le (p * (q % p ^ a))]
