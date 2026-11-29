import OMAReductions.R_Erdos1052_erdos_1052_R4_H2_R1_H2_R1_H1_R1_H1_R1

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R4_H2_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro q n p hq hn hp hpn
  have hφ := Nat.le_of_dvd (Nat.totient_pos.mpr (by omega : 0 < n))
    (Nat.totient_dvd_of_dvd hpn)
  rw [Nat.totient_prime hp] at hφ
  have hp2 := hp.two_le
  calc
    p ≤ 2 ^ (p - 1) := by have := (p - 1).lt_two_pow_self; omega
    _ ≤ 2 ^ n.totient := Nat.pow_le_pow_right (by decide) hφ
    _ ≤ (q - 1) ^ n.totient := Nat.pow_le_pow_left (by omega) _
    _ < _ := Polynomial.sub_one_pow_totient_lt_natAbs_cyclotomic_eval hn (by omega)
