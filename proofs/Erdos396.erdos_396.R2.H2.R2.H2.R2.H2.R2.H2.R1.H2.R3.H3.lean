import OMAReductions.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R2_H2_R1_H2_R3
import Mathlib

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R2_H2_R1_H2_R3.H3 := by
  intro n p i hp h2ip hin hdvd hnlt h2n
  set c := (n - i) / p
  have hpc : p * c = n - i := Nat.mul_div_cancel' hdvd
  have hn_eq : n = p * c + i := by omega
  have hclt : c < p := by
    have : p * c < p * p := by
      have hsq : p ^ 2 = p * p := pow_two p
      omega
    exact Nat.lt_of_mul_lt_mul_left this
  have h2cge : p ≤ 2 * c := by
    by_contra hlt
    have hle : 2 * c + 1 ≤ p := by omega
    have hsq : p ^ 2 = p * p := pow_two p
    nlinarith
  rw [pow_one, Nat.div_eq_of_lt hclt]
  have hpos : 0 < (2 * c) / p := Nat.div_pos h2cge hp.pos
  omega
