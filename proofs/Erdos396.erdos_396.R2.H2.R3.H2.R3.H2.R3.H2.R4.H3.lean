import OMAReductions.R_Erdos396_erdos_396_R2_H2_R3_H2_R3_H2_R3_H2_R4
import Mathlib

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R3_H2_R3_H2_R4.H3 := by
  intro p m hp hpm hlt hband
  let q := m / p
  have hmul : p * q = m := Nat.mul_div_cancel' hpm
  have hqp : q < p := by
    by_contra! hle
    have hsq : p ^ 2 ≤ p * q := by
      rw [sq]
      exact Nat.mul_le_mul_left p hle
    omega
  have h2q : p ≤ 2 * q := by
    have hmul2 : p * (p + 1) ≤ p * (2 * q) := by
      calc p * (p + 1)
          ≤ 2 * m := hband
        _ = 2 * (p * q) := by rw [hmul]
        _ = p * (2 * q) := by ring
    have hp1 : p + 1 ≤ 2 * q := Nat.le_of_mul_le_mul_left hmul2 hp.pos
    omega
  have hid := Nat.choose_mul_factorial_mul_factorial (show q ≤ 2 * q by omega)
  have hsub : 2 * q - q = q := by omega
  rw [hsub, ← Nat.centralBinom_eq_two_mul_choose] at hid
  have hnot_qf : ¬ p ∣ q.factorial := fun hd =>
    absurd ((Nat.Prime.dvd_factorial hp).mp hd) (by omega)
  have hd_2q : p ∣ (2 * q).factorial := (Nat.Prime.dvd_factorial hp).mpr h2q
  rw [← hid] at hd_2q
  rcases hp.dvd_mul.mp hd_2q with hd1 | hqf
  · rcases hp.dvd_mul.mp hd1 with hcb | hqf
    · exact hcb
    · exact (hnot_qf hqf).elim
  · exact (hnot_qf hqf).elim
