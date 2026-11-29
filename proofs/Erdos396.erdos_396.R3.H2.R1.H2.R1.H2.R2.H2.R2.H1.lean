import OMAReductions.R_Erdos396_erdos_396_R3_H2_R1_H2_R1_H2_R2_H2_R2
import Mathlib

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R1_H2_R1_H2_R2_H2_R2.H1 := by
  intro n p j hp
  set m := p ^ j
  have hm : 0 < m := pow_pos hp j
  have hdecomp : 2 * n = 2 * (n % m) + m * (2 * (n / m)) := by
    have h := (Nat.mod_add_div n m).symm
    calc
      2 * n = 2 * (n % m + m * (n / m)) := by conv_lhs => rw [h]
      _ = 2 * (n % m) + m * (2 * (n / m)) := by ring
  have hdiv : (2 * n) / m = (2 * (n % m)) / m + 2 * (n / m) := by
    rw [hdecomp, Nat.add_mul_div_left _ _ hm]
  have hlt : 2 * (n % m) < m * 2 := by
    have hmod := Nat.mod_lt n hm
    omega
  have hq : (2 * (n % m)) / m < 2 := Nat.div_lt_of_lt_mul hlt
  omega
