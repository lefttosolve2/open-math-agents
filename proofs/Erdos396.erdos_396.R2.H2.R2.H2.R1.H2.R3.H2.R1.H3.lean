import OMAReductions.R_Erdos396_erdos_396_R2_H2_R2_H2_R1_H2_R3_H2_R1
import Mathlib

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R1_H2_R3_H2_R1.H3 := by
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
  rw [hdiv]
  have h1 : m ≤ 2 * (n % m) ↔ 1 ≤ (2 * (n % m)) / m := by
    rw [Nat.le_div_iff_mul_le hm, one_mul]
  omega
