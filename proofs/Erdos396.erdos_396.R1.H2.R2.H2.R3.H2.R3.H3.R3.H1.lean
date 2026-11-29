import OMAReductions.R_Erdos396_erdos_396_R1_H2_R2_H2_R3_H2_R3_H3_R3
import Mathlib.Data.Nat.Basic

-- Step Erdos396.erdos_396.R1.H2.R2.H2.R3.H2.R3.H3.R3.H1
-- Credit: @BobAlex1234

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R3_H2_R3_H3_R3.H1 := by
  intro n p j hp
  have hq : 0 < p ^ j := Nat.pow_pos hp
  set q := p ^ j
  have hsum : 2 * n = q * (2 * (n / q)) + 2 * (n % q) := by
    calc
      2 * n = 2 * (q * (n / q) + n % q) := by rw [Nat.div_add_mod n q]
      _ = 2 * (q * (n / q)) + 2 * (n % q) := Nat.mul_add _ _ _
      _ = 2 * q * (n / q) + 2 * (n % q) := by rw [Nat.mul_assoc]
      _ = q * 2 * (n / q) + 2 * (n % q) := by rw [Nat.mul_comm 2 q]
      _ = q * (2 * (n / q)) + 2 * (n % q) := by rw [Nat.mul_assoc]
  have hdiv : (2 * n) / q = 2 * (n / q) + (2 * (n % q)) / q := by
    rw [hsum]
    exact Nat.mul_add_div hq (2 * (n / q)) (2 * (n % q))
  rw [hdiv]
  exact Nat.le_add_right _ _
