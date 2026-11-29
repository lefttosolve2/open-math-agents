import OMAReductions.R_Erdos396_erdos_396_R2_H2_R2_H2_R1_H2_R1_H2_R1_H2_R3
import Mathlib.Data.Nat.Basic

-- Step Erdos396.erdos_396.R2.H2.R2.H2.R1.H2.R1.H2.R1.H2.R3.H1
-- Credit: @BobAlex1234

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R1_H2_R1_H2_R1_H2_R3.H1 := by
  intro n p i hip hin hdiv
  have hk : n = i + p * ((n - i) / p) := by
    calc
      n = (n - i) + i := (Nat.sub_add_cancel hin).symm
      _ = (n - i) / p * p + i := by rw [← Nat.div_mul_cancel hdiv]
      _ = i + p * ((n - i) / p) := by
        rw [Nat.mul_comm ((n - i) / p) p]
        exact Nat.add_comm _ _
  rw [hk, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hip]

