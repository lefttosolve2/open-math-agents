import OMAReductions.R_Erdos396_erdos_396_R1_H2_R2_H2_R1_H2_R3_H3_R1_H2_R1_H1_R1
import Mathlib

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R1_H2_R3_H3_R1_H2_R1_H1_R1.H1 := by
  intro n p i hip hin hdiv
  have h0 : (n - i) % p = 0 := Nat.mod_eq_zero_of_dvd hdiv
  calc
    n % p = ((n - i) + i) % p := by rw [Nat.sub_add_cancel hin]
    _ = ((n - i) % p + i % p) % p := Nat.add_mod (n - i) i p
    _ = (0 + i % p) % p := by rw [h0]
    _ = i % p := by simp
    _ = i := Nat.mod_eq_of_lt hip
