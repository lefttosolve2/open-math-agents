import OMAReductions.R_Erdos396_erdos_396_R2_H2_R3_H2_R4_H2_R41_H3_R1
import Mathlib

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R4_H2_R41_H3_R1.H1 := by
  intro n p i hip hin hdiv
  have h0 : (n - i) % p = 0 := Nat.dvd_iff_mod_eq_zero.mp hdiv
  calc
    n % p = ((n - i) + i) % p := by rw [Nat.sub_add_cancel hin]
    _ = ((n - i) % p + i % p) % p := by rw [Nat.add_mod]
    _ = (0 + i % p) % p := by rw [h0]
    _ = (i % p) % p := by rw [Nat.zero_add]
    _ = i % p := by rw [Nat.mod_mod]
    _ = i := Nat.mod_eq_of_lt hip
