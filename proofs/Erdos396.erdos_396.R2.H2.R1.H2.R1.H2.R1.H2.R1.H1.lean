import OMAReductions.R_Erdos396_erdos_396_R2_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
# Proof of Erdos396.erdos_396.R2.H2.R1.H2.R1.H2.R1.H2.R1.H1
-/

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n p i hp hi hdvd
  have hpos : 0 < n - i := by omega
  have hple : p ≤ n - i := Nat.le_of_dvd hpos hdvd
  refine ⟨by omega, Nat.div_pos hple hp.pos, (Nat.mul_div_cancel' hdvd).symm⟩
