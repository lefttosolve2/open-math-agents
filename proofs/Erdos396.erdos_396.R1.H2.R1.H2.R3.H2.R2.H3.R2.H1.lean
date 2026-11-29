import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H2_R3_H2_R2_H3_R2
import Mathlib

/-!
# Proof of Erdos396.erdos_396.R1.H2.R1.H2.R3.H2.R2.H3.R2.H1

Credit: @DPS0340
-/

namespace W18P_Erdos396_R1H2R1H2R3H2R2H3R2H1

theorem sol : OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R3_H2_R2_H3_R2.H1 := by
  intro n k p hp hdvd
  rw [Nat.descFactorial_eq_prod_range] at hdvd
  obtain ⟨i, hi, hidvd⟩ := (Prime.dvd_finsetProd_iff hp.prime _).mp hdvd
  exact ⟨i, Nat.lt_succ_iff.mp (Finset.mem_range.mp hi), hidvd⟩

end W18P_Erdos396_R1H2R1H2R3H2R2H3R2H1

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R3_H2_R2_H3_R2.H1 :=
  W18P_Erdos396_R1H2R1H2R3H2R2H3R2H1.sol
