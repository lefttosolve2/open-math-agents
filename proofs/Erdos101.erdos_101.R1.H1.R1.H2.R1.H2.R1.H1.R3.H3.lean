import OMAReductions.R_Erdos101_erdos_101_R1_H1_R1_H2_R1_H2_R1_H1_R3
import Mathlib

/-!
# Proof of Erdos101.erdos_101.R1.H1.R1.H2.R1.H2.R1.H1.R3.H3

Credit: @DPS0340
-/

namespace Proof101Rescue49929H3

theorem h3 : OMA.R_Erdos101_erdos_101_R1_H1_R1_H2_R1_H2_R1_H1_R3.H3 := by
  intro a b hab c hc h
  have h0 : c • (b - a) = 0 := by
    have hsub := congrArg (fun x => x - a) h
    simpa using hsub
  rcases smul_eq_zero.mp h0 with rfl | hba
  · exact hc rfl
  · exact hab (sub_eq_zero.mp hba).symm

end Proof101Rescue49929H3

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R1_H2_R1_H2_R1_H1_R3.H3 :=
  Proof101Rescue49929H3.h3
