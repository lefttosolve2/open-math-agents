import OMAReductions.R_Bugeaud07_problem_10_7_R1
import Mathlib

/-!
# Bugeaud07.problem_10_7.R1.H2

The reduction file itself proves this hypothesis as `transfer_is_proved`.
-/

theorem OMA.solution : OMA.R_Bugeaud07_problem_10_7_R1.H2 :=
  OMA.R_Bugeaud07_problem_10_7_R1.transfer_is_proved
