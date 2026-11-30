import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R1_H1_R2_H2_R2
-- Re-wrapped proof: the statement of this step is identical to the merged step Erdos1052.erdos_1052.R1.H2.R1.H1.R2.H1.R1.H2.R3.H2
-- (proofs/Erdos1052.erdos_1052.R1.H2.R1.H1.R2.H1.R1.H2.R3.H2.lean, merged upstream). Only the import and the target name were changed;
-- all credit for the mathematics and the Lean proof goes to the original author.
import Mathlib

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R2.H1.R1.H2.R3.H2
-- Credit: @dogaozden

open Finset
open scoped BigOperators

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R1_H1_R2_H2_R2.H1 := by
  intro p e
  rw [Nat.coprime_add_self_left]
  exact Nat.coprime_one_left _
