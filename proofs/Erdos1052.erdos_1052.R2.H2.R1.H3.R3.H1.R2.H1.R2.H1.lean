import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R3_H1_R2_H1_R2
import Mathlib
-- Adapted for Erdos1052.erdos_1052.R2.H2.R1.H3.R3.H1.R2.H1.R2.H1 from the merged proof proofs/Erdos1052.erdos_1052.R1.H2.R1.H1.R2.H1.R1.H2.R3.H2.lean (same hypothesis, Apache-2.0); credits below are kept.

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R2.H1.R1.H2.R3.H2
-- Credit: @dogaozden

open Finset
open scoped BigOperators

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R3_H1_R2_H1_R2.H1 := by
  intro p e
  rw [Nat.coprime_add_self_left]
  exact Nat.coprime_one_left _
