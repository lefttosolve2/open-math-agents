import OMAReductions.R_Erdos396_erdos_396_R1_H2_R2_H2_R3_H2_R1_H2_R1_H2_R2_H2_R1_H2_R1
import Mathlib

open Finset

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R3_H2_R1_H2_R1_H2_R2_H2_R1_H2_R1.H1 := by
  intro p X hp
  haveI := Fact.mk hp
  rw [Nat.centralBinom_eq_two_mul_choose, Nat.factorization_def _ hp,
    padicValNat_choose (b := Nat.log p (2 * X) + 1) (by omega) (by omega)]
  apply le_of_eq
  congr 1
  ext j
  simp only [mem_filter, mem_Ico, mem_Icc, Nat.lt_succ_iff, two_mul, Nat.add_sub_cancel]
