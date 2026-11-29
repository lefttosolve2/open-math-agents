import OMAReductions.R_Erdos396_erdos_396_R2_H2_R3_H2_R1_H3_R1_H2_R1
import Mathlib

-- Step Erdos396.erdos_396.R2.H2.R3.H2.R1.H3.R1.H2.R1.H1
-- Credit: @dogaozden

open Finset

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R1_H3_R1_H2_R1.H1 := by
  intro p r i j hi
  rw [pow_succ]
  constructor
  · intro h
    by_contra hc
    push_neg at hc
    have h3 : (2 * r + 1) * p ≤ p ^ j * p := mul_le_mul_of_nonneg_right hc (Nat.zero_le p)
    nlinarith
  · intro h
    have h3 : p ^ j * p ≤ 2 * r * p := mul_le_mul_of_nonneg_right h (Nat.zero_le p)
    nlinarith

