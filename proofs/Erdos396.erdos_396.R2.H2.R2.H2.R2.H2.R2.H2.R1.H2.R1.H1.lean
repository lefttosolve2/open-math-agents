import OMAReductions.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R2_H2_R1_H2_R1
import Mathlib

-- Step Erdos396.erdos_396.R2.H2.R2.H2.R2.H2.R2.H2.R1.H2.R1.H1
-- Credit: @dogaozden

open Finset
open scoped Classical

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R2_H2_R1_H2_R1.H1 := by
  intro n p i h
  subst h
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · simp
  · have := Nat.div_add_mod n p
    rw [show n - n % p = p * (n / p) by omega, Nat.mul_div_cancel_left _ hp]

