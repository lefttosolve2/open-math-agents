import OMAReductions.R_Erdos396_erdos_396_R2_H2_R3_H2_R1
import Mathlib

/-!
# Proof of `Erdos396.erdos_396.R2.H2.R3.H2.R1.H1`
-/

open Finset

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R1.H1 := by
  intro T m E hE hbound
  have hsum := Finset.card_sdiff_add_card_eq_card hE
  rw [Finset.card_range] at hsum
  omega
