import OMAReductions.R_Erdos396_erdos_396_R1_H2_R3_H2_R2_H2_R4_H1_R1_H1_R1
import Mathlib

-- Step Erdos396.erdos_396.R1.H2.R3.H2.R2.H2.R4.H1.R1.H1.R1.H2: hypothesis H2 of reduction Erdos396.erdos_396.R1.H2.R3.H2.R2.H2.R4.H1.R1.H1.R1 (proved)
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

open Finset


theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R2_H2_R4_H1_R1_H1_R1.H2 := by
  intro m p j hp h
  have hj : 1 ≤ j := by
    cases j with
    | zero => simp [Nat.mod_one] at h
    | succ => omega
  rw [Nat.centralBinom_eq_two_mul_choose, two_mul]
  apply Nat.dvd_of_factorization_pos
  rw [Nat.factorization_choose' hp (b := Nat.log p (m + m) + j + 1) (by omega)]
  exact (Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr
    ⟨Finset.mem_Ico.mpr ⟨hj, by omega⟩, by simpa only [two_mul] using h⟩⟩).ne'
