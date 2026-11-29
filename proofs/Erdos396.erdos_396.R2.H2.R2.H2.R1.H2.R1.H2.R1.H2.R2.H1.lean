import OMAReductions.R_Erdos396_erdos_396_R2_H2_R2_H2_R1_H2_R1_H2_R1_H2_R2
import Mathlib

-- Step Erdos396.erdos_396.R2.H2.R2.H2.R1.H2.R1.H2.R1.H2.R2.H1
-- Credit: @dogaozden

open Finset

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R1_H2_R1_H2_R1_H2_R2.H1 := by
  intro q p hp hd
  haveI := Fact.mk hp
  have hpos : 1 ≤ padicValNat p q.centralBinom := one_le_padicValNat_of_dvd (Nat.centralBinom_ne_zero q) hd
  rw [Nat.centralBinom_eq_two_mul_choose,
    padicValNat_choose (b := Nat.log p (2 * q) + 1) (by omega) (Nat.lt_succ_self _),
    show 2 * q - q = q by omega] at hpos
  obtain ⟨j, hj⟩ := Finset.card_pos.mp hpos
  rw [Finset.mem_filter, Finset.mem_Ico] at hj
  exact ⟨j, hj.1.1, by omega⟩

