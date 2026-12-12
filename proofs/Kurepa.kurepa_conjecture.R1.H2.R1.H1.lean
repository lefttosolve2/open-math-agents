import OMAReductions.R_Kurepa_kurepa_conjecture_R1_H2_R1
import Mathlib.Tactic
-- Step Kurepa.kurepa_conjecture.R1.H2.R1.H1: hypothesis H1 of reduction Kurepa.kurepa_conjecture.R1.H2.R1
-- Credit: @ehsanmok
-- !p = sum over m < p of m! = 0! + 1! + sum over m in [2, p) of m!. If p divides !p then in ZMod p this reads
-- 2 + S = 0, i.e. S = -2, contradicting the hypothesis.

open Kurepa

theorem OMA.solution : OMA.R_Kurepa_kurepa_conjecture_R1_H2_R1.H1 := by
  intro h p hp50 hp hmod
  apply h p hp50 hp
  have h0 : ((left_factorial p : ℕ) : ZMod p) = 0 := by
    rw [ZMod.natCast_eq_zero_iff]
    exact Nat.dvd_of_mod_eq_zero hmod
  unfold left_factorial at h0
  push_cast at h0
  rw [Finset.range_eq_Ico, ← Finset.sum_Ico_consecutive _ (Nat.zero_le 2) hp.two_le] at h0
  simp [Finset.sum_Ico_succ_top] at h0
  linear_combination h0
