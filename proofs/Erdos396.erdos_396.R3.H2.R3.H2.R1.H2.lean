import OMAReductions.R_Erdos396_erdos_396_R3_H2_R3_H2_R1
import Mathlib

/-!
# Proof of `Erdos396.erdos_396.R3.H2.R3.H2.R1.H2`
-/

open Finset

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R3_H2_R1.H2 := by
  intro p n
  apply Finset.sum_le_sum_of_subset
  intro j hj
  rw [mem_Icc] at hj
  rw [mem_Ico]
  have hlog : Nat.log p (2 * n) ≤ 2 * n := Nat.log_le_self p (2 * n)
  exact ⟨hj.1, by omega⟩
