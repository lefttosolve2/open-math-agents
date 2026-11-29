import OMAStatements.S_mo_194606
import Mathlib

open OMA.S_mo_194606

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_194606.main) := by
  intro h
  have hc : Nat.count Nat.Prime 41 = 12 := by
    rw [Nat.count_eq_card_filter_range]
    decide
  have hn : Nat.nth Nat.Prime 12 = 41 := by
    rw [← hc]
    exact Nat.nth_count (by norm_num)
  have h13 := h 13 (by norm_num)
  rw [show 13 - 1 = 12 from rfl, hn] at h13
  revert h13
  unfold primorial
  decide
