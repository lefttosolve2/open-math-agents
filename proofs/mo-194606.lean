import OMAStatements.S_mo_194606
import Mathlib

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_194606.main) := by
  intro h
  have h13 := h 13 (by norm_num)
  have hc : (13 - 1 : ℕ) = Nat.count Nat.Prime 41 := by decide +kernel
  rw [hc, Nat.nth_count (by norm_num : Nat.Prime 41)] at h13
  revert h13
  decide +kernel
