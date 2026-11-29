import OMAStatements.S_oeis_a008780
import Mathlib

open OMA.S_oeis_a008780

theorem OMA.solution : type_of% @OMA.S_oeis_a008780.main := by
  intro n
  unfold a p
  have h5 := Nat.choose_le_succ n 5
  have h4 := Nat.choose_le_succ n 4
  have h3 := Nat.choose_le_succ n 3
  have h2 := Nat.choose_le_succ n 2
  simp only [Nat.succ_eq_add_one] at h5 h4 h3 h2
  omega
