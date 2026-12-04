import OMAStatements.S_oeis_a202056
import Mathlib

theorem OMA.solution : type_of% @OMA.S_oeis_a202056.main := by
  intro n h₁ h₈
  have hn : n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 := by
    omega
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    norm_num [OMA.S_oeis_a202056.a202056]
