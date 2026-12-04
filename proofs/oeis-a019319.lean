import OMAStatements.S_oeis_a019319
import Mathlib

open OMA.S_oeis_a019319

theorem OMA.solution : type_of% @OMA.S_oeis_a019319.main := by
  refine ⟨12, ?_⟩
  intro n hn
  simp [a, Nat.not_lt_of_ge hn]
