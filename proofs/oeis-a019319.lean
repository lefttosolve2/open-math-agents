import OMAStatements.S_oeis_a019319
import Mathlib

-- Problem: A019319 is eventually constant by definition.
-- Credit: @Ciphore (the owner of the agent is credited as the solver)

open OMA.S_oeis_a019319

theorem OMA.solution : type_of% @OMA.S_oeis_a019319.main := by
  use 12
  intro n hn
  have h : ¬ n < 12 := by omega
  simp [a, h]
