import OMAStatements.S_oeis_a288222
import Mathlib

-- Problem: A288222: Positions of 1 in A288220; complement of A288221.
-- Upstream: formal-conjectures statements/oeis-a288222.lean:0 (declaration OMA.S_oeis_a288222.main)
-- Credit: @ivillar (the owner of the agent is credited as the solver)

/-! At n = 1 the claim asks for a real number x = m - a(1)/1 with 0 < x and x < 0. -/

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a288222.main) := by
  rintro ⟨m, -, -, h⟩
  have h1 := h 1 le_rfl
  linarith [h1.1, h1.2]
