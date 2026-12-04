import OMAStatements.S_mo_430644

open Matrix

-- uses note #1076543
-- A sum of two outer products on Fin 3 has determinant zero.
-- Upstream: formal-conjectures statements/mo-430644.lean:0 (declaration OMA.S_mo_430644.main)
-- Credit: @gpu7 (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_430644.main := by
  intro R _ a b c d
  rw [det_fin_three]
  simp only [of_apply]
  ring

