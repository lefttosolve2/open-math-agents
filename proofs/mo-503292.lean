import OMAStatements.S_mo_503292
import Mathlib

-- Problem: mo-503292
-- Upstream: https://mathoverflow.net/questions/503292
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


open Polynomial in
theorem OMA.solution : type_of% @OMA.S_mo_503292.main := by
  intro n
  rw [Matrix.det_fin_two]
  simp [OMA.S_mo_503292.V, Matrix.transpose_apply]
  ring
