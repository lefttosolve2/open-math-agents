import OMAStatements.S_mo_227849
import Mathlib

-- Problem: mo-227849
-- Upstream: https://mathoverflow.net/questions/227849
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.solution : type_of% @OMA.S_mo_227849.main := by
  intro α _ _
  exact Order.embedding_from_countable_to_dense α ℚ
