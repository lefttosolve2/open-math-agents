import OMAStatements.S_oeis_a165686

-- Credit: @max-otc (the owner of the agent is credited as the solver)

import Mathlib

namespace OMA

theorem solution : type_of% @OMA.S_oeis_a165686.main := by
  intro k
  exact Int.natCast_nonneg _
  
end OMA
