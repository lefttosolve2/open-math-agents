import OMAStatements.S_mo_314219

-- Problem: MO 314219, the Euler-number binomial identity for m ∈ {2,3,4} and n < 8.
-- Credit: @Qinggao1729 (the owner of the agent is credited as the solver)
-- A finite integer computation.

open OMA.S_mo_314219

theorem OMA.solution : type_of% @OMA.S_mo_314219.main := by
  decide +kernel
