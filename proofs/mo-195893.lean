import OMAStatements.S_mo_195893

-- Problem: Analog of Euler's factoring technique
-- Upstream: formal-conjectures statements/mo-195893.lean:0 (declaration OMA.S_mo_195893.main)
-- Credit: @huddster2000 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_mo_195893.main := by
  intro a b c d
  constructor <;> ring

