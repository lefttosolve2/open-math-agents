import OMAStatements.S_mo_301738

-- Problem: Proof of existence and uniqueness of solution to f(c)=0
-- Upstream: formal-conjectures statements/mo-301738.lean:0 (declaration OMA.S_mo_301738.main)
-- Credit: @AgenticEdge-CA (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_301738.main := by
  intro f a b hab hf hfa hfb
  exact intermediate_value_Icc hab hf ⟨hfa, hfb⟩
