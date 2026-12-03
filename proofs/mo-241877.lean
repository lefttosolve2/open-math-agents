import OMAStatements.S_mo_241877

-- Problem: Acyclic extension of free DGA-modules
-- Upstream: formal-conjectures :0 (declaration OMA.S_mo_241877.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_mo_241877.main := by
  intro M _ d hd
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨a, b⟩
    refine Prod.ext ?_ ?_ <;> simp [OMA.S_mo_241877.coneD, hd]
  · rintro ⟨a, b⟩
    refine Prod.ext ?_ ?_ <;> simp [OMA.S_mo_241877.coneD, OMA.S_mo_241877.coneH]
  · intro x
    refine Prod.ext ?_ ?_ <;> simp [OMA.S_mo_241877.coneD]
