import OMAStatements.S_mo_249475

-- Problem: Classical Yang-Baxter equation for Lie algebras and Lie superalgebras
-- Upstream: formal-conjectures :0 (declaration OMA.S_mo_249475.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_mo_249475.main := by
  intro A B
  refine ⟨?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [A, B]
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [A, B]
  · intro h
    have h1 := congrFun (congrFun h 1) 1
    simp [A, B] at h1
