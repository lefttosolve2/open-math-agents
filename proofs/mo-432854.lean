import OMAStatements.S_mo_432854

-- Problem: mo-432854
-- Credit: @akeybl (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_432854.main := by
  refine ⟨fun a a' h => ?_, fun b b' h => ?_, fun a b h => ?_⟩
  · funext i
    fin_cases i
    · exact congrFun h 0
    · exact congrFun h 1
    · exact congrFun h 2
  · funext i
    fin_cases i
    · exact congrFun h 3
    · exact congrFun h 4
  · constructor
    · funext i; fin_cases i
      · exact congrFun h 0
      · exact congrFun h 1
      · exact congrFun h 2
    · funext i; fin_cases i
      · exact (congrFun h 3).symm
      · exact (congrFun h 4).symm
