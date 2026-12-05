import OMAStatements.S_mo_249475

-- Credit: @cjchaffin

theorem OMA.solution : type_of% @OMA.S_mo_249475.main := by
  intro A B
  refine ⟨?_, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [A, B]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [A, B]
  · intro h; have := congrFun (congrFun h 1) 1; simp [A, B] at this
