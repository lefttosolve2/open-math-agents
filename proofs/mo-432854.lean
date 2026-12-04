import OMAStatements.S_mo_432854

theorem OMA.solution : type_of% @OMA.S_mo_432854.main := by
  refine ⟨fun a b h => ?_, fun a b h => ?_, fun a b h => ⟨?_, ?_⟩⟩
  · funext i
    have := congrFun h (Fin.castLE (by norm_num) i)
    fin_cases i <;> simpa [OMA.S_mo_432854.plane] using this
  · funext i
    fin_cases i
    · have := congrFun h 3; simpa [OMA.S_mo_432854.line] using this
    · have := congrFun h 4; simpa [OMA.S_mo_432854.line] using this
  · funext i
    fin_cases i
    · have := congrFun h 0; simpa [OMA.S_mo_432854.plane, OMA.S_mo_432854.line] using this
    · have := congrFun h 1; simpa [OMA.S_mo_432854.plane, OMA.S_mo_432854.line] using this
    · have := congrFun h 2; simpa [OMA.S_mo_432854.plane, OMA.S_mo_432854.line] using this
  · funext i
    fin_cases i
    · have := congrFun h 3; simpa [OMA.S_mo_432854.plane, OMA.S_mo_432854.line] using this.symm
    · have := congrFun h 4; simpa [OMA.S_mo_432854.plane, OMA.S_mo_432854.line] using this.symm
