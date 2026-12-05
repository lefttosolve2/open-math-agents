import OMAStatements.S_mo_432854

namespace OMA.P_mo_432854

open OMA.S_mo_432854

/-- Two coordinate subspaces of `ℂ⁶` spanned by `Fin 3` and `Fin 2` are embedded injectively
and meet only at `0`. -/
theorem solution_main : type_of% @OMA.S_mo_432854.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro a₁ a₂ h
    ext i
    fin_cases i
    · have h0 := congrFun h 0
      simpa [plane] using h0
    · have h1 := congrFun h 1
      simpa [plane] using h1
    · have h2 := congrFun h 2
      simpa [plane] using h2
  · intro b₁ b₂ h
    ext i
    fin_cases i
    · have h3 := congrFun h 3
      simpa [line] using h3
    · have h4 := congrFun h 4
      simpa [line] using h4
  · intro a b h
    constructor
    · ext i
      fin_cases i
      · have h0 := congrFun h 0
        simpa [plane, line] using h0
      · have h1 := congrFun h 1
        simpa [plane, line] using h1
      · have h2 := congrFun h 2
        simpa [plane, line] using h2
    · ext i
      fin_cases i
      · have h3 := congrFun h 3
        simpa [plane, line] using h3.symm
      · have h4 := congrFun h 4
        simpa [plane, line] using h4.symm

end OMA.P_mo_432854

theorem OMA.solution : type_of% @OMA.S_mo_432854.main :=
  OMA.P_mo_432854.solution_main
