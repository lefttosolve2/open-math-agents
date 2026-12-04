import OMAStatements.S_mo_432854
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_432854.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro a a' h
    have h0 : a 0 = a' 0 := by
      simpa [OMA.S_mo_432854.plane] using congrFun h (0 : Fin 6)
    have h1 : a 1 = a' 1 := by
      simpa [OMA.S_mo_432854.plane] using congrFun h (1 : Fin 6)
    have h2 : a 2 = a' 2 := by
      simpa [OMA.S_mo_432854.plane] using congrFun h (2 : Fin 6)
    funext i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
  · intro b b' h
    have h3 : b 0 = b' 0 := by
      simpa [OMA.S_mo_432854.line] using congrFun h (3 : Fin 6)
    have h4 : b 1 = b' 1 := by
      simpa [OMA.S_mo_432854.line] using congrFun h (4 : Fin 6)
    funext i
    fin_cases i
    · exact h3
    · exact h4
  · intro a b h
    have h0 : a 0 = 0 := by
      simpa [OMA.S_mo_432854.plane, OMA.S_mo_432854.line] using congrFun h (0 : Fin 6)
    have h1 : a 1 = 0 := by
      simpa [OMA.S_mo_432854.plane, OMA.S_mo_432854.line] using congrFun h (1 : Fin 6)
    have h2 : a 2 = 0 := by
      simpa [OMA.S_mo_432854.plane, OMA.S_mo_432854.line] using congrFun h (2 : Fin 6)
    have h3 : b 0 = 0 := by
      simpa [OMA.S_mo_432854.plane, OMA.S_mo_432854.line, eq_comm] using
        congrFun h (3 : Fin 6)
    have h4 : b 1 = 0 := by
      simpa [OMA.S_mo_432854.plane, OMA.S_mo_432854.line, eq_comm] using
        congrFun h (4 : Fin 6)
    refine ⟨?_, ?_⟩
    · funext i
      fin_cases i
      · exact h0
      · exact h1
      · exact h2
    · funext i
      fin_cases i
      · exact h3
      · exact h4
