import OMAStatements.S_mo_432854
import Mathlib

/-!
Compare coordinates: the first three coordinates of plane a are the entries of a, the coordinates
3 and 4 of line b are the entries of b, and the other coordinates are zero.
-/

theorem OMA.solution : type_of% @OMA.S_mo_432854.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro a a' h
    funext i
    fin_cases i
    · exact congrFun h 0
    · exact congrFun h 1
    · exact congrFun h 2
  · intro b b' h
    funext i
    fin_cases i
    · exact congrFun h 3
    · exact congrFun h 4
  · intro a b h
    refine ⟨?_, ?_⟩
    · funext i
      fin_cases i
      · exact congrFun h 0
      · exact congrFun h 1
      · exact congrFun h 2
    · funext i
      fin_cases i
      · exact (congrFun h 3).symm
      · exact (congrFun h 4).symm
