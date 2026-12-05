import OMAStatements.S_mo_432854
import Mathlib

open OMA.S_mo_432854

theorem OMA.solution : type_of% @OMA.S_mo_432854.main := by
  constructor
  · intro a c h
    funext i
    fin_cases i
    all_goals simp_all [plane, line]
  constructor
  · intro b d h
    funext i
    fin_cases i
    all_goals simp_all [plane, line]
  · intro a b h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    have h2 := congrFun h 2
    have h3 := congrFun h 3
    have h4 := congrFun h 4
    constructor
    · funext i
      fin_cases i
      · simpa [plane, line] using h0
      · simpa [plane, line] using h1
      · simpa [plane, line] using h2
    · funext i
      fin_cases i
      · simp_all [plane, line, h4, h3, h2, h1, h0]
      · simp_all [plane, line, h4, h3, h2, h1, h0]
