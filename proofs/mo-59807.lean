import OMAStatements.S_mo_59807
import Mathlib

open OMA.S_mo_59807

theorem OMA.solution : type_of% @OMA.S_mo_59807.main := by
  intro K inst
  constructor
  · intro x hx
    refine ⟨x 0 - x 1, ?_⟩
    funext i
    fin_cases i <;> simp <;> ring
  constructor
  · intro t
    refine ⟨![t, 0, -t], ?_, ?_⟩
    · simp
    · funext i
      fin_cases i <;> simp
  · intro h
    have h0 := congrFun h 0
    simpa using h0