import OMAStatements.S_mo_426988
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_426988.main := by
  intro n φ rows hrows hcols assignment
  constructor
  · rintro ⟨t, ht, hold⟩
    exact (hrows t ht).2.1 assignment hold
  · rintro ⟨t, ht, hold⟩
    obtain ⟨row, hrow, hsub⟩ := hcols t ht
    exact ⟨row, hrow, fun lit hlit => hold lit (hsub hlit)⟩
