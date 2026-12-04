import OMAStatements.S_mo_426988
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_426988.main := by
  intro n φ rows hprime hcover a
  constructor
  · rintro ⟨row, hrow, hh⟩
    exact (hprime row hrow).2.1 a hh
  · rintro ⟨col, hcol, hh⟩
    obtain ⟨row, hrow, hsub⟩ := hcover col hcol
    exact ⟨row, hrow, fun lit hl => hh lit (hsub hl)⟩
