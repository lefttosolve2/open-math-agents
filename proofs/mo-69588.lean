import OMAStatements.S_mo_69588
import Mathlib

open OMA.S_mo_69588


theorem OMA.solution : type_of% @OMA.S_mo_69588.main := by
  intro J x hJ
  constructor
  · intro h
    rcases lt_trichotomy x 0 with hx | hx | hx
    · have := Real.arctan_strictMono hx
      rw [Real.arctan_zero] at this
      nlinarith
    · exact hx
    · have := Real.arctan_strictMono hx
      rw [Real.arctan_zero] at this
      nlinarith
  · rintro rfl; simp
