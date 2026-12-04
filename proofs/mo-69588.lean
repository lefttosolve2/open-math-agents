import OMAStatements.S_mo_69588
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_69588.main := by
  intro J x hJ
  constructor
  · intro h
    rcases lt_trichotomy x 0 with hx | hx | hx
    · have h1 : Real.arctan x < 0 := Real.arctan_lt_zero.mpr hx
      nlinarith [mul_nonneg (neg_nonneg.mpr hJ) (neg_nonneg.mpr h1.le)]
    · exact hx
    · have h1 : 0 < Real.arctan x := Real.arctan_pos.mpr hx
      nlinarith [mul_nonneg (neg_nonneg.mpr hJ) h1.le]
  · rintro rfl
    simp
