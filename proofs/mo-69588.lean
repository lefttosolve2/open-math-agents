import OMAStatements.S_mo_69588
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_69588.main := by
  intro J x hJ
  constructor
  · intro h
    rcases lt_trichotomy x 0 with hx | hx | hx
    · have ha : Real.arctan x < 0 := Real.arctan_lt_zero.mpr hx
      have hprod : 0 ≤ J * Real.arctan x := mul_nonneg_of_nonpos_of_nonpos hJ ha.le
      nlinarith
    · exact hx
    · have ha : 0 < Real.arctan x := Real.arctan_pos.mpr hx
      have hprod : J * Real.arctan x ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hJ ha.le
      nlinarith
  · intro hx
    subst hx
    simp
