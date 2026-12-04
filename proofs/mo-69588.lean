import OMAStatements.S_mo_69588
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_69588.main := by
  intro J x hJ
  constructor
  · intro h
    by_contra hx
    rcases lt_or_gt_of_ne hx with h1 | h1
    · have : Real.arctan x < 0 := by simpa using Real.arctan_strictMono h1
      nlinarith
    · have : 0 < Real.arctan x := by simpa using Real.arctan_strictMono h1
      nlinarith
  · rintro rfl
    simp
