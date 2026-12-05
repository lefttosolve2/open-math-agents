import OMAStatements.S_mo_69588

namespace OMA.P_mo_69588

theorem solution : type_of% @OMA.S_mo_69588.main := by
  intro J x hJ
  constructor
  · intro h
    by_contra hx
    rcases lt_or_gt_of_ne hx with hlt | hgt
    · have ha : Real.arctan x < 0 := by
        simpa [Real.arctan_zero] using Real.arctan_strictMono hlt
      have hmul : 0 ≤ J * Real.arctan x := mul_nonneg_of_nonpos_of_nonpos hJ ha.le
      linarith
    · have ha : 0 < Real.arctan x := by
        simpa [Real.arctan_zero] using Real.arctan_strictMono hgt
      have hmul : J * Real.arctan x ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hJ ha.le
      linarith
  · rintro rfl
    simp

end OMA.P_mo_69588

theorem OMA.solution : type_of% @OMA.S_mo_69588.main :=
  OMA.P_mo_69588.solution
