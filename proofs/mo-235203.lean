import OMAStatements.S_mo_235203

namespace OMA.P_mo_235203

theorem solution : type_of% @OMA.S_mo_235203.main := by
  constructor
  · intro a
    rw [isUnit_iff_ne_zero]
    intro h0
    have hre := congrArg Complex.re h0
    simp at hre
  · intro z
    constructor
    · intro h
      by_contra hz
      have hu : IsUnit z := isUnit_iff_ne_zero.mpr hz
      have hunit := h (-1 : ℝ) z hu
      have hzero : z + ((-1 : ℝ) : ℂ) * z = 0 := by push_cast; ring
      rw [hzero] at hunit
      exact not_isUnit_zero hunit
    · rintro rfl a u hu
      simpa using hu

end OMA.P_mo_235203

theorem OMA.solution : type_of% @OMA.S_mo_235203.main :=
  OMA.P_mo_235203.solution
