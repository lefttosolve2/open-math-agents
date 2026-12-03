import OMAStatements.S_mo_235203

theorem OMA.solution : type_of% @OMA.S_mo_235203.main := by
  refine ⟨?_, ?_⟩
  · intro a
    apply isUnit_iff_ne_zero.mpr
    intro h
    have hre := congrArg Complex.re h
    simp at hre
  · intro z
    constructor
    · intro hz
      by_contra hne
      have hu : IsUnit (-z) := isUnit_iff_ne_zero.mpr (neg_ne_zero.mpr hne)
      have h0 : IsUnit (-z + ((1 : ℝ) : ℂ) * z) := hz 1 (-z) hu
      simp at h0
    · rintro rfl a u hu
      simpa using hu
