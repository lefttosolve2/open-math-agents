import OMAStatements.S_mo_370427

theorem OMA.solution : type_of% @OMA.S_mo_370427.main := by
  intro f
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨x, ?_, hx⟩
    have : Polynomial.X - Polynomial.C x ∣ f := Polynomial.dvd_iff_isRoot.mpr hx
    obtain ⟨g, hg⟩ := this
    refine ⟨-g.coeff 0, ?_⟩
    rw [hg, Polynomial.mul_coeff_zero]
    simp
  · rintro ⟨k, _, hk⟩
    exact ⟨k, hk⟩
