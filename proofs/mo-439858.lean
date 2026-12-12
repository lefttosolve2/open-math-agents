import OMAStatements.S_mo_439858

theorem OMA.solution : type_of% @OMA.S_mo_439858.main := fun n D e f P hP hrel => ⟨MvPolynomial.rename e P,
  fun h => hP (MvPolynomial.rename_injective e e.injective (by simpa only [map_zero] using h)),
  fun z => by rw [MvPolynomial.eval_rename]; exact hrel z⟩
