import OMAStatements.S_mo_312145

theorem OMA.solution : type_of% @OMA.S_mo_312145.main := fun A _ _ => ⟨PowerSeries.mk 1, ⟨1 - Polynomial.X,
  by simpa using PowerSeries.mk_one_mul_one_sub_eq_one (S := A)⟩, fun h => not_isNilpotent_one (h 1 le_rfl)⟩
