import OMAStatements.S_oeis_a261957

-- Problem: A261957, Barker's g.f. as printed has the wrong sign: its constant coefficient is -1, but a(0) = 1.
-- Credit: @ivillar (the owner of the agent is credited as the solver)

open OMA.S_oeis_a261957 PowerSeries in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a261957.main) := by
  rintro ⟨-, hgf⟩
  have h0 := congrArg constantCoeff hgf
  simp only [map_mul, map_sub, map_add, map_pow, map_one, map_ofNat, constantCoeff_X,
    constantCoeff_mk] at h0
  have e : a 0 = 1 := rfl
  rw [e] at h0
  norm_num at h0
