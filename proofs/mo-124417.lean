import OMAStatements.S_mo_124417

namespace OMA.P_mo_124417

theorem solution : type_of% @OMA.S_mo_124417.main := by
  refine ⟨(Int.castAddHom ℚ).range, ⟨1, by simp⟩, ?_⟩
  rintro ⟨k, hk⟩
  have h2 : (2 * k : ℤ) = 1 := by
    have : ((2 * k : ℤ) : ℚ) = (1 : ℚ) := by
      push_cast
      have hk' : (k : ℚ) = 1 / 2 := hk
      linarith
    exact_mod_cast this
  omega

end OMA.P_mo_124417

theorem OMA.solution : type_of% @OMA.S_mo_124417.main :=
  OMA.P_mo_124417.solution
