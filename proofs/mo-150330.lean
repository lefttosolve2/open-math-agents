import OMAStatements.S_mo_150330

namespace OMA.P_mo_150330

theorem solution : type_of% @OMA.S_mo_150330.main := by
  intro t
  have hden : (0 : ℚ) < 2 * t ^ 2 + 3 := by positivity
  have hpos : 0 < (t ^ 2 + 1) / (2 * t ^ 2 + 3) := div_pos (by positivity) hden
  have hlt1 : (t ^ 2 + 1) / (2 * t ^ 2 + 3) < 1 := by
    rw [div_lt_one hden]
    nlinarith [sq_nonneg t]
  refine ⟨hpos, hlt1, fun z hz => ?_⟩
  have h0 : (0 : ℚ) < (z : ℚ) := by linarith
  have h1 : (z : ℚ) < 1 := by linarith
  have h0z : (0 : ℤ) < z := by exact_mod_cast h0
  have h1z : z < 1 := by exact_mod_cast h1
  omega

end OMA.P_mo_150330

theorem OMA.solution : type_of% @OMA.S_mo_150330.main :=
  OMA.P_mo_150330.solution
