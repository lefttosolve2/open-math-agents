import OMAStatements.S_mo_364992

namespace OMA.P_mo_364992

theorem solution : type_of% @OMA.S_mo_364992.main := by
  intro d x y hd hd'
  have hpos : 0 < 1 - d ^ 2 / 4 := by nlinarith
  have hsq : Real.sqrt (1 - d ^ 2 / 4) ^ 2 = 1 - d ^ 2 / 4 := Real.sq_sqrt hpos.le
  refine ⟨Real.sqrt_pos.mpr hpos, ?_⟩
  constructor
  · rintro ⟨h1, h2⟩
    have hx : x = d / 2 := by nlinarith
    have hy2 : (y - Real.sqrt (1 - d ^ 2 / 4)) * (y + Real.sqrt (1 - d ^ 2 / 4)) = 0 := by
      nlinarith [hsq, hx]
    rcases mul_eq_zero.mp hy2 with hy | hy
    · exact ⟨hx, Or.inl (by linarith)⟩
    · exact ⟨hx, Or.inr (by linarith)⟩
  · rintro ⟨rfl, rfl | rfl⟩ <;> constructor <;> nlinarith [hsq]

end OMA.P_mo_364992

theorem OMA.solution : type_of% @OMA.S_mo_364992.main :=
  OMA.P_mo_364992.solution
