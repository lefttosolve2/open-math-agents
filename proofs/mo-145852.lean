import OMAStatements.S_mo_145852

namespace OMA.P_mo_145852

theorem solution : type_of% @OMA.S_mo_145852.main := by
  intro n x hx
  constructor
  · intro i
    have hpos : 0 < x i := hx i
    field_simp [hpos.ne']
    ring
  · constructor
    · intro h i
      have hpos : 0 < x i := hx i
      have h1 : 1 ≤ 1 / x i := by linarith [h i]
      rwa [le_div_iff₀ hpos, one_mul] at h1
    · intro h i
      have hpos : 0 < x i := hx i
      have h1 : 1 ≤ 1 / x i := (le_div_iff₀ hpos).mpr (by linarith [h i])
      linarith

end OMA.P_mo_145852

theorem OMA.solution : type_of% @OMA.S_mo_145852.main :=
  OMA.P_mo_145852.solution
