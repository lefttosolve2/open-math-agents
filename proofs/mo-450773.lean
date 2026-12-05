import OMAStatements.S_mo_450773

namespace OMA.P_mo_450773

open OMA.S_mo_450773

theorem solution : type_of% @OMA.S_mo_450773.main := by
  intro A _ _ a b c hL hR
  constructor
  · intro x hx
    have hbx : b x ≠ 0 := by
      intro h0
      exact hx (b.injective (by simpa using h0))
    exact a.bijective.comp ((hL (b x) hbx).comp c.bijective)
  · intro y hy
    have hcy : c y ≠ 0 := by
      intro h0
      exact hy (c.injective (by simpa using h0))
    exact a.bijective.comp ((hR (c y) hcy).comp b.bijective)


end OMA.P_mo_450773

theorem OMA.solution : type_of% @OMA.S_mo_450773.main :=
  OMA.P_mo_450773.solution
