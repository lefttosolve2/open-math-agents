import OMAStatements.S_mo_262133

namespace OMA.P_mo_262133

theorem solution : type_of% @OMA.S_mo_262133.main := by
  intro N w t hN
  constructor
  · rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
    field_simp [hN']
  · ring

end OMA.P_mo_262133

theorem OMA.solution : type_of% @OMA.S_mo_262133.main :=
  OMA.P_mo_262133.solution
