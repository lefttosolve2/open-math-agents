import OMAStatements.S_mo_411862

namespace OMA.P_mo_411862

theorem solution : type_of% @OMA.S_mo_411862.main := by
  intro R _ x₁ x₂ x₃ t
  simp only [add_mul, mul_add, sq]
  abel

end OMA.P_mo_411862

theorem OMA.solution : type_of% @OMA.S_mo_411862.main :=
  OMA.P_mo_411862.solution
