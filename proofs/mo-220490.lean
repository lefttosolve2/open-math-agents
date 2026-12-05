import OMAStatements.S_mo_220490

namespace OMA.P_mo_220490

theorem solution : type_of% @OMA.S_mo_220490.main := by
  intro n P Q hP hQ
  have hexp : (P + Q) * (P + Q) = P + Q + (P * Q + Q * P) := by
    rw [add_mul, mul_add, mul_add, hP, hQ]
    abel
  rw [hexp]
  constructor
  · intro h
    exact add_left_cancel (a := P + Q) (by simpa using h)
  · intro h
    rw [h, add_zero]

end OMA.P_mo_220490

theorem OMA.solution : type_of% @OMA.S_mo_220490.main :=
  OMA.P_mo_220490.solution
