import OMAStatements.S_mo_235798

namespace OMA.P_mo_235798

theorem solution : type_of% @OMA.S_mo_235798.main := by
  intro κ hκ
  constructor
  · rw [one_mul, eq_comm]
    exact Cardinal.mul_eq_right hκ ((Cardinal.nat_lt_aleph0 2).le.trans hκ) (by norm_num)
  · norm_num

end OMA.P_mo_235798

theorem OMA.solution : type_of% @OMA.S_mo_235798.main :=
  OMA.P_mo_235798.solution
