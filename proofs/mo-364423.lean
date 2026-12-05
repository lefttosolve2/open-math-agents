import OMAStatements.S_mo_364423

namespace OMA.P_mo_364423

open Matrix

theorem solution : type_of% @OMA.S_mo_364423.main := by
  intro n A hA x y
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, hA,
    Matrix.one_mulVec]

end OMA.P_mo_364423

theorem OMA.solution : type_of% @OMA.S_mo_364423.main :=
  OMA.P_mo_364423.solution
