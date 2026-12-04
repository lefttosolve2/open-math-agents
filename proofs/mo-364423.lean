import OMAStatements.S_mo_364423

open Matrix

theorem OMA.solution : type_of% @OMA.S_mo_364423.main := by
  intro n A hA x y
  calc
    dotProduct (A.mulVec x) (A.mulVec y)
        = dotProduct (x ᵥ* Aᵀ) (A.mulVec y) := by rw [Matrix.vecMul_transpose]
    _ = dotProduct x (Aᵀ.mulVec (A.mulVec y)) := by rw [← Matrix.dotProduct_mulVec]
    _ = dotProduct x ((Aᵀ * A).mulVec y) := by rw [Matrix.mulVec_mulVec]
    _ = dotProduct x y := by rw [hA, Matrix.one_mulVec]
