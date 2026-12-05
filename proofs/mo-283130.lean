import OMAStatements.S_mo_283130

open scoped TensorProduct Matrix

theorem OMA.solution : type_of% @OMA.S_mo_283130.main := by
  constructor
  · intro K V W _ _ _ _ _ f n
    exact ⟨TensorProduct.map_tmul f f, exteriorPower.map_apply_ιMulti f⟩
  · intro K V W _ _ _ _ _ m n b c
    exact ⟨(LinearMap.toMatrix b c).bijective.existsUnique, LinearMap.toMatrix_transpose⟩
