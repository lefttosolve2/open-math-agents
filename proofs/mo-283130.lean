import OMAStatements.S_mo_283130

theorem OMA.solution : type_of% @OMA.S_mo_283130.main := by
  constructor
  · intro K V W _ _ _ _ _ f n
    exact ⟨fun _ _ => TensorProduct.map_tmul _ _ _ _, fun vs => exteriorPower.map_apply_ιMulti f vs⟩
  · intro K V W _ _ _ _ _ m n b c
    refine ⟨?_, fun f => LinearMap.toMatrix_transpose f⟩
    intro A
    let e := LinearMap.toMatrix b c
    exact ⟨e.symm A, e.apply_symm_apply A, fun f hf => e.injective (hf.trans (e.apply_symm_apply A).symm)⟩
