import OMAStatements.S_mo_46950

open OMA.S_mo_46950

theorem OMA.solution : type_of% @OMA.S_mo_46950.main := by
  constructor
  · intro R G H _ _ _
    exact ⟨(MonoidAlgebra.mapDomainRingEquiv R (MulEquiv.prodComm (M := G) (N := H))).trans
      MonoidAlgebra.curryRingEquiv⟩
  · intro R G H _ _ _
    refine ⟨AlgEquiv.ofLinearEquiv (MonoidAlgebra.tensorEquiv R).symm ?_ ?_⟩
    · rw [MonoidAlgebra.one_def, Algebra.TensorProduct.one_def,
        MonoidAlgebra.tensorEquiv_symm_single_eq_single_one_tmul]
      rfl
    · apply (AddMonoidHom.map_mul_iff (MonoidAlgebra.tensorEquiv (M := G) (N := H) R).symm.toLinearMap.toAddMonoidHom).2
      ext ⟨g₁, h₁⟩ r₁ ⟨g₂, h₂⟩ r₂
      simp [MonoidAlgebra.tensorEquiv_symm_single_eq_single_one_tmul]
