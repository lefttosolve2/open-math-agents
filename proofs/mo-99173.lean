import OMAStatements.S_mo_99173

open scoped TensorProduct in
theorem OMA.solution : type_of% @OMA.S_mo_99173.main := by
  intro F L E _ _ _ _ _ _ _ c
  have h : LinearMap.mulLeft E ((1 : E) ⊗ₜ[F] (c : L)) =
      (LinearMap.mulLeft F (c : L)).baseChange E := by
    apply TensorProduct.AlgebraTensorModule.ext
    intro e l
    simp [LinearMap.baseChange_tmul, Algebra.TensorProduct.tmul_mul_tmul]
  rw [Algebra.norm_apply, Algebra.norm_apply]
  change LinearMap.det (LinearMap.mulLeft E ((1 : E) ⊗ₜ[F] (c : L))) = _
  rw [h, LinearMap.det_baseChange]
  rfl
