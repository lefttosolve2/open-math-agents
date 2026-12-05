import OMAStatements.S_mo_200752

open TensorProduct

lemma OMA.aux_dth {K U : Type} [Field K] [AddCommGroup U] [Module K U]
    {κ : Type} [Fintype κ] (c : Module.Basis κ K U) :
    dualTensorHom K U U (TensorProduct.comm K U (Module.Dual K U) (∑ i, c i ⊗ₜ[K] c.coord i))
      = LinearMap.id := by
  ext u
  simp [map_sum, dualTensorHom_apply, LinearMap.sum_apply, Module.Basis.sum_repr]

lemma OMA.aux_coev {K U : Type} [Field K] [AddCommGroup U] [Module K U] [FiniteDimensional K U]
    {κ : Type} [Fintype κ] (c : Module.Basis κ K U) :
    coevaluation K U 1 = ∑ i, c i ⊗ₜ[K] c.coord i := by
  classical
  rw [coevaluation_apply_one]
  have h1 := OMA.aux_dth c
  have h2 := OMA.aux_dth (Module.Basis.ofVectorSpace K U)
  apply (TensorProduct.comm K U (Module.Dual K U)).injective
  rw [← dualTensorHomEquivOfBasis_symm_cancel_left c
      (TensorProduct.comm K U (Module.Dual K U) (∑ i, c i ⊗ₜ[K] c.coord i)), h1, ← h2,
      dualTensorHomEquivOfBasis_symm_cancel_left]

lemma OMA.aux_contr {K Y U : Type} [Field K] [AddCommGroup Y] [Module K Y]
    [AddCommGroup U] [Module K U] (t : Y ⊗[K] U) (φ : Module.Dual K U) :
    (TensorProduct.rid K Y) (TensorProduct.map LinearMap.id (contractRight K U)
      (TensorProduct.assoc K Y U (Module.Dual K U) (t ⊗ₜ[K] φ))) =
    (TensorProduct.rid K Y) (TensorProduct.map LinearMap.id φ t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul y u => simp [contractRight_apply]
  | add a b ha hb => simp only [TensorProduct.add_tmul, map_add, ha, hb]

theorem OMA.solution : type_of% @OMA.S_mo_200752.main := by
  intro K X Y U _ _ _ _ _ _ _ _ f ι _ b x
  rw [OMA.aux_coev b, TensorProduct.tmul_sum]
  simp only [map_sum, TensorProduct.assoc_symm_tmul, TensorProduct.map_tmul, LinearMap.id_apply,
    OMA.aux_contr]
