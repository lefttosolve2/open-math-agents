import OMAStatements.S_mo_321209

open scoped TensorProduct
open LieAlgebra LieModule TensorProduct

theorem OMA.solution : type_of% @OMA.S_mo_321209.main := by
  let L := ℂ × ℂ
  letI : LieRing L := LieRing.ofAssociativeRing
  letI : LieAlgebra ℂ L := LieAlgebra.ofAssociativeAlgebra
  letI : IsLieAbelian L := ⟨fun x y => by
    change x * y - y * x = 0
    rw [mul_comm x y, sub_self]⟩
  refine ⟨L, inferInstance, inferInstance, inferInstance, ?_, ?_⟩
  · intro h
    haveI : IsSemisimple ℂ L := h
    have hb : radical ℂ L = ⊥ := radical_eq_bot
    rw [radical_eq_top_of_isSolvable] at hb
    exact top_ne_bot hb
  · have ht {M N : Type} [AddCommGroup M] [Module ℂ M] [LieRingModule L M]
          [LieModule ℂ L M] [IsTrivial L M] [AddCommGroup N] [Module ℂ N]
          [LieRingModule L N] [LieModule ℂ L N] [IsTrivial L N] :
        IsTrivial L (M ⊗[ℂ] N) := by
      constructor
      intro x a
      induction a using TensorProduct.induction_on with
      | zero => simp
      | tmul m n => simp [LieModule.IsTrivial.trivial]
      | add u v hu hv => simp [lie_add, hu, hv]
    letI : IsTrivial L (L ⊗[ℂ] L) := ht
    letI : IsTrivial L (L ⊗[ℂ] (L ⊗[ℂ] L)) := ht
    rw [(isTrivial_iff_max_triv_eq_top ℂ L _).mp inferInstance]
    change Module.finrank ℂ (⊤ : Submodule ℂ (L ⊗[ℂ] (L ⊗[ℂ] L))) = _
    rw [finrank_top, Module.finrank_tensorProduct, Module.finrank_tensorProduct]
    simp [L, Module.finrank_prod]
