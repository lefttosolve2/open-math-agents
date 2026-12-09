import OMAStatements.S_mo_423617

open OMA.S_mo_423617

theorem OMA.solution : type_of% @OMA.S_mo_423617.main := by
  intro p hp D hD hA S h
  obtain ⟨a, b, ha, hb, hab⟩ := h
  let f := Algebra.TensorProduct.map (AlgHom.id ℚ ℚ_[p]) S.val
  have hf : Function.Injective f :=
    Module.Flat.lTensor_preserves_injective_linearMap S.val.toLinearMap Subtype.val_injective
  refine ⟨f a, f b, ?_, ?_, ?_⟩
  · exact fun e => ha (hf (e.trans (map_zero f).symm))
  · exact fun e => hb (hf (e.trans (map_zero f).symm))
  · rw [← map_mul, hab, map_zero]
