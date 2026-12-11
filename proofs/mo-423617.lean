import OMAStatements.S_mo_423617

open TensorProduct

theorem OMA.solution : type_of% @OMA.S_mo_423617.main := by
  intro p _ D _ _ S ⟨a, b, ha, hb, hab⟩
  let φ : ℚ_[p] ⊗[ℚ] S →ₐ[ℚ] ℚ_[p] ⊗[ℚ] D :=
    Algebra.TensorProduct.map (AlgHom.id ℚ ℚ_[p]) S.val
  have hinj : Function.Injective φ := by
    have h := Module.Flat.lTensor_preserves_injective_linearMap
      (R := ℚ) (M := ℚ_[p]) S.val.toLinearMap Subtype.val_injective
    exact h
  refine ⟨φ a, φ b, fun h => ha (hinj (by simpa using h)),
    fun h => hb (hinj (by simpa using h)), by rw [← map_mul, hab, map_zero]⟩
