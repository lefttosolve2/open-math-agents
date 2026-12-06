import OMAStatements.S_mo_374419
import Mathlib

open scoped TensorProduct in
theorem OMA.solution : type_of% @OMA.S_mo_374419.main := by
  intro A B F M N _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  classical
  let ι := Module.Free.ChooseBasisIndex B F
  let b := Module.Free.chooseBasis B F
  let ψH : (F ⊗[B] (M →ₗ[A] N)) ≃ₗ[A] (ι → (M →ₗ[A] N)) :=
    ((TensorProduct.comm B F (M →ₗ[A] N)).restrictScalars A) ≪≫ₗ
      ((TensorProduct.congr (LinearEquiv.refl B (M →ₗ[A] N)) b.equivFun).restrictScalars A) ≪≫ₗ
      (TensorProduct.piScalarRight B B (M →ₗ[A] N) ι).restrictScalars A
  let ψN : (F ⊗[B] N) ≃ₗ[A] (ι → N) :=
    ((TensorProduct.comm B F N).restrictScalars A) ≪≫ₗ
      ((TensorProduct.congr (LinearEquiv.refl B N) b.equivFun).restrictScalars A) ≪≫ₗ
      (TensorProduct.piScalarRight B B N ι).restrictScalars A
  let Φ : (ι → (M →ₗ[A] N)) ≃ₗ[A] (M →ₗ[A] (ι → N)) :=
    { toFun := fun g => LinearMap.pi g
      invFun := fun h i => (LinearMap.proj i).comp h
      map_add' := fun g g' => by ext; simp
      map_smul' := fun c g => by ext; simp
      left_inv := fun g => by ext; simp
      right_inv := fun h => by ext; simp }
  refine ⟨ψH ≪≫ₗ Φ ≪≫ₗ LinearEquiv.congrRight ψN.symm, ?_⟩
  intro f g m
  change ψN.symm (Φ (ψH (f ⊗ₜ[B] g)) m) = _
  rw [LinearEquiv.symm_apply_eq]
  ext i
  simp [ψH, ψN, Φ]
