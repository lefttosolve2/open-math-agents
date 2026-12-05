import OMAStatements.S_mo_269372
import Mathlib
open TensorProduct WithConv
open scoped BigOperators TensorProduct

theorem OMA.solution : type_of% @OMA.S_mo_269372.main := by
  intro k H _ _ _ _ f
  unfold OMA.S_mo_269372.dualCoaction OMA.S_mo_269372.regularComponent
  constructor
  · constructor
    · intro h
      have he := congrArg (dualTensorHomEquiv k H H) h
      simp only [LinearEquiv.apply_symm_apply] at he
      intro x
      have hx := LinearMap.congr_fun he x
      simpa using hx
    · intro h
      apply (dualTensorHomEquiv k H H).injective
      ext x
      simpa using h x
  · constructor
    · intro h g
      ext x
      rw [LinearMap.convMul_apply]
      have heq : g ∘ₗ (TensorProduct.lid k H).toLinearMap ∘ₗ TensorProduct.map f LinearMap.id =
          LinearMap.mul' k k ∘ₗ TensorProduct.map f g := by
        apply TensorProduct.ext'
        intro a b
        simp [LinearMap.mul'_apply]
      change (LinearMap.mul' k k) ((TensorProduct.map f g) (Coalgebra.comul x)) = g 1 * f x
      have hv := congrArg (fun q => q (Coalgebra.comul x)) heq
      simpa [mul_comm] using hv.symm.trans (congrArg g (h x))
    · intro h x
      apply Module.eval_apply_injective k
      ext g
      have heq : g ∘ₗ (TensorProduct.lid k H).toLinearMap ∘ₗ TensorProduct.map f LinearMap.id =
          LinearMap.mul' k k ∘ₗ TensorProduct.map f g := by
        apply TensorProduct.ext'
        intro a b
        simp [LinearMap.mul'_apply]
      have hv := congrArg (fun q => q (Coalgebra.comul x)) heq
      have hh := congrArg (fun q => q x) (h g)
      rw [LinearMap.convMul_apply] at hh
      change (LinearMap.mul' k k) ((TensorProduct.map f g) (Coalgebra.comul x)) = g 1 * f x at hh
      simpa [mul_comm] using hv.trans hh
