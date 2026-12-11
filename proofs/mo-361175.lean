import OMAStatements.S_mo_361175

open scoped TensorProduct
open OMA.S_mo_361175 in
theorem OMA.solution : type_of% @OMA.S_mo_361175.main := by
  intro A t
  induction t generalizing A with
  | nil => exact ⟨LinearMap.id, fun f a => rfl⟩
  | cons s t ih =>
    obtain ⟨D, hD⟩ := ih s.2
    refine ⟨(TensorProduct.lift (LinearMap.smulRightₗ : (A →ₗ[ℝ] ℝ) →ₗ[ℝ] (s.1 ⊗[ℝ] physical t) →ₗ[ℝ] A →ₗ[ℝ] (s.1 ⊗[ℝ] physical t))) ∘ₗ
      (TensorProduct.map LinearMap.id (TensorProduct.map LinearMap.id (TensorProduct.lift D.flip))) ∘ₗ
      (TensorProduct.map LinearMap.id (TensorProduct.assoc ℝ s.1 s.2 (chain s.2 t)).toLinearMap) ∘ₗ
      (TensorProduct.assoc ℝ (A →ₗ[ℝ] ℝ) (s.1 ⊗[ℝ] s.2) (chain s.2 t)).toLinearMap, D, hD, ?_⟩
    intro f x b z a
    rfl
