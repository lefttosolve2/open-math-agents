import OMAStatements.S_mo_283130

namespace OMA.P_mo_283130

open OMA.S_mo_283130
open scoped TensorProduct Matrix

theorem solution : (∀ (K V W : Type) [Field K] [AddCommGroup V] [AddCommGroup W]
      [Module K V] [Module K W] (f : V →ₗ[K] W) (n : ℕ),
      (∀ v v' : V, TensorProduct.map f f (v ⊗ₜ[K] v') = f v ⊗ₜ[K] f v') ∧
      (∀ vs : Fin n → V,
        exteriorPower.map n f (exteriorPower.ιMulti K n vs) =
          exteriorPower.ιMulti K n (f ∘ vs))) ∧
    (∀ (K V W : Type) [Field K] [AddCommGroup V] [AddCommGroup W]
      [Module K V] [Module K W] (m n : ℕ)
      (b : Module.Basis (Fin m) K V) (c : Module.Basis (Fin n) K W),
      (∀ A : Matrix (Fin n) (Fin m) K, ∃! f : V →ₗ[K] W, LinearMap.toMatrix b c f = A) ∧
      (∀ f : V →ₗ[K] W,
        LinearMap.toMatrix c.dualBasis b.dualBasis (Module.Dual.transpose f) =
          (LinearMap.toMatrix b c f)ᵀ)) := by
  refine ⟨?_, ?_⟩
  · intro K V W _ _ _ _ _ f n
    exact ⟨fun v v' => TensorProduct.map_tmul f f v v',
      fun vs => exteriorPower.map_apply_ιMulti f vs⟩
  · intro K V W _ _ _ _ _ m n b c
    refine ⟨?_, ?_⟩
    · intro A
      refine ⟨(LinearMap.toMatrix b c).symm A, (LinearMap.toMatrix b c).apply_symm_apply A, ?_⟩
      intro f hf
      rw [← hf, (LinearMap.toMatrix b c).symm_apply_apply]
    · intro f
      ext i j
      simp only [LinearMap.toMatrix_apply, Matrix.transpose_apply, Module.Basis.dualBasis_repr,
        Module.Dual.transpose_apply, LinearMap.comp_apply, Module.Basis.dualBasis_apply]

end OMA.P_mo_283130

theorem OMA.solution : type_of% @OMA.S_mo_283130.main := OMA.P_mo_283130.solution
