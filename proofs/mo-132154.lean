import OMAStatements.S_mo_132154

open Module TensorProduct
open scoped TensorProduct

theorem OMA.solution : type_of% @OMA.S_mo_132154.main := by
  intro K V W _ _ _ _ _ _ _
  have heval_tmul : ∀ {V₁ W₁ : Type} [AddCommGroup V₁] [Module K V₁] [AddCommGroup W₁] [Module K W₁]
      (v : V₁) (w : W₁) (φ : Dual K V₁) (ψ : Dual K W₁),
      OMA.S_mo_132154.evaluate (v ⊗ₜ[K] w) φ ψ = φ v * ψ w := by
    intro V₁ W₁ _ _ _ _ v w φ ψ
    simp [OMA.S_mo_132154.evaluate, TensorProduct.lcurry_apply, TensorProduct.dualDistrib_apply,
      TensorProduct.map_tmul]
  refine ⟨?_, ?_, ?_⟩
  · -- Bijectivity: composition of 3 linear equivalences
    unfold OMA.S_mo_132154.evaluate
    have h1 : Function.Bijective (TensorProduct.map (Module.Dual.eval K V) (Module.Dual.eval K W)) := by
      have hV : Function.Bijective (Module.Dual.eval K V) := (Module.evalEquiv K V).bijective
      have hW : Function.Bijective (Module.Dual.eval K W) := (Module.evalEquiv K W).bijective
      have hcongr := (TensorProduct.congr (Module.evalEquiv K V) (Module.evalEquiv K W)).bijective
      exact hcongr
    have h2 : Function.Bijective (TensorProduct.dualDistrib K (Dual K V) (Dual K W)) :=
      (TensorProduct.dualDistribEquiv K (Dual K V) (Dual K W)).bijective
    have h3 : Function.Bijective (TensorProduct.lcurry (RingHom.id K) (Dual K V) (Dual K W) K) :=
      (TensorProduct.lift.equiv (RingHom.id K) (Dual K V) (Dual K W) K).symm.bijective
    exact h3.comp (h2.comp h1)
  · intro v w φ ψ
    exact heval_tmul v w φ ψ
  · intro V' W' _ _ _ _ a b t φ ψ
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul v w =>
      rw [TensorProduct.map_tmul, heval_tmul, heval_tmul]
      rfl
    | add x y ihx ihy =>
      simp [map_add, ihx, ihy]
