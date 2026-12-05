import OMAStatements.S_mo_132154

open Module TensorProduct OMA.S_mo_132154
open scoped TensorProduct

private theorem eval_tmul {K V W : Type} [Field K]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    (v : V) (w : W) (φ : Dual K V) (ψ : Dual K W) :
    evaluate (v ⊗ₜ[K] w) φ ψ = φ v * ψ w := by
  simp [evaluate, TensorProduct.dualDistrib_apply]

theorem OMA.solution : type_of% @OMA.S_mo_132154.main := by
  intro K V W _ _ _ _ _ _ _
  refine ⟨?_, eval_tmul, ?_⟩
  · let e := TensorProduct.congr (Module.evalEquiv K V) (Module.evalEquiv K W)
    let d := TensorProduct.dualDistribEquiv K (Dual K V) (Dual K W)
    have hc : Function.Bijective
        (TensorProduct.lcurry (RingHom.id K) (Dual K V) (Dual K W) K) := by
      constructor
      · intro f g h
        apply TensorProduct.ext'
        intro v w
        exact congrArg (fun x : Dual K V →ₗ[K] Dual K W →ₗ[K] K => x v w) h
      · intro f
        refine ⟨TensorProduct.uncurry (RingHom.id K) _ _ _ f, ?_⟩
        ext v w
        simp
    exact hc.comp (d.bijective.comp e.bijective)
  · intro V' W' _ _ _ _ a b t φ ψ
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul v w => simp [eval_tmul]
    | add x y hx hy =>
      simp only [map_add, LinearMap.add_apply, hx, hy]
