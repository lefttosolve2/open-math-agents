import OMAStatements.S_mo_132154
import Mathlib

namespace OMA.X_mo_132154

open TensorProduct Module OMA.S_mo_132154

private theorem eval_tmul {K V W : Type} [Field K]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    (v : V) (w : W) (φ : Dual K V) (ψ : Dual K W) :
    evaluate (v ⊗ₜ[K] w) φ ψ = φ v * ψ w := by
  simp [evaluate]

theorem result : type_of% @OMA.S_mo_132154.main := by
  intro K V W _ _ _ _ _ _ _
  let e := TensorProduct.congr (Module.evalEquiv K V) (Module.evalEquiv K W) ≪≫ₗ
    TensorProduct.dualDistribEquiv K (Dual K V) (Dual K W) ≪≫ₗ
    (TensorProduct.lift.equiv (RingHom.id K) (Dual K V) (Dual K W) K).symm
  refine ⟨?_, eval_tmul, ?_⟩
  · change Function.Bijective e
    exact e.bijective
  · intro V' W' _ _ _ _ a b t φ ψ
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul v w => simp [eval_tmul]
    | add u v hu hv => simp [hu, hv]

end OMA.X_mo_132154

theorem OMA.solution : type_of% @OMA.S_mo_132154.main := OMA.X_mo_132154.result
