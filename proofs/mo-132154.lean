import OMAStatements.S_mo_132154
import Mathlib

open Module in
theorem OMA.solution : type_of% @OMA.S_mo_132154.main := by
  intro K V W _ _ _ _ _ _ _
  refine ⟨?_, ?_, ?_⟩
  · unfold OMA.S_mo_132154.evaluate
    simp only [LinearMap.coe_comp]
    refine Function.Bijective.comp ?_ (Function.Bijective.comp ?_ ?_)
    · exact (TensorProduct.lift.equiv (RingHom.id K) (Dual K V) (Dual K W) K).symm.bijective
    · exact (TensorProduct.dualDistribEquiv K (Dual K V) (Dual K W)).bijective
    · exact (TensorProduct.congr (Module.evalEquiv K V) (Module.evalEquiv K W)).bijective
  · intro v w φ ψ
    simp [OMA.S_mo_132154.evaluate]
  · intro V' W' _ _ _ _ a b t φ ψ
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul x y => simp [OMA.S_mo_132154.evaluate]
    | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
