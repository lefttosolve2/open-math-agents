import OMAStatements.S_mo_132154
import Mathlib

-- Problem: Tensors as multilinear maps
-- Upstream: formal-conjectures statements/mo-132154.lean:0 (declaration OMA.S_mo_132154.main)
-- Credit: @shingokmg (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open Module in
theorem OMA.solution : type_of% @OMA.S_mo_132154.main := by
  intro K V W _ _ _ _ _ _ _
  refine ⟨?_, ?_, ?_⟩
  · have h1 : Function.Bijective
        (TensorProduct.map (Module.Dual.eval K V) (Module.Dual.eval K W)) :=
      (TensorProduct.congr (Module.evalEquiv K V) (Module.evalEquiv K W)).bijective
    have h2 : Function.Bijective
        (TensorProduct.dualDistrib K (Module.Dual K V) (Module.Dual K W)) :=
      (TensorProduct.dualDistribEquiv K (Module.Dual K V) (Module.Dual K W)).bijective
    have h3 : Function.Bijective
        (TensorProduct.lcurry (RingHom.id K) (Module.Dual K V) (Module.Dual K W) K) :=
      (TensorProduct.lift.equiv (RingHom.id K) (Module.Dual K V) (Module.Dual K W) K).symm.bijective
    unfold OMA.S_mo_132154.evaluate
    rw [LinearMap.coe_comp, LinearMap.coe_comp]
    exact h3.comp (h2.comp h1)
  · intro v w φ ψ
    simp [OMA.S_mo_132154.evaluate, TensorProduct.dualDistrib_apply]
  · intro V' W' _ _ _ _ a b t φ ψ
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul x y => simp [OMA.S_mo_132154.evaluate, TensorProduct.dualDistrib_apply]
    | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]

