import OMAStatements.S_mo_132154

/-!
# Proof of MathOverflow 132154 (Tensors as bilinear maps on the dual spaces)

We prove `OMA.S_mo_132154.main`:
1. `evaluate` is bijective when `V` and `W` are finite-dimensional over `K`, as the
   composition of the double-dual tensor isomorphism, `TensorProduct.dualDistribEquiv`,
   and `TensorProduct.lcurry`.
2. On pure tensors, `evaluate (v ⊗ₜ w) φ ψ = φ v * ψ w`.
3. Naturality: `evaluate (TensorProduct.map a b t) φ ψ = evaluate t (φ.comp a) (ψ.comp b)`,
   proved by `TensorProduct.induction_on`.
-/

namespace OMA.P_mo_132154

open Module TensorProduct
open scoped TensorProduct
open OMA.S_mo_132154

private lemma evaluate_tmul {K V W : Type} [Field K]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    (v : V) (w : W) (φ : Dual K V) (ψ : Dual K W) :
    evaluate (K := K) (V := V) (W := W) (v ⊗ₜ[K] w) φ ψ = φ v * ψ w := by
  simp [evaluate, TensorProduct.map_tmul, TensorProduct.lcurry_apply,
    TensorProduct.dualDistrib_apply, Module.Dual.eval_apply]

private lemma lcurry_bijective (K A B : Type) [Field K]
    [AddCommGroup A] [Module K A] [AddCommGroup B] [Module K B] :
    Function.Bijective (TensorProduct.lcurry (RingHom.id K) A B K) := by
  constructor
  · intro f g hfg
    apply TensorProduct.ext'
    intro a b
    have h := LinearMap.congr_fun (LinearMap.congr_fun hfg a) b
    simpa [TensorProduct.lcurry_apply] using h
  · intro F
    refine ⟨TensorProduct.lift F, ?_⟩
    ext a b
    simp [TensorProduct.lcurry_apply, TensorProduct.lift.tmul]

end OMA.P_mo_132154

theorem OMA.solution : type_of% @OMA.S_mo_132154.main := by
  intro K V W _ _ _ _ _ _ _
  refine ⟨?_, ?_, ?_⟩
  · have h1 : Function.Bijective
        (TensorProduct.map (Module.Dual.eval K V) (Module.Dual.eval K W)) := by
      have hev : (TensorProduct.congr (Module.evalEquiv K V) (Module.evalEquiv K W)).toLinearMap =
          TensorProduct.map (Module.Dual.eval K V) (Module.Dual.eval K W) := by
        apply TensorProduct.ext'
        intro v w
        simp [TensorProduct.congr_tmul, Module.evalEquiv_apply]
      rw [← hev]
      exact (TensorProduct.congr (Module.evalEquiv K V) (Module.evalEquiv K W)).bijective
    have h2 : Function.Bijective
        (TensorProduct.dualDistrib K (Module.Dual K V) (Module.Dual K W)) := by
      change Function.Bijective
        (TensorProduct.dualDistribEquiv K (Module.Dual K V) (Module.Dual K W)).toLinearMap
      exact (TensorProduct.dualDistribEquiv K (Module.Dual K V) (Module.Dual K W)).bijective
    have h3 : Function.Bijective
        (TensorProduct.lcurry (RingHom.id K) (Module.Dual K V) (Module.Dual K W) K) :=
      OMA.P_mo_132154.lcurry_bijective K (Module.Dual K V) (Module.Dual K W)
    simpa [OMA.S_mo_132154.evaluate] using h3.comp (h2.comp h1)
  · intro v w φ ψ
    exact OMA.P_mo_132154.evaluate_tmul v w φ ψ
  · intro V' W' _ _ _ _ a b t φ ψ
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul v w =>
      rw [TensorProduct.map_tmul]
      simp [OMA.P_mo_132154.evaluate_tmul]
    | add x y hx hy =>
      simp [map_add, LinearMap.add_apply, hx, hy]
