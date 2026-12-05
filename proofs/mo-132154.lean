import OMAStatements.S_mo_132154
open Module TensorProduct
open scoped TensorProduct
open OMA.S_mo_132154
namespace OMAAux_S_mo_132154

theorem main_aux :
    ∀ (K V W : Type) [Field K]
      [AddCommGroup V] [Module K V] [FiniteDimensional K V]
      [AddCommGroup W] [Module K W] [FiniteDimensional K W],
      Function.Bijective (evaluate (K := K) (V := V) (W := W)) ∧
      (∀ (v : V) (w : W) (φ : Dual K V) (ψ : Dual K W),
        evaluate (v ⊗ₜ[K] w) φ ψ = φ v * ψ w) ∧
      ∀ (V' W' : Type) [AddCommGroup V'] [Module K V'] [AddCommGroup W'] [Module K W']
        (a : V →ₗ[K] V') (b : W →ₗ[K] W') (t : V ⊗[K] W)
        (φ : Dual K V') (ψ : Dual K W'),
        evaluate (TensorProduct.map a b t) φ ψ =
          evaluate t (φ.comp a) (ψ.comp b)  := by
  intro K V W _ _ _ _ _ _ _
  have val : ∀ (V W : Type) [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
      (v : V) (w : W) (φ : Module.Dual K V) (ψ : Module.Dual K W),
      evaluate (v ⊗ₜ[K] w) φ ψ = φ v * ψ w := by
    intro V W _ _ _ _ v w φ ψ
    simp [evaluate, TensorProduct.dualDistrib_apply, Module.Dual.eval_apply]
  refine ⟨?_, val V W, ?_⟩
  · let e1 : V ⊗[K] W ≃ₗ[K] Module.Dual K (Module.Dual K V) ⊗[K] Module.Dual K (Module.Dual K W) :=
      TensorProduct.congr (Module.evalEquiv K V) (Module.evalEquiv K W)
    let e2 := TensorProduct.dualDistribEquiv K (Module.Dual K V) (Module.Dual K W)
    let e3 := (TensorProduct.lift.equiv (RingHom.id K) (Module.Dual K V) (Module.Dual K W) K).symm
    have : ∀ t, evaluate t = e3 (e2 (e1 t)) := fun t => rfl
    have h : Function.Bijective (fun t => e3 (e2 (e1 t))) :=
      e3.bijective.comp (e2.bijective.comp e1.bijective)
    rwa [show (⇑(evaluate (K := K) (V := V) (W := W))) = fun t => e3 (e2 (e1 t)) from funext this]
  · intro V' W' _ _ _ _ a b t φ ψ
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul v w =>
      rw [TensorProduct.map_tmul, val, val]
      rfl
    | add x y hx hy =>
      simp only [map_add, LinearMap.add_apply, hx, hy]
end OMAAux_S_mo_132154

theorem OMA.solution : type_of% @OMA.S_mo_132154.main := by exact @OMAAux_S_mo_132154.main_aux
