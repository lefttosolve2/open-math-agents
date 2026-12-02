import OMAStatements.S_mo_132154
import Mathlib

open Module TensorProduct
open scoped TensorProduct

namespace OMA.S_mo_132154

private lemma evaluate_tmul {K V W : Type} [Field K]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    (v : V) (w : W) (φ : Dual K V) (ψ : Dual K W) :
    evaluate (K := K) (v ⊗ₜ[K] w) φ ψ = φ v * ψ w := by
  simp [evaluate]

private theorem main_proof :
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
          evaluate t (φ.comp a) (ψ.comp b) := by
  intro K V W _ _ _ _ _ _ _
  refine ⟨?_, fun v w φ ψ => evaluate_tmul v w φ ψ, ?_⟩
  · let e1 : V ⊗[K] W ≃ₗ[K] Dual K (Dual K V) ⊗[K] Dual K (Dual K W) :=
      TensorProduct.congr (Module.evalEquiv K V) (Module.evalEquiv K W)
    let e2 : Dual K (Dual K V) ⊗[K] Dual K (Dual K W) ≃ₗ[K] Dual K (Dual K V ⊗[K] Dual K W) :=
      TensorProduct.dualDistribEquiv K (Dual K V) (Dual K W)
    let e3 : Dual K (Dual K V ⊗[K] Dual K W) ≃ₗ[K] (Dual K V →ₗ[K] Dual K W →ₗ[K] K) :=
      (TensorProduct.lift.equiv (RingHom.id K) (Dual K V) (Dual K W) K).symm
    have hcomp : (evaluate (K := K) (V := V) (W := W) :
        V ⊗[K] W → (Dual K V →ₗ[K] Dual K W →ₗ[K] K)) = e3 ∘ e2 ∘ e1 := by
      funext t
      induction t using TensorProduct.induction_on with
      | zero => simp
      | tmul v w =>
        ext φ ψ
        simp [evaluate, e1, e2, e3]
      | add x y hx hy =>
        simp only [map_add, Function.comp_apply] at hx hy ⊢
        rw [hx, hy]
    rw [hcomp]
    exact e3.bijective.comp (e2.bijective.comp e1.bijective)
  · intro V' W' _ _ _ _ a b t φ ψ
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul v w =>
      simp [evaluate_tmul]
    | add x y hx hy =>
      simp only [map_add, LinearMap.add_apply, hx, hy]

end OMA.S_mo_132154

theorem OMA.solution : type_of% @OMA.S_mo_132154.main := OMA.S_mo_132154.main_proof
