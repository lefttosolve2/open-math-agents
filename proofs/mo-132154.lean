import OMAStatements.S_mo_132154
import Mathlib

open OMA.S_mo_132154 TensorProduct Module

theorem OMA.tmul132154 {K V W : Type} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup W]
    [Module K W] (v : V) (w : W) (φ : Dual K V) (ψ : Dual K W) :
    evaluate (v ⊗ₜ[K] w) φ ψ = φ v * ψ w := by
  simp [OMA.S_mo_132154.evaluate]

theorem OMA.nat132154 {K V W V' W' : Type} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] [AddCommGroup V'] [Module K V'] [AddCommGroup W'] [Module K W']
    (a : V →ₗ[K] V') (b : W →ₗ[K] W') (t : V ⊗[K] W) (φ : Dual K V') (ψ : Dual K W') :
    evaluate (TensorProduct.map a b t) φ ψ = evaluate t (φ.comp a) (ψ.comp b) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul v w =>
    rw [TensorProduct.map_tmul, OMA.tmul132154, OMA.tmul132154]
    rfl
  | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]

theorem OMA.bij132154 (K V W : Type) [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] [AddCommGroup W] [Module K W] [FiniteDimensional K W] :
    Function.Bijective (evaluate (K := K) (V := V) (W := W)) := by
  unfold OMA.S_mo_132154.evaluate
  rw [LinearMap.coe_comp, LinearMap.coe_comp]
  refine Function.Bijective.comp ?_ (Function.Bijective.comp ?_ ?_)
  · constructor
    · intro f g h
      refine TensorProduct.ext' fun m n => ?_
      have h1 := congrArg (fun F => F m n) h
      simpa using h1
    · intro g
      refine ⟨TensorProduct.lift g, ?_⟩
      ext m n
      simp
  · exact (TensorProduct.dualDistribEquiv K (Dual K V) (Dual K W)).bijective
  · have h : TensorProduct.map (Dual.eval K V) (Dual.eval K W)
        = (TensorProduct.congr (evalEquiv K V) (evalEquiv K W)).toLinearMap := by
      ext v w
      simp
    rw [h]
    exact LinearEquiv.bijective _

theorem OMA.solution : type_of% @OMA.S_mo_132154.main := by
  intro K V W _ _ _ _ _ _ _
  exact ⟨OMA.bij132154 K V W, fun v w φ ψ => OMA.tmul132154 v w φ ψ,
    fun V' W' _ _ _ _ a b t φ ψ => OMA.nat132154 a b t φ ψ⟩
