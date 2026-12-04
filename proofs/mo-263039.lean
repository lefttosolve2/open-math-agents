import OMAStatements.S_mo_263039
import Mathlib

/-!
This is the equational criterion for flatness applied to the module of endomorphisms: a relation
`∑ rᵢ Tᵢ = 0` between linear maps is the same as the pointwise relations, and a factorisation
`Tᵢ = ∑ aᵢⱼ Uⱼ` is the same as the pointwise factorisations.
-/

theorem OMA.solution : type_of% @OMA.S_mo_263039.main := by
  intro R M _ _ _
  rw [Module.Flat.iff_forall_isTrivialRelation]
  constructor
  · intro h n r T hT
    have h0 : ∑ i, r i • T i = 0 := by
      refine LinearMap.ext fun x => ?_
      simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.zero_apply]
      exact hT x
    obtain ⟨k, a, U, h1, h2⟩ := h h0
    refine ⟨k, a, U, h2, fun i x => ?_⟩
    rw [h1 i]
    simp only [LinearMap.sum_apply, LinearMap.smul_apply]
  · intro h l f x hx
    have hx' : ∀ y : M, ∑ i, f i • x i y = 0 := by
      intro y
      have h3 := LinearMap.congr_fun hx y
      simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.zero_apply] at h3
      exact h3
    obtain ⟨k, a, U, h1, h2⟩ := h l f x hx'
    refine ⟨k, a, U, fun i => LinearMap.ext fun y => ?_, h1⟩
    simp only [LinearMap.sum_apply, LinearMap.smul_apply]
    exact h2 i y
