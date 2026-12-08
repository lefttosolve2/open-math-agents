import OMAStatements.S_mo_417543
import Mathlib

open OMA.S_mo_417543 in
theorem OMA.solution : type_of% @OMA.S_mo_417543.main := by
  intro n F x hd hne g ν
  have hg0 : g x ≠ 0 := norm_ne_zero_iff.2 hne
  have hgd : DifferentiableAt ℝ g x := DifferentiableAt.norm ℝ hd hne
  have hφ : HasFDerivAt (fun y => (g y)⁻¹)
      ((ContinuousLinearMap.toSpanSingleton ℝ (-(g x ^ 2)⁻¹)).comp (fderiv ℝ g x)) x :=
    (hasFDerivAt_inv hg0).comp x hgd.hasFDerivAt
  have hνd : DifferentiableAt ℝ ν x := hφ.differentiableAt.smul hd
  have heq : (fun y => (g y ^ 2)⁻¹ • gradient F y) = fun y => (g y)⁻¹ • ν y := by
    funext y
    simp only [ν, smul_smul]
    rw [pow_two, mul_inv]
  unfold divField
  rw [heq, fderiv_fun_smul hφ.differentiableAt hνd, hφ.fderiv]
  rw [ContinuousLinearMap.toLinearMap_add, map_add, ContinuousLinearMap.toLinearMap_smul, map_smul]
  have hsr : ((((ContinuousLinearMap.toSpanSingleton ℝ (-(g x ^ 2)⁻¹)).comp
      (fderiv ℝ g x)).smulRight (ν x) : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :
      EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) =
      (((ContinuousLinearMap.toSpanSingleton ℝ (-(g x ^ 2)⁻¹)).comp
      (fderiv ℝ g x) : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] ℝ).smulRight
      (ν x) := rfl
  rw [hsr, LinearMap.trace_smulRight]
  simp only [ContinuousLinearMap.coe_coe, ContinuousLinearMap.coe_comp, Function.comp_apply,
    ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
  field_simp
  ring
