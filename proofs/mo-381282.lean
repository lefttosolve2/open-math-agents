import OMAStatements.S_mo_381282
import Mathlib

/-!
Reflection formula for digamma: differentiate Euler's reflection formula
`Gamma w * Gamma (1 - w) = π / sin (π * w)` at `z = x / π` (both sides as functions, uniqueness
of the derivative), then divide by `Gamma z * Gamma (1 - z) = π / sin x`.
-/

open Real in
theorem OMA.solution : type_of% @OMA.S_mo_381282.main := by
  intro x hx
  have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  set z := x / (π : ℂ)
  have hxz : (π : ℂ) * z = x := mul_div_cancel₀ x hpi
  have hrefl : ∀ w : ℂ, Complex.Gamma w * Complex.Gamma (1 - w) = π / Complex.sin (π * w) :=
    Complex.Gamma_mul_Gamma_one_sub
  have hprod : Complex.Gamma z * Complex.Gamma (1 - z) ≠ 0 := by
    rw [hrefl, hxz]
    exact div_ne_zero hpi hx
  have hA : Complex.Gamma z ≠ 0 := left_ne_zero_of_mul hprod
  have hB : Complex.Gamma (1 - z) ≠ 0 := right_ne_zero_of_mul hprod
  have hdA : DifferentiableAt ℂ Complex.Gamma z := by
    apply Complex.differentiableAt_Gamma
    intro m hm
    apply hA
    rw [hm]
    exact Complex.Gamma_neg_nat_eq_zero m
  have hdB : DifferentiableAt ℂ Complex.Gamma (1 - z) := by
    apply Complex.differentiableAt_Gamma
    intro m hm
    apply hB
    rw [hm]
    exact Complex.Gamma_neg_nat_eq_zero m
  have hsub : HasDerivAt (fun w : ℂ => 1 - w) (-1) z := (hasDerivAt_id z).const_sub 1
  have h1 : HasDerivAt (fun w => Complex.Gamma w * Complex.Gamma (1 - w))
      (deriv Complex.Gamma z * Complex.Gamma (1 - z) +
        Complex.Gamma z * (deriv Complex.Gamma (1 - z) * (-1))) z :=
    hdA.hasDerivAt.mul (hdB.hasDerivAt.comp z hsub)
  have hs : HasDerivAt (fun w : ℂ => Complex.sin (π * w)) (Complex.cos (π * z) * (π * 1)) z :=
    (Complex.hasDerivAt_sin (π * z)).comp z ((hasDerivAt_id z).const_mul (π : ℂ))
  have h2 : HasDerivAt (fun w : ℂ => (π : ℂ) / Complex.sin (π * w))
      ((0 * Complex.sin (π * z) - π * (Complex.cos (π * z) * (π * 1))) /
        Complex.sin (π * z) ^ 2) z :=
    (hasDerivAt_const (x := z) (c := (π : ℂ))).fun_div hs (by rw [hxz]; exact hx)
  have heq : (fun w => Complex.Gamma w * Complex.Gamma (1 - w)) =
      fun w : ℂ => (π : ℂ) / Complex.sin (π * w) := funext hrefl
  rw [heq] at h1
  have hd := h1.unique h2
  rw [hxz, eq_div_iff (pow_ne_zero 2 hx)] at hd
  have hval := hrefl z
  rw [hxz, eq_div_iff hx] at hval
  have key : (deriv Complex.Gamma (1 - z) * Complex.Gamma z -
      deriv Complex.Gamma z * Complex.Gamma (1 - z)) * Complex.sin x =
      π * Complex.cos x * (Complex.Gamma z * Complex.Gamma (1 - z)) := by
    apply mul_right_cancel₀ hx
    linear_combination (-1 : ℂ) * hd - (π : ℂ) * Complex.cos x * hval
  have eA : Complex.Gamma z * (Complex.Gamma z)⁻¹ = 1 := mul_inv_cancel₀ hA
  have eB : Complex.Gamma (1 - z) * (Complex.Gamma (1 - z))⁻¹ = 1 := mul_inv_cancel₀ hB
  have eP : (π : ℂ) * (π : ℂ)⁻¹ = 1 := mul_inv_cancel₀ hpi
  rw [Complex.digamma_def, logDeriv_apply, logDeriv_apply, Complex.cot_eq_cos_div_sin,
    eq_div_iff hx]
  linear_combination ((π : ℂ)⁻¹ * (Complex.Gamma z)⁻¹ * (Complex.Gamma (1 - z))⁻¹) * key
    - ((π : ℂ)⁻¹ * Complex.sin x * deriv Complex.Gamma (1 - z) * (Complex.Gamma (1 - z))⁻¹) * eA
    + ((π : ℂ)⁻¹ * Complex.sin x * deriv Complex.Gamma z * (Complex.Gamma z)⁻¹) * eB
    + (Complex.cos x * (Complex.Gamma z * (Complex.Gamma z)⁻¹ *
        (Complex.Gamma (1 - z) * (Complex.Gamma (1 - z))⁻¹))) * eP
    + (Complex.cos x * (Complex.Gamma (1 - z) * (Complex.Gamma (1 - z))⁻¹)) * eA
    + Complex.cos x * eB
