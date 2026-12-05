import OMAStatements.S_mo_471239
import Mathlib

/-!
Part 1: compute both partial derivatives with the quotient rule; with `D = 1 + x^2 + y^2` the curl is
`2 / D^2`. Part 2: with `r = x^2 + y^2 ≠ 0`, the inner denominator is `(1 + r) / r`, and the identity
reduces to `r * r⁻¹ = 1`, used through `linear_combination`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_471239.main := by
  refine ⟨fun x y => ?_, fun x y h0 => ?_⟩
  · have hD : (1 + x^2 + y^2 : ℝ) ≠ 0 := by positivity
    have hd1 : HasDerivAt (fun t : ℝ => 1 + t^2 + y^2) (2 * x) x :=
      (((hasDerivAt_pow 2 x).const_add 1).add_const (y^2)).congr_deriv (by norm_num)
    have hd2 : HasDerivAt (fun t : ℝ => 1 + x^2 + t^2) (2 * y) y :=
      ((hasDerivAt_pow 2 y).const_add (1 + x^2)).congr_deriv (by norm_num)
    have h1 := (hasDerivAt_id' (x := x)).fun_div hd1 hD
    have h2 := (hasDerivAt_neg' (x := y)).fun_div hd2 hD
    show -(deriv (fun t => t / (1 + t^2 + y^2)) x - deriv (fun t => -t / (1 + x^2 + t^2)) y) /
      (2 * Real.pi) = _
    rw [h1.deriv, h2.deriv, div_eq_div_iff (by positivity) (by positivity)]
    linear_combination (-2 * Real.pi) * mul_inv_cancel₀ (pow_ne_zero 2 hD)
  · have hr : x^2 + y^2 ≠ 0 := ne_of_gt h0
    have hden : Real.pi * (1 + (x / (x^2 + y^2))^2 + (-y / (x^2 + y^2))^2)^2 * (x^2 + y^2)^2 ≠ 0 :=
      mul_ne_zero (by positivity) (pow_ne_zero 2 hr)
    have hD : Real.pi * (1 + x^2 + y^2)^2 ≠ 0 := by positivity
    rw [div_mul_div_comm, div_eq_div_iff hden hD]
    linear_combination (Real.pi * ((x^2 + y^2) * (x^2 + y^2)⁻¹ + 1) *
      (2 * (x^2 + y^2) + ((x^2 + y^2) * (x^2 + y^2)⁻¹)^2 + 1)) * mul_inv_cancel₀ hr
