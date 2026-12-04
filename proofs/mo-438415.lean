import OMAStatements.S_mo_438415
import Mathlib

open OMA.S_mo_438415

theorem OMA.solution : type_of% @OMA.S_mo_438415.main := by
  intro a b C hb hC x hx
  let θ (y : ℝ) := (a + y) / (2 * b)
  have hθ (y : ℝ) : HasDerivAt θ (1 / (2 * b)) y := by
    simpa [θ] using ((hasDerivAt_id y).const_add a).div_const (2 * b)
  have htan (y : ℝ) (hy : Real.cos (θ y) ≠ 0) :
      HasDerivAt (fun z => Real.tan (θ z))
        ((1 / Real.cos (θ y) ^ 2) * (1 / (2 * b))) y :=
    (Real.hasDerivAt_tan hy).comp y (hθ y)
  have hsec (y : ℝ) (hy : Real.cos (θ y) ≠ 0) :
      1 / Real.cos (θ y) ^ 2 = 1 + Real.tan (θ y) ^ 2 := by
    apply (div_eq_iff (pow_ne_zero _ hy)).2
    rw [Real.one_add_tan_sq_mul_cos_sq_eq_one hy]
  have hfirst (y : ℝ) (hy : Real.cos (θ y) ≠ 0) :
      deriv (h a b C) y = Real.tan (θ y) / b := by
    have hpos : 0 < 1 + Real.tan (θ y) ^ 2 := by positivity
    have hh := ((((htan y hy).pow 2).const_add 1).log hpos.ne').sub_const
      (Real.log (2 * C * b ^ 2))
    have hvalue : (2 * Real.tan (θ y) ^ 1 *
        ((1 / Real.cos (θ y) ^ 2) * (1 / (2 * b)))) / (1 + Real.tan (θ y) ^ 2) =
          Real.tan (θ y) / b := by
      rw [hsec y hy]
      field_simp [hb, hpos.ne']
      <;> ring
    exact hh.deriv.trans hvalue
  have hcont : ContinuousAt (fun y => Real.cos (θ y)) x := by dsimp [θ]; fun_prop
  have hEv : deriv (h a b C) =ᶠ[nhds x] (fun y => Real.tan (θ y) / b) := by
    filter_upwards [hcont.eventually_ne hx] with y hy
    exact hfirst y hy
  rw [hEv.deriv_eq, ((htan x hx).div_const b).deriv, hsec x hx]
  have hnum : 0 < 1 + Real.tan (θ x) ^ 2 := by positivity
  have hden : 0 < 2 * C * b ^ 2 := by positivity
  change ((1 + Real.tan (θ x) ^ 2) * (1 / (2 * b))) / b =
    C * Real.exp (Real.log (1 + Real.tan (θ x) ^ 2) - Real.log (2 * C * b ^ 2))
  rw [Real.exp_sub, Real.exp_log hnum, Real.exp_log hden]
  field_simp [hb, hC.ne']
