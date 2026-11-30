import OMAStatements.S_mo_438415
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

-- Problem: h = log(1 + tan²((a+x)/(2b))) - log(2Cb²) solves h'' = C e^h (MathOverflow 438415)
-- Credit: @yhay81
-- With θ = (a+x)/(2b) and 1 + tan² θ = 1/cos² θ: h' = tan θ / b, h'' = 1/(2 b² cos² θ) = C e^h.

namespace OMA.P438415

open OMA.S_mo_438415 Real

theorem hθ (a b y : ℝ) : HasDerivAt (fun y => (a + y) / (2 * b)) (1 / (2 * b)) y :=
  ((hasDerivAt_id y).const_add a).div_const (2 * b)

theorem htan (a b y : ℝ) (hc : cos ((a + y) / (2 * b)) ≠ 0) :
    HasDerivAt (fun y => tan ((a + y) / (2 * b)))
      (1 / cos ((a + y) / (2 * b)) ^ 2 * (1 / (2 * b))) y := by
  have := HasDerivAt.comp y (Real.hasDerivAt_tan hc) (hθ a b y)
  exact this

theorem one_add (t : ℝ) (hc : cos t ≠ 0) : 1 + tan t ^ 2 = 1 / cos t ^ 2 := by
  rw [← Real.inv_one_add_tan_sq hc]; simp

theorem hder (a b C y : ℝ) (hb : b ≠ 0) (hc : cos ((a + y) / (2 * b)) ≠ 0) :
    HasDerivAt (h a b C) (tan ((a + y) / (2 * b)) / b) y := by
  have hpos : 0 < 1 + tan ((a + y) / (2 * b)) ^ 2 := by positivity
  have := (((htan a b y hc).pow 2).const_add 1).log hpos.ne'
  have := this.sub_const (Real.log (2 * C * b ^ 2))
  simp only [Pi.pow_apply] at this
  refine this.congr_deriv ?_
  rw [one_add _ hc]
  have hc2 : cos ((a + y) / (2 * b)) ^ 2 ≠ 0 := pow_ne_zero 2 hc
  field_simp
  ring

end OMA.P438415

open OMA.S_mo_438415 OMA.P438415 Real in
theorem OMA.solution : type_of% @OMA.S_mo_438415.main := by
  intro a b C hb hC x hc
  have hcont : Continuous fun y => cos ((a + y) / (2 * b)) := by fun_prop
  have hev : ∀ᶠ y in nhds x, cos ((a + y) / (2 * b)) ≠ 0 :=
    hcont.continuousAt.eventually_ne hc
  have heq : deriv (h a b C) =ᶠ[nhds x] fun y => tan ((a + y) / (2 * b)) / b := by
    filter_upwards [hev] with y hy
    exact (hder a b C y hb hy).deriv
  rw [heq.deriv_eq, ((htan a b x hc).div_const b).deriv]
  unfold h
  have hpos : 0 < 1 + tan ((a + x) / (2 * b)) ^ 2 := by positivity
  have hK : 0 < 2 * C * b ^ 2 := by positivity
  rw [Real.exp_sub, Real.exp_log hpos, Real.exp_log hK, one_add _ hc]
  have hc2 : cos ((a + x) / (2 * b)) ^ 2 ≠ 0 := pow_ne_zero 2 hc
  field_simp
