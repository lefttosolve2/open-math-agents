import OMAReductions.R_mo_344831_R1
import Mathlib

open OMA.S_mo_344831 MeasureTheory in
theorem OMA.solution : OMA.R_mo_344831_R1.H1 := by
  intro L _ u hu
  have hd : ∀ x, HasDerivAt u (deriv u x) x := fun x =>
    ((hu.differentiable one_ne_zero) x).hasDerivAt
  have hu' : Continuous (deriv u) := hu.continuous_deriv_one
  have hc : Continuous u := hu.continuous
  have e : (fun x : ℝ => Real.tanh (x - L / 2))
      = fun x => Real.sinh (x - L / 2) / Real.cosh (x - L / 2) := by
    funext x; exact Real.tanh_eq_sinh_div_cosh _
  have htc : Continuous (fun x : ℝ => Real.tanh (x - L / 2)) := by
    rw [e]
    exact (Real.continuous_sinh.comp (continuous_id.sub continuous_const)).div
      (Real.continuous_cosh.comp (continuous_id.sub continuous_const))
      (fun x => (Real.cosh_pos _).ne')
  have ht : ∀ x : ℝ, HasDerivAt (fun x : ℝ => Real.tanh (x - L / 2))
      (1 - Real.tanh (x - L / 2) ^ 2) x := by
    intro x
    have hc0 : Real.cosh (x - L / 2) ≠ 0 := (Real.cosh_pos _).ne'
    have h1 : HasDerivAt (fun y : ℝ => y - L / 2) 1 x := (hasDerivAt_id x).sub_const _
    have hs : HasDerivAt (fun y : ℝ => Real.sinh (y - L / 2)) (Real.cosh (x - L / 2) * 1) x :=
      (Real.hasDerivAt_sinh _).comp x h1
    have hch : HasDerivAt (fun y : ℝ => Real.cosh (y - L / 2)) (Real.sinh (x - L / 2) * 1) x :=
      (Real.hasDerivAt_cosh _).comp x h1
    have h : HasDerivAt (fun y : ℝ => Real.sinh (y - L / 2) / Real.cosh (y - L / 2)) _ x :=
      hs.div hch hc0
    rw [e]
    refine h.congr_deriv ?_
    rw [Real.tanh_eq_sinh_div_cosh]
    field_simp
  have hF : ∀ x ∈ Set.uIcc 0 L, HasDerivAt (fun x => Real.tanh (x - L / 2) * (u x * u x))
      ((1 - Real.tanh (x - L / 2) ^ 2) * (u x * u x)
        + Real.tanh (x - L / 2) * (deriv u x * u x + u x * deriv u x)) x :=
    fun x _ => (ht x).mul ((hd x).mul (hd x))
  have hcont : Continuous (fun x => (1 - Real.tanh (x - L / 2) ^ 2) * (u x * u x)
      + Real.tanh (x - L / 2) * (deriv u x * u x + u x * deriv u x)) :=
    ((continuous_const.sub (htc.pow 2)).mul (hc.mul hc)).add
      (htc.mul ((hu'.mul hc).add (hc.mul hu')))
  have key := intervalIntegral.integral_eq_sub_of_hasDerivAt hF (hcont.intervalIntegrable 0 L)
  have i1 : IntervalIntegrable (fun x => (deriv u x) ^ 2 + (u x) ^ 2) volume 0 L :=
    ((hu'.pow 2).add (hc.pow 2)).intervalIntegrable _ _
  have i2 : IntervalIntegrable (fun x => (deriv u x - Real.tanh (x - L / 2) * u x) ^ 2)
      volume 0 L := ((hu'.sub (htc.mul hc)).pow 2).intervalIntegrable _ _
  have hsub := intervalIntegral.integral_sub i1 i2
  have hfun : (fun x => ((deriv u x) ^ 2 + (u x) ^ 2)
        - (deriv u x - Real.tanh (x - L / 2) * u x) ^ 2)
      = fun x => (1 - Real.tanh (x - L / 2) ^ 2) * (u x * u x)
        + Real.tanh (x - L / 2) * (deriv u x * u x + u x * deriv u x) := by
    funext x; ring
  rw [hfun, key] at hsub
  have e1 : L - L / 2 = L / 2 := by ring
  have e2 : (0 : ℝ) - L / 2 = -(L / 2) := by ring
  simp only [e1, e2, Real.tanh_neg] at hsub
  unfold bulk alpha ends defect
  linear_combination -hsub
