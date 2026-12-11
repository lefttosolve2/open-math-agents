import OMAStatements.S_mo_320652

open MeasureTheory Real
open OMA.S_mo_320652

private lemma kernel_eq (f h h₁ : ℝ → ℝ) (hf : Continuous f)
    (hh : ∀ θ, HasDerivAt h (h₁ θ) θ)
    (hh₁ : ∀ θ, HasDerivAt h₁ (f θ - h θ) θ) (θ : ℝ) :
    kernel f θ = h θ - (h₁ 0 * sin θ + h 0 * cos θ) := by
  have hderiv (t : ℝ) :
      HasDerivAt (fun t => h₁ t * sin (θ - t) + h t * cos (θ - t))
        (f t * sin (θ - t)) t := by
    have hsub : HasDerivAt (fun t => θ - t) (-1 : ℝ) t := by
      simpa using (hasDerivAt_id t).const_sub θ
    have hsin : HasDerivAt (fun x => sin (θ - x)) (-cos (θ - t)) t := by
      simpa using hsub.sin
    have hcos : HasDerivAt (fun x => cos (θ - x)) (sin (θ - t)) t := by
      simpa using hsub.cos
    convert ((hh₁ t).mul hsin).add ((hh t).mul hcos) using 1 <;> first | rfl | ring
  rw [kernel, intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => hderiv t)
    ((hf.mul (continuous_sin.comp (continuous_const.sub continuous_id))).intervalIntegrable 0 θ)]
  simp

theorem OMA.solution : type_of% @OMA.S_mo_320652.main := by
  intro f h h₁ hf hh hh₁ hc hs
  have hcont : Continuous h := continuous_iff_continuousAt.mpr fun t => (hh t).continuousAt
  have e : (fun t => kernel f t * f t) = fun t =>
      h t * f t - (h₁ 0 * (sin t * f t) + h 0 * (cos t * f t)) := by
    funext t
    rw [kernel_eq f h h₁ hf hh hh₁]
    ring
  have c₀ : Continuous (fun t => h t * f t) := hcont.mul hf
  have c₁ : Continuous (fun t => h₁ 0 * (sin t * f t)) :=
    continuous_const.mul (continuous_sin.mul hf)
  have c₂ : Continuous (fun t => h 0 * (cos t * f t)) :=
    continuous_const.mul (continuous_cos.mul hf)
  have hi : IntervalIntegrable
      (fun t => h₁ 0 * (sin t * f t) + h 0 * (cos t * f t)) volume 0 (2 * π) :=
    (c₁.add c₂).intervalIntegrable 0 (2 * π)
  rw [supportArea, e, intervalIntegral.integral_sub (c₀.intervalIntegrable 0 (2 * π)) hi,
    intervalIntegral.integral_add (c₁.intervalIntegrable 0 (2 * π))
      (c₂.intervalIntegrable 0 (2 * π)),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hs, hc]
  simp
