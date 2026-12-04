import OMAStatements.S_mo_366629
open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_366629.main := by
  intro x hx t
  let F : ℝ → ℝ := fun s => ∫ u in (0 : ℝ)..s, x u
  have hF : ∀ s, HasDerivAt F (x s) s := by
    intro s
    exact intervalIntegral.integral_hasDerivAt_right (hx.intervalIntegrable 0 s)
      hx.aestronglyMeasurable.stronglyMeasurableAtFilter hx.continuousAt
  have hFc : Continuous F := continuous_iff_continuousAt.mpr (fun s => (hF s).continuousAt)
  have hq := fun s : ℝ => (hasDerivAt_const s t).sub (hasDerivAt_id s)
  have hb := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (continuous_const.sub continuous_id).continuousOn hFc.continuousOn
    (fun s _ => hq s) (fun s _ => hF s)
    (continuous_const.intervalIntegrable 0 t) (hx.intervalIntegrable 0 t)
  dsimp [F] at hb
  simpa using hb