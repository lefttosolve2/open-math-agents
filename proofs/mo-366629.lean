import OMAStatements.S_mo_366629

open MeasureTheory intervalIntegral in
theorem OMA.solution : type_of% @OMA.S_mo_366629.main := by
  intro x hx t
  let F (s : ℝ) := ∫ u in (0 : ℝ)..s, x u
  have hF (s : ℝ) : HasDerivAt F (x s) s :=
    integral_hasDerivAt_right (hx.intervalIntegrable _ _) (hx.stronglyMeasurableAtFilter volume _) hx.continuousAt
  have hcont : Continuous F := continuous_iff_continuousAt.2 fun s => (hF s).continuousAt
  have hg (s : ℝ) : HasDerivAt (fun r => t - r) (-1 : ℝ) s :=
    by simpa using (hasDerivAt_id s).const_sub t
  have he := integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (a := (0 : ℝ)) (b := t) (u := fun s => t - s) (v := F)
    (u' := fun _ => -1) (v' := x)
    (continuous_const.sub continuous_id).continuousOn hcont.continuousOn
    (fun s _ => hg s) (fun s _ => hF s)
    (continuous_const.intervalIntegrable 0 t) (hx.intervalIntegrable 0 t)
  simpa [show F 0 = 0 by simp [F], F] using he
