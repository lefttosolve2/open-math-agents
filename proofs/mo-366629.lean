import OMAStatements.S_mo_366629

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_366629.main := by
  intro x hx t
  let G : ℝ → ℝ := fun s => ∫ u in (0 : ℝ)..s, x u
  have hG_deriv : ∀ s : ℝ, HasDerivAt G (x s) s := fun s =>
    intervalIntegral.integral_hasDerivAt_right (hx.intervalIntegrable 0 s)
      (hx.stronglyMeasurableAtFilter volume (nhds s)) hx.continuousAt
  have hG_cont : Continuous G := continuous_iff_continuousAt.mpr fun s => (hG_deriv s).continuousAt
  let H : ℝ → ℝ := fun s => ∫ u in (0 : ℝ)..s, u * x u
  have hux_cont : Continuous (fun u : ℝ => u * x u) := continuous_id.mul hx
  have hH_deriv : ∀ s : ℝ, HasDerivAt H (s * x s) s := fun s =>
    intervalIntegral.integral_hasDerivAt_right (hux_cont.intervalIntegrable 0 s)
      (hux_cont.stronglyMeasurableAtFilter volume (nhds s)) hux_cont.continuousAt
  let I : ℝ → ℝ := fun s => ∫ u in (0 : ℝ)..s, G u
  have hI_deriv : ∀ s : ℝ, HasDerivAt I (G s) s := fun s =>
    intervalIntegral.integral_hasDerivAt_right (hG_cont.intervalIntegrable 0 s)
      (hG_cont.stronglyMeasurableAtFilter volume (nhds s)) hG_cont.continuousAt
  let F : ℝ → ℝ := fun s => s * G s - H s - I s
  have hF_deriv : ∀ s : ℝ, HasDerivAt F 0 s := by
    intro s
    have h1 : HasDerivAt (fun u => u * G u) (1 * G s + s * x s) s :=
      (hasDerivAt_id s).mul (hG_deriv s)
    exact ((h1.sub (hH_deriv s)).sub (hI_deriv s)).congr_deriv (by ring)
  have hF_eq : F t = F 0 :=
    is_const_of_deriv_eq_zero (fun s => (hF_deriv s).differentiableAt)
      (fun s => (hF_deriv s).deriv) t 0
  have hF0 : F 0 = 0 := by
    simp [F, G, H, I]
  have hFt : t * G t - H t = I t := by linarith
  have hsplit : (∫ s in (0 : ℝ)..t, (t - s) * x s) = t * G t - H t := by
    have hrew : (fun s => (t - s) * x s) = fun s => t * x s - s * x s := by
      funext s; ring
    rw [hrew, intervalIntegral.integral_sub ((hx.const_mul t).intervalIntegrable 0 t)
      (hux_cont.intervalIntegrable 0 t), intervalIntegral.integral_const_mul]
  rw [hsplit, hFt]
