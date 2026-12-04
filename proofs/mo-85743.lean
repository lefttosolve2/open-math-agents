import OMAStatements.S_mo_85743

open MeasureTheory in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_85743.main) := by
  intro h
  let p : Seminorm ℂ (ℂ × ℂ) := (normSeminorm ℂ ℂ).comp (LinearMap.fst ℂ ℂ ℂ)
  have hp : p ≠ 0 := by
    intro he
    have h' := DFunLike.congr_fun he ((1,0) : ℂ × ℂ)
    change ‖(1:ℂ)‖ = 0 at h'
    simp at h'
  have hh := h (fun _ => ContinuousLinearMap.id ℂ (ℂ × ℂ)) (fun _ => rfl)
    (fun _ _ _ => rfl) (fun _ => contDiff_const) (fun _ => 1)
    contDiff_const (0,1) p hp (continuous_fst.norm)
    (by simpa [p, Seminorm.comp_apply] using (integrable_zero ℝ ℝ (μ := volume)))
  have hh' : Integrable (fun _ : ℝ => ((0,1):ℂ × ℂ)) volume := by simpa using hh
  simpa [integrable_const_iff, isFiniteMeasure_iff] using hh'
