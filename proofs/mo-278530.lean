import OMAStatements.S_mo_278530

open MeasureTheory Filter
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_278530.main := by
  intro α E _ _ _ _ μ _ f s h
  have hu := Metric.tendstoUniformly_iff.mp h 1 one_pos
  have hlim : ∀ x, Tendsto (fun n => s n x) atTop (𝓝 (f x)) := fun x => h.tendsto_at x
  have hmeas : AEStronglyMeasurable f μ :=
    aestronglyMeasurable_of_tendsto_ae atTop
      (fun n => (s n).aestronglyMeasurable) (Eventually.of_forall hlim)
  obtain ⟨N, hN⟩ := hu.exists
  have hfi : Integrable f μ := by
    refine Integrable.mono' (g := fun x => ‖s N x‖ + 1)
      (((s N).integrable_of_isFiniteMeasure).norm.add (integrable_const 1)) hmeas ?_
    refine Eventually.of_forall (fun x => ?_)
    have := hN x
    rw [dist_eq_norm] at this
    have h2 := norm_le_norm_add_norm_sub' (f x) (s N x)
    have h3 : ‖f x - s N x‖ = ‖s N x - f x‖ := norm_sub_rev _ _
    linarith
  refine ⟨hfi, ?_⟩
  have heq : (fun n => (s n).integral μ) = fun n => ∫ x, s n x ∂μ := by
    funext n
    exact SimpleFunc.integral_eq_integral _ ((s n).integrable_of_isFiniteMeasure)
  rw [heq]
  refine tendsto_integral_filter_of_dominated_convergence (fun x => ‖f x‖ + 1)
    (Eventually.of_forall fun n => (s n).aestronglyMeasurable) ?_
    (hfi.norm.add (integrable_const 1)) (Eventually.of_forall hlim)
  filter_upwards [hu] with n hn
  refine Eventually.of_forall (fun x => ?_)
  have := hn x
  rw [dist_eq_norm] at this
  have h2 := norm_le_norm_add_norm_sub' (s n x) (f x)
  have h3 : ‖s n x - f x‖ = ‖f x - s n x‖ := norm_sub_rev _ _
  linarith
