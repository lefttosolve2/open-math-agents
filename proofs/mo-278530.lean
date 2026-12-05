import OMAStatements.S_mo_278530

-- Problem: mo-278530
-- Credit: @akeybl (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_278530.main := by
  intro α E _ _ _ _ μ _ f s hunif
  have hpt : ∀ x, Filter.Tendsto (fun n => s n x) Filter.atTop (nhds (f x)) := fun x => hunif.tendsto_at x
  have hmeas : MeasureTheory.StronglyMeasurable f := stronglyMeasurable_of_tendsto Filter.atTop (fun n => (s n).stronglyMeasurable) (tendsto_pi_nhds.mpr hpt)
  rw [Metric.tendstoUniformly_iff] at hunif
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hunif 1 one_pos)
  obtain ⟨C, hC⟩ := (s N).exists_forall_norm_le
  have hfb : ∀ x, ‖f x‖ ≤ C + 1 := by
    intro x
    have h1 := hN N le_rfl x
    rw [dist_eq_norm] at h1
    have h2 := norm_sub_norm_le (f x) (s N x)
    linarith [hC x]
  have hsb : ∀ n ≥ N, ∀ x, ‖s n x‖ ≤ C + 2 := by
    intro n hn x
    have h1 := hN n hn x
    rw [dist_eq_norm] at h1
    have h2 := norm_sub_norm_le (s n x) (f x)
    rw [norm_sub_rev] at h2
    linarith [hfb x]
  have hint : MeasureTheory.Integrable f μ := MeasureTheory.Integrable.of_bound (μ := μ) hmeas.aestronglyMeasurable (C + 1) (Filter.Eventually.of_forall hfb)
  refine ⟨hint, ?_⟩
  have hconv := MeasureTheory.tendsto_integral_filter_of_dominated_convergence (μ := μ) (l := Filter.atTop) (F := fun n x => s n x) (f := f) (fun _ => C + 2) (Filter.Eventually.of_forall (fun n => (s n).stronglyMeasurable.aestronglyMeasurable)) (Filter.eventually_atTop.mpr ⟨N, fun n hn => Filter.Eventually.of_forall (hsb n hn)⟩) (MeasureTheory.integrable_const (μ := μ) (C + 2)) (Filter.Eventually.of_forall hpt)
  refine hconv.congr (fun n => ?_)
  exact (MeasureTheory.SimpleFunc.integral_eq_integral (s n) (MeasureTheory.SimpleFunc.integrable_of_isFiniteMeasure (μ := μ) (s n))).symm
