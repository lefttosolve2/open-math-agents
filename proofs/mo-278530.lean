import OMAStatements.S_mo_278530

open MeasureTheory Filter
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_278530.main := by
  intro α E _ _ _ _ μ _ f s hs
  have hlim : Tendsto (fun n => (s n : α → E)) atTop (𝓝 f) :=
    tendsto_pi_nhds.2 fun x => hs.tendsto_at x
  have hsm : StronglyMeasurable f :=
    stronglyMeasurable_of_tendsto atTop (fun n => (s n).stronglyMeasurable) hlim
  have hsi : ∀ n, Integrable (s n) μ := fun n => SimpleFunc.integrable_of_isFiniteMeasure (s n)
  obtain ⟨N, hN⟩ := (Metric.tendstoUniformly_iff.1 hs 1 one_pos).exists
  obtain ⟨C, hC⟩ := SimpleFunc.exists_forall_norm_le (s N)
  have hfint : Integrable f μ := by
    refine Integrable.of_bound hsm.aestronglyMeasurable (C + 1) (Eventually.of_forall fun x => ?_)
    have h1 := hN x
    rw [dist_eq_norm] at h1
    calc ‖f x‖ = ‖(f x - s N x) + s N x‖ := by rw [sub_add_cancel]
      _ ≤ ‖f x - s N x‖ + ‖s N x‖ := norm_add_le _ _
      _ ≤ C + 1 := by linarith [hC x]
  refine ⟨hfint, ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  set m := μ.real Set.univ
  have hm : 0 ≤ m := measureReal_nonneg
  obtain ⟨K, hK⟩ := (Metric.tendstoUniformly_iff.1 hs (ε / (m + 1)) (by positivity)).exists_forall_of_atTop
  refine ⟨K, fun n hn => ?_⟩
  rw [SimpleFunc.integral_eq_integral _ (hsi n), dist_eq_norm, ← integral_sub (hsi n) hfint]
  have hb : ∀ᵐ x ∂μ, ‖(s n x) - f x‖ ≤ ε / (m + 1) := Eventually.of_forall fun x => by
    have := hK n hn x
    rw [dist_comm, dist_eq_norm] at this
    exact this.le
  have := norm_integral_le_of_norm_le_const hb
  calc ‖∫ x, (s n x - f x) ∂μ‖ ≤ ε / (m + 1) * m := this
    _ < ε := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]; nlinarith
