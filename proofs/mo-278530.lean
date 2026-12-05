import OMAStatements.S_mo_278530
open MeasureTheory Filter
open scoped Topology
open OMA.S_mo_278530
namespace OMAAux_S_mo_278530

theorem main_aux : ∀ {α E : Type} [MeasurableSpace α] [NormedAddCommGroup E]
      [NormedSpace ℝ E] [CompleteSpace E]
      (μ : Measure α) [IsFiniteMeasure μ]
      (f : α → E) (s : ℕ → SimpleFunc α E),
    TendstoUniformly (fun n x => s n x) f atTop →
    Integrable f μ ∧
      Tendsto (fun n => (s n).integral μ) atTop (𝓝 (∫ x, f x ∂μ))  := by
  intro α E _ _ _ _ μ _ f s h
  have hsm : StronglyMeasurable f :=
    stronglyMeasurable_of_tendsto Filter.atTop (fun n => (s n).stronglyMeasurable)
      (tendsto_pi_nhds.mpr fun x => h.tendsto_at x)
  rw [Metric.tendstoUniformly_iff] at h
  obtain ⟨n0, hn0⟩ := Filter.eventually_atTop.mp (h 1 one_pos)
  obtain ⟨M, hM⟩ := (s n0).exists_forall_norm_le
  have fb : ∀ x, ‖f x‖ ≤ M + 1 := by
    intro x
    have h1 := hn0 n0 le_rfl x
    rw [dist_eq_norm] at h1
    have h2 := norm_le_insert' (f x) (s n0 x)
    linarith [hM x]
  have hf : Integrable f μ :=
    Integrable.of_bound hsm.aestronglyMeasurable (M + 1) (Filter.Eventually.of_forall fb)
  refine ⟨hf, ?_⟩
  have si : ∀ n, Integrable (s n) μ := by
    intro n
    obtain ⟨B, hB⟩ := (s n).exists_forall_norm_le
    exact Integrable.of_bound (s n).aestronglyMeasurable B (Filter.Eventually.of_forall hB)
  simp only [fun n => SimpleFunc.integral_eq_integral (s n) (si n)]
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => M + 2)
    (Filter.Eventually.of_forall fun n => (s n).aestronglyMeasurable) ?_ (integrable_const _) ?_
  · filter_upwards [h 1 one_pos] with n hn
    refine Filter.Eventually.of_forall fun x => ?_
    have h1 := hn x
    rw [dist_comm, dist_eq_norm] at h1
    have h2 := norm_le_insert' (s n x) (f x)
    linarith [fb x]
  · refine Filter.Eventually.of_forall fun x => ?_
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [h ε hε] with n hn
    rw [dist_comm]
    exact hn x
end OMAAux_S_mo_278530

theorem OMA.solution : type_of% @OMA.S_mo_278530.main := by exact @OMAAux_S_mo_278530.main_aux
