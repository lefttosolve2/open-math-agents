import OMAStatements.S_mo_278530
import Mathlib

open MeasureTheory Filter
open scoped Topology
open OMA.S_mo_278530 in
theorem OMA.solution : type_of% @OMA.S_mo_278530.main := by
  intro α E _ _ _ _ μ _ f s hu
  have hsm : StronglyMeasurable f :=
    stronglyMeasurable_of_tendsto atTop (fun n => (s n).stronglyMeasurable) (tendsto_pi_nhds.mpr hu.tendsto_at)
  obtain ⟨N, hN⟩ := (Metric.tendstoUniformly_iff.mp hu) 1 one_pos |>.exists
  have hint_s : ∀ n, Integrable (s n) μ := fun n => (s n).integrable_of_isFiniteMeasure
  have hint : Integrable f μ := by
    refine Integrable.mono' ((hint_s N).norm.add (integrable_const (1:ℝ))) hsm.aestronglyMeasurable ?_
    refine Filter.Eventually.of_forall (fun x => ?_)
    have h1 := hN x
    rw [dist_eq_norm] at h1
    calc ‖f x‖ = ‖(f x - s N x) + s N x‖ := by rw [sub_add_cancel]
      _ ≤ ‖f x - s N x‖ + ‖s N x‖ := norm_add_le _ _
      _ ≤ ‖s N x‖ + 1 := by linarith
  refine ⟨hint, ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hμ : 0 ≤ μ.real Set.univ := measureReal_nonneg
  obtain ⟨M, hM⟩ := (Metric.tendstoUniformly_iff.mp hu) (ε / (μ.real Set.univ + 1)) (by positivity) |>.exists_forall_of_atTop
  refine ⟨M, fun n hn => ?_⟩
  rw [dist_eq_norm, SimpleFunc.integral_eq_integral _ (hint_s n), ← integral_sub (hint_s n) hint]
  calc ‖∫ x, (s n x - f x) ∂μ‖ ≤ (ε / (μ.real Set.univ + 1)) * μ.real Set.univ := by
        apply norm_integral_le_of_norm_le_const
        refine Filter.Eventually.of_forall (fun x => ?_)
        have := hM n hn x
        rw [dist_comm, dist_eq_norm] at this
        exact this.le
    _ < ε := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
        nlinarith
