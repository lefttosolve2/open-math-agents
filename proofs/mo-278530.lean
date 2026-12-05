import OMAStatements.S_mo_278530
import Mathlib

open MeasureTheory Filter Topology

theorem OMA.solution : type_of% @OMA.S_mo_278530.main := by
  intro α E _ _ _ _ μ _ f s hs
  have hs' : ∀ ε > 0, ∀ᶠ n in atTop, ∀ x, dist (f x) (s n x) < ε :=
    Metric.tendstoUniformly_iff.1 hs
  -- f is strongly measurable as a pointwise limit of simple functions
  have hfm : StronglyMeasurable f := by
    refine stronglyMeasurable_of_tendsto (f := fun n => (s n : α → E)) atTop
      (fun n => (s n).stronglyMeasurable) ?_
    exact tendsto_pi_nhds.2 (fun x => hs.tendsto_at x)
  -- f is bounded, hence integrable for the finite measure
  have hfi : Integrable f μ := by
    obtain ⟨N, hN⟩ := (hs' 1 one_pos).exists
    obtain ⟨C, hC⟩ := (s N).exists_forall_norm_le
    refine Integrable.of_bound hfm.aestronglyMeasurable (C + 1) (Eventually.of_forall fun x => ?_)
    have h1 := hN x
    have h2 := hC x
    rw [dist_eq_norm] at h1
    have h3 : ‖f x‖ ≤ ‖f x - s N x‖ + ‖s N x‖ := by
      simpa using norm_add_le (f x - s N x) (s N x)
    linarith
  refine ⟨hfi, ?_⟩
  have hsi : ∀ n, Integrable (s n) μ := fun n => (s n).integrable_of_isFiniteMeasure
  have heq : (fun n => (s n).integral μ) = fun n => ∫ x, s n x ∂μ := by
    funext n
    exact (s n).integral_eq_integral (hsi n)
  rw [heq, Metric.tendsto_atTop]
  intro ε hε
  have hm : 0 ≤ μ.real Set.univ := measureReal_nonneg
  obtain ⟨δ, hδpos, hδlt⟩ : ∃ δ > 0, δ * μ.real Set.univ < ε := by
    refine ⟨ε / (μ.real Set.univ + 1), by positivity, ?_⟩
    have h1 : ε / (μ.real Set.univ + 1) * (μ.real Set.univ + 1) = ε := by
      field_simp
    have h2 : 0 < ε / (μ.real Set.univ + 1) := by positivity
    nlinarith
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hs' δ hδpos)
  refine ⟨N, fun n hn => ?_⟩
  rw [dist_eq_norm, ← integral_sub (hsi n) hfi]
  have hb : ‖∫ x, (s n x - f x) ∂μ‖ ≤ δ * μ.real Set.univ := by
    refine norm_integral_le_of_norm_le_const (Eventually.of_forall fun x => ?_)
    have h3 := hN n hn x
    rw [dist_comm, dist_eq_norm] at h3
    exact h3.le
  linarith
