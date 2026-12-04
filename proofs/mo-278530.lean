import OMAStatements.S_mo_278530
import Mathlib

/-!
The uniform limit `f` is strongly measurable (pointwise limit of simple functions) and bounded
(it stays within distance 1 of the bounded simple function `s N`), hence integrable on a finite
measure. The simple functions `s n` for `n ≥ N` are uniformly bounded too, so dominated
convergence with a constant bound gives convergence of the integrals.
-/

open MeasureTheory Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_278530.main := by
  intro α E _ _ _ _ μ _ f s h
  have hfm : StronglyMeasurable f :=
    stronglyMeasurable_of_tendsto (f := fun n => (s n : α → E)) atTop
      (fun n => (s n).stronglyMeasurable) (tendsto_pi_nhds.mpr fun x => h.tendsto_at x)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp ((Metric.tendstoUniformly_iff.mp h) 1 one_pos)
  obtain ⟨C, hC⟩ := (s N).exists_forall_norm_le
  have hd : ∀ n, N ≤ n → ∀ x, ‖f x - s n x‖ < 1 := by
    intro n hn x
    have := hN n hn x
    rwa [dist_eq_norm] at this
  have hfC : ∀ x, ‖f x‖ ≤ C + 1 := by
    intro x
    have h1 := norm_le_norm_add_norm_sub' (f x) (s N x)
    have h2 := hd N le_rfl x
    have h3 := hC x
    linarith
  have hsn : ∀ n, N ≤ n → ∀ x, ‖s n x‖ ≤ C + 2 := by
    intro n hn x
    have h1 := norm_le_norm_add_norm_sub (f x) (s n x)
    have h2 := hd n hn x
    have h3 := hfC x
    linarith
  refine ⟨Integrable.of_bound hfm.aestronglyMeasurable (C + 1) (ae_of_all μ hfC), ?_⟩
  have heq : (fun n => (s n).integral μ) = fun n => ∫ x, s n x ∂μ :=
    funext fun n => (s n).integral_eq_integral (s n).integrable_of_isFiniteMeasure
  rw [heq]
  refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence (F := fun n x => s n x)
    (fun _ => C + 2) ?_ ?_ (integrable_const _) ?_
  · exact Eventually.of_forall fun n => (s n).aestronglyMeasurable
  · exact eventually_atTop.mpr ⟨N, fun n hn => ae_of_all μ fun x => hsn n hn x⟩
  · exact ae_of_all μ fun x => h.tendsto_at x
