import OMAStatements.S_mo_325462
import Mathlib

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_325462.main := by
  intro f hf ⟨C, hC⟩ n μ hμ ε hε
  set ν : Measure (Set.Icc (0 : ℝ) 1) := ∑ i, μ i with hν
  have hνfin : IsFiniteMeasure ν := by
    constructor
    rw [hν, Measure.coe_finsetSum, Finset.sum_apply]
    exact ENNReal.sum_lt_top.mpr fun i _ => measure_lt_top (μ i) _
  have hfb : ∀ x, ‖f x‖ ≤ C := fun x => by rw [Real.norm_eq_abs]; exact hC x
  have hfint : ∀ m : Measure (Set.Icc (0 : ℝ) 1), IsFiniteMeasure m → Integrable f m :=
    fun m _ => Integrable.of_bound hf.aestronglyMeasurable C (Filter.Eventually.of_forall hfb)
  obtain ⟨g, hg, -⟩ := (hfint ν hνfin).exists_boundedContinuous_integral_sub_le (half_pos hε)
  refine ⟨g.toContinuousMap, fun i => ?_⟩
  have hle : μ i ≤ ν := by
    rw [Measure.le_iff']
    intro s
    rw [hν, Measure.coe_finsetSum, Finset.sum_apply]
    exact Finset.single_le_sum (f := fun j => μ j s) (fun j _ => by positivity) (Finset.mem_univ i)
  have hgi : Integrable (fun x => g x) (μ i) := g.integrable (μ i)
  have hfi := hfint (μ i) (hμ i)
  have hdiff : Integrable (fun x => ‖f x - g x‖) ν :=
    ((hfint ν hνfin).sub (g.integrable ν)).norm
  have h1 : |∫ x, g x ∂(μ i) - ∫ x, f x ∂(μ i)| ≤ ∫ x, ‖f x - g x‖ ∂(μ i) := by
    rw [← integral_sub hgi hfi, ← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only [norm_sub_rev]
  have h2 : ∫ x, ‖f x - g x‖ ∂(μ i) ≤ ∫ x, ‖f x - g x‖ ∂ν :=
    integral_mono_measure hle (Filter.Eventually.of_forall fun x => norm_nonneg _) hdiff
  change |∫ x, g x ∂(μ i) - ∫ x, f x ∂(μ i)| < ε
  linarith
