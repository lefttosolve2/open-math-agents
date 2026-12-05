import OMAStatements.S_mo_261373
import Mathlib

open MeasureTheory Set Metric

namespace OMA.S_mo_261373

-- Part 1: every mean lies in the closed convex hull of the support.
theorem meanSpace_subset {d : ℕ} (ν : Measure (EuclideanSpace ℝ (Fin d))) :
    meanSpace ν ⊆ convexSupport ν := by
  rintro μ ⟨P, hP, hPν, hint, rfl⟩
  have hK : ∀ᵐ x ∂P, id x ∈ convexSupport ν := by
    have h0 : ν (ν.support)ᶜ = 0 := Measure.measure_compl_support
    have h1 : P (ν.support)ᶜ = 0 := hPν h0
    have h2 : ∀ᵐ x ∂P, x ∈ ν.support := by
      rw [ae_iff]
      exact h1
    filter_upwards [h2] with x hx
    exact subset_closure (subset_convexHull ℝ _ hx)
  exact Convex.integral_mem (convex_convexHull ℝ _).closure isClosed_closure hK hint

-- The mean parameter space is convex (mixtures of admissible probability measures).
theorem convex_meanSpace {d : ℕ} (ν : Measure (EuclideanSpace ℝ (Fin d))) :
    Convex ℝ (meanSpace ν) := by
  rintro x ⟨P, hP, hPν, hPi, rfl⟩ y ⟨Q, hQ, hQν, hQi, rfl⟩ a b ha hb hab
  have hPi' : Integrable id (ENNReal.ofReal a • P) := hPi.smul_measure ENNReal.ofReal_ne_top
  have hQi' : Integrable id (ENNReal.ofReal b • Q) := hQi.smul_measure ENNReal.ofReal_ne_top
  refine ⟨ENNReal.ofReal a • P + ENNReal.ofReal b • Q, ?_, ?_, hPi'.add_measure hQi', ?_⟩
  · constructor
    simp only [Measure.coe_add, Measure.coe_smul, Pi.add_apply, Pi.smul_apply, measure_univ,
      smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add ha hb, hab, ENNReal.ofReal_one]
  · exact Measure.AbsolutelyContinuous.add_left (hPν.smul_left _) (hQν.smul_left _)
  · have h := integral_add_measure hPi' hQi'
    simp only [id] at h
    rw [h, integral_smul_measure, integral_smul_measure, ENNReal.toReal_ofReal ha,
      ENNReal.toReal_ofReal hb]

-- Part 2 core: every support point is a limit of means.
theorem support_subset_closure_meanSpace {d : ℕ} (ν : Measure (EuclideanSpace ℝ (Fin d)))
    [SigmaFinite ν] : ν.support ⊆ closure (meanSpace ν) := by
  intro x0 hx0
  rw [Metric.mem_closure_iff]
  intro ε hε
  have hpos : 0 < ν (ball x0 (ε / 2)) :=
    (Measure.mem_support_iff_forall x0).1 hx0 _ (ball_mem_nhds x0 (half_pos hε))
  obtain ⟨A, hA, hAsub, hApos, hAfin⟩ :=
    Measure.exists_subset_measure_lt_top measurableSet_ball hpos
  haveI hprob : IsProbabilityMeasure (ProbabilityTheory.cond ν A) :=
    ProbabilityTheory.cond_isProbabilityMeasure_of_finite hApos.ne' hAfin.ne
  have hae : ∀ᵐ x ∂(ProbabilityTheory.cond ν A), id x ∈ closedBall x0 (ε / 2) := by
    filter_upwards [ProbabilityTheory.ae_cond_mem hA] with x hx
    exact ball_subset_closedBall (hAsub hx)
  have hint : Integrable id (ProbabilityTheory.cond ν A) := by
    apply Integrable.of_bound aestronglyMeasurable_id (‖x0‖ + ε / 2)
    filter_upwards [hae] with x hx
    have h1 : ‖x - x0‖ ≤ ε / 2 := mem_closedBall_iff_norm.1 hx
    have h2 : ‖x‖ ≤ ‖x - x0‖ + ‖x0‖ := by
      have := norm_add_le (x - x0) x0
      simpa using this
    simp only [id]
    linarith
  have hmem : ∫ x, x ∂(ProbabilityTheory.cond ν A) ∈ closedBall x0 (ε / 2) :=
    Convex.integral_mem (convex_closedBall x0 (ε / 2)) isClosed_closedBall hae hint
  refine ⟨_, ⟨ProbabilityTheory.cond ν A, hprob,
    ProbabilityTheory.cond_absolutelyContinuous, hint, rfl⟩, ?_⟩
  have h3 := mem_closedBall.1 hmem
  rw [dist_comm]
  linarith

end OMA.S_mo_261373

open OMA.S_mo_261373 in
theorem OMA.solution : type_of% @OMA.S_mo_261373.main := by
  intro d ν hν
  have h1 := meanSpace_subset ν
  have hconv := convex_meanSpace ν
  have h2 : convexSupport ν ⊆ closure (meanSpace ν) :=
    closure_minimal (convexHull_min (support_subset_closure_meanSpace ν) hconv.closure)
      isClosed_closure
  refine ⟨h1, h2, ?_⟩
  have hKc : IsClosed (convexSupport ν) := isClosed_closure
  have hK : convexSupport ν = closure (meanSpace ν) :=
    Subset.antisymm h2 (closure_minimal h1 hKc)
  rw [hK]
  intro x hx
  have hne : (interior (closure (meanSpace ν))).Nonempty := ⟨x, hx⟩
  have hspan : affineSpan ℝ (closure (meanSpace ν)) = ⊤ :=
    hconv.closure.interior_nonempty_iff_affineSpan_eq_top.1 hne
  have hspan' : affineSpan ℝ (meanSpace ν) = ⊤ := by
    apply top_unique
    rw [← hspan]
    exact affineSpan_le.2 (closure_minimal (subset_affineSpan ℝ _)
      (affineSpan ℝ (meanSpace ν)).closed_of_finiteDimensional)
  have hne' : (interior (meanSpace ν)).Nonempty :=
    hconv.interior_nonempty_iff_affineSpan_eq_top.2 hspan'
  rw [hconv.interior_closure_eq_interior_of_nonempty_interior hne'] at hx
  exact interior_subset hx
