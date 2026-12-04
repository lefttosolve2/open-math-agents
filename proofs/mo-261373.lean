import OMAStatements.S_mo_261373

namespace OMA.X_mo_261373

open MeasureTheory OMA.S_mo_261373

variable {d : ℕ}


lemma convex_mean (ν : Measure (EuclideanSpace ℝ (Fin d))) : Convex ℝ (meanSpace ν) := by
  intro x hx y hy a b ha hb hab
  obtain ⟨P₁, hP₁, hac₁, hi₁, rfl⟩ := hx
  obtain ⟨P₂, hP₂, hac₂, hi₂, rfl⟩ := hy
  refine ⟨ENNReal.ofReal a • P₁ + ENNReal.ofReal b • P₂, ⟨?_⟩, ?_, ?_, ?_⟩
  · simp only [Measure.coe_add, Measure.coe_smul, Pi.add_apply, Pi.smul_apply, measure_univ,
      smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add ha hb, hab, ENNReal.ofReal_one]
  · exact Measure.AbsolutelyContinuous.add_left (hac₁.smul_left _) (hac₂.smul_left _)
  · exact (hi₁.smul_measure ENNReal.ofReal_ne_top).add_measure
      (hi₂.smul_measure ENNReal.ofReal_ne_top)
  · show ∫ x, id x ∂(_ + _) = _
    rw [integral_add_measure (hi₁.smul_measure ENNReal.ofReal_ne_top)
      (hi₂.smul_measure ENNReal.ofReal_ne_top), integral_smul_measure, integral_smul_measure,
      ENNReal.toReal_ofReal ha, ENNReal.toReal_ofReal hb]
    rfl

lemma mean_sub (ν : Measure (EuclideanSpace ℝ (Fin d))) : meanSpace ν ⊆ convexSupport ν := by
  rintro _ ⟨P, hP, hac, hi, rfl⟩
  apply Convex.integral_mem (convex_convexHull ℝ _).closure isClosed_closure _ hi
  have h0 : P ν.supportᶜ = 0 := hac Measure.measure_compl_support
  rw [ae_iff]
  refine measure_mono_null ?_ h0
  intro x hx
  by_contra h
  exact hx (subset_closure (subset_convexHull ℝ _ (not_not.1 h)))

lemma support_sub (ν : Measure (EuclideanSpace ℝ (Fin d))) [SigmaFinite ν] : ν.support ⊆ closure (meanSpace ν) := by
  intro x₀ hx₀
  rw [Metric.mem_closure_iff]
  intro ε hε
  have hpos : 0 < ν (Metric.ball x₀ (ε / 2)) :=
    (Measure.mem_support_iff_forall x₀).1 hx₀ _ (Metric.ball_mem_nhds _ (by linarith))
  obtain ⟨t, ht, hts, htpos, httop⟩ := Measure.exists_subset_measure_lt_top Metric.isOpen_ball.measurableSet hpos
  have hne : ν t ≠ 0 := htpos.ne'
  have hP : IsProbabilityMeasure (ProbabilityTheory.cond ν t) :=
    ProbabilityTheory.cond_isProbabilityMeasure_of_finite hne httop.ne
  have hae : ∀ᵐ x ∂(ProbabilityTheory.cond ν t), x ∈ Metric.closedBall x₀ (ε / 2) := by
    unfold ProbabilityTheory.cond
    apply Measure.ae_smul_measure
    filter_upwards [ae_restrict_mem ht] with x hx
    exact Metric.ball_subset_closedBall (hts hx)
  have hint : Integrable id (ProbabilityTheory.cond ν t) := by
    refine Integrable.of_bound measurable_id.aestronglyMeasurable (‖x₀‖ + ε / 2) ?_
    filter_upwards [hae] with x hx
    have := norm_le_norm_add_norm_sub' x x₀
    rw [Metric.mem_closedBall, dist_eq_norm] at hx
    simp only [id]
    linarith
  refine ⟨∫ x, id x ∂(ProbabilityTheory.cond ν t), ⟨_, hP, ?_, hint, rfl⟩, ?_⟩
  · unfold ProbabilityTheory.cond
    exact (Measure.absolutelyContinuous_of_le Measure.restrict_le_self).smul_left _
  · have hm : ∫ x, id x ∂(ProbabilityTheory.cond ν t) ∈ Metric.closedBall x₀ (ε / 2) :=
      Convex.integral_mem (convex_closedBall _ _) Metric.isClosed_closedBall hae hint
    rw [Metric.mem_closedBall] at hm
    rw [dist_comm]; linarith

lemma conv_sub (ν : Measure (EuclideanSpace ℝ (Fin d))) [SigmaFinite ν] : convexSupport ν ⊆ closure (meanSpace ν) :=
  closure_minimal (convexHull_min (support_sub ν) (convex_mean ν).closure) isClosed_closure

lemma interior_sub (ν : Measure (EuclideanSpace ℝ (Fin d))) [SigmaFinite ν] : interior (convexSupport ν) ⊆ meanSpace ν := by
  intro x hx
  have h1 : x ∈ interior (closure (meanSpace ν)) := interior_mono (conv_sub ν) hx
  have hne : (interior (meanSpace ν)).Nonempty := by
    rw [(convex_mean ν).interior_nonempty_iff_affineSpan_eq_top]
    have h2 : (interior (closure (meanSpace ν))).Nonempty := ⟨x, h1⟩
    rw [(convex_mean ν).closure.interior_nonempty_iff_affineSpan_eq_top] at h2
    apply le_antisymm le_top
    rw [← h2]
    apply affineSpan_le.2
    exact closure_minimal (subset_affineSpan ℝ _) (AffineSubspace.closed_of_finiteDimensional _)
  rw [(convex_mean ν).interior_closure_eq_interior_of_nonempty_interior hne] at h1
  exact interior_subset h1

end OMA.X_mo_261373

theorem OMA.solution : type_of% @OMA.S_mo_261373.main := by
  intro d ν hν
  exact ⟨OMA.X_mo_261373.mean_sub ν, OMA.X_mo_261373.conv_sub ν, OMA.X_mo_261373.interior_sub ν⟩
