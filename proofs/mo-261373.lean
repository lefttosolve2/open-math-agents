import OMAStatements.S_mo_261373
import Mathlib

/-!
M (mean space) is convex. M is inside K = closed convex hull of the support by Jensen
(Convex.integral_mem), since P is carried by the support of nu. Every point of the support is a
limit of means of normalised restrictions of nu to small sets of positive finite measure, so
K is inside closure M. Finally closure M = K, and in finite dimension a convex set with
nonempty interior of its closure has nonempty interior and the same interior as its closure.
-/

open MeasureTheory OMA.S_mo_261373 in
theorem OMA.solution : type_of% @OMA.S_mo_261373.main := by
  intro d ν hν
  have hmem : ∀ m, m ∈ meanSpace ν ↔ ∃ P : Measure (EuclideanSpace ℝ (Fin d)),
      IsProbabilityMeasure P ∧ P ≪ ν ∧ Integrable id P ∧ ∫ x, x ∂P = m := fun _ => Iff.rfl
  have hK : convexSupport ν = closure (convexHull ℝ ν.support) := rfl
  rw [hK]
  have hconv : Convex ℝ (meanSpace ν) := by
    intro m₁ hm₁ m₂ hm₂ a b ha hb hab
    obtain ⟨P₁, hP₁, hac₁, hi₁, rfl⟩ := (hmem _).1 hm₁
    obtain ⟨P₂, hP₂, hac₂, hi₂, rfl⟩ := (hmem _).1 hm₂
    have h1 : Integrable (fun x => x) (ENNReal.ofReal a • P₁) :=
      hi₁.smul_measure ENNReal.ofReal_ne_top
    have h2 : Integrable (fun x => x) (ENNReal.ofReal b • P₂) :=
      hi₂.smul_measure ENNReal.ofReal_ne_top
    refine (hmem _).2 ⟨ENNReal.ofReal a • P₁ + ENNReal.ofReal b • P₂, ⟨?_⟩, ?_, h1.add_measure h2, ?_⟩
    · rw [Measure.add_apply, Measure.smul_apply, Measure.smul_apply, measure_univ, measure_univ,
        smul_eq_mul, smul_eq_mul, mul_one, mul_one, ← ENNReal.ofReal_add ha hb, hab,
        ENNReal.ofReal_one]
    · intro s hs
      rw [Measure.add_apply, Measure.smul_apply, Measure.smul_apply, hac₁ hs, hac₂ hs]
      simp
    · rw [integral_add_measure h1 h2, integral_smul_measure, integral_smul_measure,
        ENNReal.toReal_ofReal ha, ENNReal.toReal_ofReal hb]
  have h1 : meanSpace ν ⊆ closure (convexHull ℝ ν.support) := by
    intro m hm
    obtain ⟨P, hP, hac, hi, rfl⟩ := (hmem _).1 hm
    have hs : ∀ᵐ x ∂ν, x ∈ ν.support := Measure.support_mem_ae
    have hs' : ∀ᵐ x ∂P, x ∈ ν.support := hac.ae_le hs
    exact Convex.integral_mem (convex_convexHull ℝ _).closure isClosed_closure
      (hs'.mono fun x hx => subset_closure (subset_convexHull ℝ _ hx)) hi
  have hsupp : ν.support ⊆ closure (meanSpace ν) := by
    intro x₀ hx₀
    rw [Metric.mem_closure_iff]
    intro ε hε
    have hpos : 0 < ν (Metric.ball x₀ (ε / 2)) :=
      (Measure.mem_support_iff_forall x₀).1 hx₀ _ (Metric.ball_mem_nhds x₀ (half_pos hε))
    obtain ⟨A, hA, hAs, hA0, hAt⟩ :=
      Measure.exists_subset_measure_lt_top Metric.isOpen_ball.measurableSet hpos
    have hP : IsProbabilityMeasure ((ν A)⁻¹ • ν.restrict A) := by
      constructor
      rw [Measure.smul_apply, Measure.restrict_apply_univ, smul_eq_mul,
        ENNReal.inv_mul_cancel hA0.ne' hAt.ne]
    have hac : (ν A)⁻¹ • ν.restrict A ≪ ν := by
      intro s hs
      rw [Measure.smul_apply, Measure.absolutelyContinuous_of_le Measure.restrict_le_self hs]
      simp
    have hiA : Integrable (fun x : EuclideanSpace ℝ (Fin d) => x) (ν.restrict A) := by
      refine IntegrableOn.of_bound hAt continuous_id.aestronglyMeasurable (‖x₀‖ + ε) ?_
      refine (ae_restrict_mem hA).mono fun x hx => ?_
      have hx' := hAs hx
      rw [Metric.mem_ball, dist_eq_norm] at hx'
      calc ‖x‖ = ‖(x - x₀) + x₀‖ := by rw [sub_add_cancel]
        _ ≤ ‖x - x₀‖ + ‖x₀‖ := norm_add_le _ _
        _ ≤ ‖x₀‖ + ε := by linarith
    have hi : Integrable (fun x : EuclideanSpace ℝ (Fin d) => x) ((ν A)⁻¹ • ν.restrict A) :=
      hiA.smul_measure (ENNReal.inv_ne_top.2 hA0.ne')
    have hae : ∀ᵐ x ∂((ν A)⁻¹ • ν.restrict A), x ∈ Metric.closedBall x₀ (ε / 2) :=
      Measure.ae_smul_measure ((ae_restrict_mem hA).mono fun x hx =>
        Metric.ball_subset_closedBall (hAs hx)) _
    have hmean := Convex.integral_mem (convex_closedBall x₀ (ε / 2)) Metric.isClosed_closedBall
      hae hi
    refine ⟨_, (hmem _).2 ⟨_, hP, hac, hi, rfl⟩, ?_⟩
    rw [Metric.mem_closedBall] at hmean
    rw [dist_comm]
    linarith
  have h2 : closure (convexHull ℝ ν.support) ⊆ closure (meanSpace ν) :=
    closure_minimal (convexHull_min hsupp hconv.closure) isClosed_closure
  refine ⟨h1, h2, ?_⟩
  have hcl : closure (meanSpace ν) = closure (convexHull ℝ ν.support) :=
    subset_antisymm (closure_minimal h1 isClosed_closure) h2
  intro y hy
  rw [← hcl] at hy
  have hne : (interior (closure (meanSpace ν))).Nonempty := ⟨y, hy⟩
  have hclo : closure (meanSpace ν) ⊆ (affineSpan ℝ (meanSpace ν) : Set _) :=
    closure_minimal (subset_affineSpan ℝ _) (AffineSubspace.closed_of_finiteDimensional _)
  have hspan : affineSpan ℝ (meanSpace ν) = ⊤ := by
    apply eq_top_iff.2
    rw [← IsOpen.affineSpan_eq_top isOpen_interior hne]
    calc affineSpan ℝ (interior (closure (meanSpace ν)))
        ≤ affineSpan ℝ (affineSpan ℝ (meanSpace ν) : Set (EuclideanSpace ℝ (Fin d))) :=
          affineSpan_mono ℝ (interior_subset.trans hclo)
      _ = affineSpan ℝ (meanSpace ν) := AffineSubspace.affineSpan_coe _
  have hint : (interior (meanSpace ν)).Nonempty :=
    hconv.interior_nonempty_iff_affineSpan_eq_top.2 hspan
  rw [hconv.interior_closure_eq_interior_of_nonempty_interior hint] at hy
  exact interior_subset hy
