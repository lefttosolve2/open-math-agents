import OMAStatements.S_mo_261373
import Mathlib

namespace OMA.S_mo_261373.Proof

open MeasureTheory

private lemma meanSpace_subset_convexSupport {d : ℕ}
    (ν : Measure (EuclideanSpace ℝ (Fin d))) :
    OMA.S_mo_261373.meanSpace ν ⊆ OMA.S_mo_261373.convexSupport ν := by
  rintro μ ⟨P, hP, hPν, hint, rfl⟩
  have hconv : Convex ℝ (OMA.S_mo_261373.convexSupport ν) :=
    (convex_convexHull ℝ ν.support).closure
  have hcl : IsClosed (OMA.S_mo_261373.convexSupport ν) := isClosed_closure
  have hae : ∀ᵐ x ∂P, x ∈ OMA.S_mo_261373.convexSupport ν := by
    have hν0 : ν ν.supportᶜ = 0 := Measure.measure_compl_support
    have hP0 : P ν.supportᶜ = 0 := hPν hν0
    have hsub : (OMA.S_mo_261373.convexSupport ν)ᶜ ⊆ ν.supportᶜ :=
      Set.compl_subset_compl.mpr ((subset_convexHull ℝ ν.support).trans subset_closure)
    rw [ae_iff]
    exact measure_mono_null hsub hP0
  exact hconv.integral_mem hcl hae hint

private lemma convex_meanSpace {d : ℕ}
    (ν : Measure (EuclideanSpace ℝ (Fin d))) :
    Convex ℝ (OMA.S_mo_261373.meanSpace ν) := by
  rintro μ₁ ⟨P₁, hP₁, hP₁ν, hint₁, rfl⟩ μ₂ ⟨P₂, hP₂, hP₂ν, hint₂, rfl⟩ a b ha hb hab
  let P : Measure (EuclideanSpace ℝ (Fin d)) :=
    ENNReal.ofReal a • P₁ + ENNReal.ofReal b • P₂
  have hP_prob : IsProbabilityMeasure P := by
    constructor
    simp only [P, Measure.add_apply, Measure.smul_apply, smul_eq_mul, measure_univ, mul_one]
    rw [← ENNReal.ofReal_add ha hb, hab, ENNReal.ofReal_one]
  have hP_ac : P ≪ ν := by
    intro s hs
    simp only [P, Measure.add_apply, Measure.smul_apply, smul_eq_mul, hP₁ν hs, hP₂ν hs,
      mul_zero, add_zero]
  have hint_a : Integrable id (ENNReal.ofReal a • P₁) :=
    hint₁.smul_measure ENNReal.ofReal_ne_top
  have hint_b : Integrable id (ENNReal.ofReal b • P₂) :=
    hint₂.smul_measure ENNReal.ofReal_ne_top
  have hP_int : Integrable id P := hint_a.add_measure hint_b
  refine ⟨P, hP_prob, hP_ac, hP_int, ?_⟩
  change ∫ x, id x ∂(ENNReal.ofReal a • P₁ + ENNReal.ofReal b • P₂) =
    a • ∫ x, x ∂P₁ + b • ∫ x, x ∂P₂
  rw [integral_add_measure hint_a hint_b, integral_smul_measure, integral_smul_measure,
    ENNReal.toReal_ofReal ha, ENNReal.toReal_ofReal hb]
  rfl

private lemma support_subset_closure_meanSpace {d : ℕ}
    (ν : Measure (EuclideanSpace ℝ (Fin d))) [SigmaFinite ν] :
    ν.support ⊆ closure (OMA.S_mo_261373.meanSpace ν) := by
  intro x₀ hx₀
  rw [Metric.mem_closure_iff]
  intro ε hε
  have hball_pos : 0 < ν (Metric.ball x₀ (ε / 2)) :=
    (Measure.mem_support_iff_forall x₀).mp hx₀ (Metric.ball x₀ (ε / 2))
      (Metric.ball_mem_nhds x₀ (half_pos hε))
  have hex : ∃ n : ℕ, ν (Metric.ball x₀ (ε / 2) ∩ spanningSets ν n) ≠ 0 := by
    by_contra hall
    push Not at hall
    have hunion : Metric.ball x₀ (ε / 2) = ⋃ n : ℕ, (Metric.ball x₀ (ε / 2) ∩ spanningSets ν n) := by
      rw [← Set.inter_iUnion, iUnion_spanningSets, Set.inter_univ]
    have hzero : ν (Metric.ball x₀ (ε / 2)) = 0 := by
      rw [hunion]
      exact measure_iUnion_null hall
    exact (ne_of_gt hball_pos) hzero
  rcases hex with ⟨n, hn_ne⟩
  set A : Set (EuclideanSpace ℝ (Fin d)) := Metric.ball x₀ (ε / 2) ∩ spanningSets ν n
  have hA_meas : MeasurableSet A :=
    Metric.isOpen_ball.measurableSet.inter (measurableSet_spanningSets ν n)
  have hA_lt_top : ν A < ⊤ :=
    lt_of_le_of_lt (measure_mono Set.inter_subset_right) (measure_spanningSets_lt_top ν n)
  have hA_ne_top : ν A ≠ ⊤ := ne_of_lt hA_lt_top
  let P : Measure (EuclideanSpace ℝ (Fin d)) := (ν A)⁻¹ • ν.restrict A
  have hP_prob : IsProbabilityMeasure P := by
    constructor
    simp only [P, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply_univ]
    exact ENNReal.inv_mul_cancel hn_ne hA_ne_top
  have hP_ac : P ≪ ν := by
    intro s hs
    simp only [P, Measure.smul_apply, smul_eq_mul]
    have h0 : ν.restrict A s = 0 := by
      rw [Measure.restrict_apply' hA_meas]
      exact measure_mono_null Set.inter_subset_left hs
    rw [h0, mul_zero]
  have hP_ae_A : ∀ᵐ x ∂P, x ∈ A := by
    rw [ae_iff]
    simp only [P, Measure.smul_apply, smul_eq_mul]
    have h0 : ν.restrict A {x | x ∉ A} = 0 := by
      rw [Measure.restrict_apply' hA_meas]
      have : {x | x ∉ A} ∩ A = ∅ := by ext x; simp
      rw [this, measure_empty]
    rw [h0, mul_zero]
  have hP_ae_ball : ∀ᵐ x ∂P, ‖x - x₀‖ ≤ ε / 2 := by
    filter_upwards [hP_ae_A] with x hx
    have hmem : x ∈ Metric.ball x₀ (ε / 2) := hx.1
    rw [Metric.mem_ball, dist_eq_norm] at hmem
    exact hmem.le
  have hP_int : Integrable id P := by
    refine Integrable.of_bound continuous_id.aestronglyMeasurable (‖x₀‖ + ε / 2) ?_
    filter_upwards [hP_ae_ball] with x hx
    calc ‖x‖ = ‖(x - x₀) + x₀‖ := by abel_nf
      _ ≤ ‖x - x₀‖ + ‖x₀‖ := norm_add_le _ _
      _ ≤ ‖x₀‖ + ε / 2 := by linarith
  have hP_int_id : Integrable (fun x : EuclideanSpace ℝ (Fin d) => x) P := hP_int
  refine ⟨∫ x, x ∂P, ⟨P, hP_prob, hP_ac, hP_int, rfl⟩, ?_⟩
  rw [dist_comm, dist_eq_norm]
  have hsub_eq : (∫ x, x ∂P) - x₀ = ∫ x, (x - x₀) ∂P := by
    rw [integral_sub hP_int_id (integrable_const x₀), integral_const]
    simp [measureReal_def, measure_univ]
  rw [hsub_eq]
  have hnorm_le : ‖∫ x, (x - x₀) ∂P‖ ≤ ∫ x, ‖x - x₀‖ ∂P := norm_integral_le_integral_norm _
  have hint_norm : Integrable (fun x => ‖x - x₀‖) P := (hP_int_id.sub (integrable_const x₀)).norm
  have hle_half : ∫ x, ‖x - x₀‖ ∂P ≤ ε / 2 := by
    calc ∫ x, ‖x - x₀‖ ∂P ≤ ∫ _, (ε / 2) ∂P :=
          integral_mono_ae hint_norm (integrable_const (ε / 2)) hP_ae_ball
      _ = ε / 2 := by simp [integral_const, measureReal_def, measure_univ]
  linarith

private lemma convexSupport_subset_closure_meanSpace {d : ℕ}
    (ν : Measure (EuclideanSpace ℝ (Fin d))) [SigmaFinite ν] :
    OMA.S_mo_261373.convexSupport ν ⊆ closure (OMA.S_mo_261373.meanSpace ν) := by
  exact closure_minimal
    (convexHull_min (support_subset_closure_meanSpace ν) (convex_meanSpace ν).closure)
    isClosed_closure

private lemma interior_convexSupport_subset_meanSpace {d : ℕ}
    (ν : Measure (EuclideanSpace ℝ (Fin d))) [SigmaFinite ν] :
    interior (OMA.S_mo_261373.convexSupport ν) ⊆ OMA.S_mo_261373.meanSpace ν := by
  have hcl_eq : closure (OMA.S_mo_261373.meanSpace ν) = OMA.S_mo_261373.convexSupport ν :=
    le_antisymm
      (closure_minimal (meanSpace_subset_convexSupport ν) isClosed_closure)
      (convexSupport_subset_closure_meanSpace ν)
  rw [← hcl_eq]
  intro x hx
  have hM : Convex ℝ (OMA.S_mo_261373.meanSpace ν) := convex_meanSpace ν
  have hspan_cl : affineSpan ℝ (closure (OMA.S_mo_261373.meanSpace ν)) = ⊤ :=
    (hM.closure.interior_nonempty_iff_affineSpan_eq_top).mp ⟨x, hx⟩
  have hcl_sub : closure (OMA.S_mo_261373.meanSpace ν) ⊆
      (affineSpan ℝ (OMA.S_mo_261373.meanSpace ν) : Set (EuclideanSpace ℝ (Fin d))) :=
    closure_minimal (subset_affineSpan ℝ _)
      (affineSpan ℝ (OMA.S_mo_261373.meanSpace ν)).closed_of_finiteDimensional
  have hspan : affineSpan ℝ (OMA.S_mo_261373.meanSpace ν) = ⊤ := by
    rw [eq_top_iff, ← hspan_cl]
    exact affineSpan_le.mpr hcl_sub
  have hne_int : (interior (OMA.S_mo_261373.meanSpace ν)).Nonempty :=
    hM.interior_nonempty_iff_affineSpan_eq_top.mpr hspan
  rw [hM.interior_closure_eq_interior_of_nonempty_interior hne_int] at hx
  exact interior_subset hx

end OMA.S_mo_261373.Proof

theorem OMA.solution : type_of% @OMA.S_mo_261373.main := by
  intro d ν hσ
  exact ⟨OMA.S_mo_261373.Proof.meanSpace_subset_convexSupport ν,
    OMA.S_mo_261373.Proof.convexSupport_subset_closure_meanSpace ν,
    OMA.S_mo_261373.Proof.interior_convexSupport_subset_meanSpace ν⟩
