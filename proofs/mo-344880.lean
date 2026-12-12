import OMAStatements.S_mo_344880
import Mathlib.Tactic

open Filter MeasureTheory Set
open scoped Topology
open OMA.S_mo_344880

private theorem integral_error {S : Type*} [MetricSpace S] [CompactSpace S]
    [MeasurableSpace S] [BorelSpace S] (μ : ProbabilityMeasure S) (y : S)
    {K : NNReal} {f : S → ℝ} (hf : LipschitzWith K f) :
    |(∫ x, f x ∂(μ : Measure S)) - f y| ≤ (K : ℝ) * meanDistance y μ := by
  have hInt (g : S → ℝ) (hg : Continuous g) : Integrable g (μ : Measure S) :=
    hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace g)
  have hsub :
      (∫ x, f x ∂(μ : Measure S)) - f y = ∫ x, f x - f y ∂(μ : Measure S) := by
    rw [integral_sub (hInt f hf.continuous) (integrable_const (f y))]
    simp
  rw [hsub]
  calc
    |∫ x, f x - f y ∂(μ : Measure S)| ≤ ∫ x, |f x - f y| ∂(μ : Measure S) := by
      simpa only [Real.norm_eq_abs] using
        norm_integral_le_integral_norm (μ := (μ : Measure S)) (fun x => f x - f y)
    _ ≤ ∫ x, (K : ℝ) * dist x y ∂(μ : Measure S) := by
      apply integral_mono
        (hInt _ ((hf.continuous.sub continuous_const).abs))
        (hInt _ (continuous_const.mul (continuous_id.dist continuous_const)))
      intro x
      change |f x - f y| ≤ (K : ℝ) * dist x y
      simpa only [Real.dist_eq] using hf.dist_le_mul x y
    _ = (K : ℝ) * meanDistance y μ := integral_const_mul _ _

theorem OMA.solution : type_of% @OMA.S_mo_344880.main := by
  intro S _ _ _ _ y ω
  have hdist : LipschitzWith 1 (fun x : S => dist x y) := LipschitzWith.dist_left y
  have hpos (μ : ProbabilityMeasure S) : 0 ≤ meanDistance y μ :=
    integral_nonneg (fun _ => dist_nonneg)
  have hpoint {f : S → ℝ} (hf : Continuous f) :
      (∫ x, f x ∂(pointMass y : Measure S)) = f y := by
    exact integral_dirac f y
  refine ⟨fun μ => ⟨?_, ?_⟩, ?_⟩
  · exact ⟨fun x => dist x y, hdist, by
      change meanDistance y μ = |meanDistance y μ - dist y y|
      rw [dist_self, sub_zero, abs_of_nonneg (hpos μ)]
      ⟩
  · rintro r ⟨f, hf, rfl⟩
    simpa using integral_error μ y hf
  · rw [tendsto_iff_forall_lipschitz_integral_tendsto]
    constructor
    · intro h
      have hbounded : ∃ C : ℝ, ∀ x z : S, dist (dist x y) (dist z y) ≤ C := by
        obtain ⟨C, hC⟩ := Metric.isBounded_iff.mp (isCompact_univ (X := S)).isBounded
        exact ⟨C, fun x z => (hdist.dist_le_mul x z).trans
          (by simpa using hC (mem_univ x) (mem_univ z))⟩
      simpa only [hpoint hdist.continuous, dist_self, meanDistance] using
        h (fun x => dist x y) hbounded ⟨1, hdist⟩
    · intro h f _ ⟨K, hf⟩
      rw [hpoint hf.continuous, tendsto_iff_dist_tendsto_zero]
      exact squeeze_zero (fun _ => dist_nonneg)
        (fun n => by simpa only [Real.dist_eq] using integral_error (ω n) y hf)
        (by simpa only [mul_zero] using tendsto_const_nhds.mul h)
