import OMAStatements.S_arxiv_2410_04443

/-!
Doubling the hidden population scales the carrying capacity and process
standard deviation by two and halves the observation slope. We keep the
same known initial population in both models. The first latent population
then has a possibly different Gaussian mean after scaling, but its law
is absolutely continuous with respect to the other Gaussian. The rest
of the scaled path has the exact transition law of the second model.
The observations agree pathwise under the scaling.

Almost-sure limits under the second observational law also hold under
the first. A common estimator therefore cannot converge to both
carrying capacities.
-/

open Filter MeasureTheory ProbabilityTheory
open scoped NNReal Topology

open OMA.S_arxiv_2410_04443

private def original : Parameters := ⟨1, 2, 2, 1, 1, 1⟩

private def rescaled : Parameters := ⟨1, 4, 1, 1, 2, 1⟩

private def scalePaths (z : Paths) : Paths := (2 * z.1, (fun n => 2 * z.2.1 n), z.2.2)

private theorem observations_measurable (h : ℝ) (p : Parameters) :
    Measurable (observations h p) := by
  have hs (n : ℕ) : Measurable (fun z : Paths => state h p z.1 z.2.1 n) := by
    induction n with
    | zero => exact measurable_fst
    | succ n ih =>
      simp only [state, drift]
      fun_prop
  apply measurable_pi_lambda
  intro n
  unfold observations
  fun_prop

private theorem scaled_state (h x : ℝ) (v : ℕ → ℝ) (n : ℕ) :
    state h rescaled (2 * x) (fun j => 2 * v j) n = 2 * state h original x v n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [state, state, ih]
    simp only [drift, original, rescaled]
    ring

private theorem same_observations (h : ℝ) :
    observations h rescaled ∘ scalePaths = observations h original := by
  funext z n
  simp only [Function.comp_apply, observations, scalePaths, scaled_state]
  norm_num [rescaled, original]

private theorem scaled_measure (h u₀ : ℝ) :
    (pathMeasure h u₀ original).map scalePaths ≪ pathMeasure h u₀ rescaled := by
  unfold pathMeasure scalePaths
  change (Measure.prod _ _).map (Prod.map (fun x : ℝ => 2 * x)
    (Prod.map (fun v : ℕ → ℝ => fun n => 2 * v n) id)) ≪ Measure.prod _ _
  rw [← Measure.map_prod_map _ _ (by fun_prop) (by fun_prop),
    ← Measure.map_prod_map _ _ (by fun_prop) (by fun_prop), Measure.map_id,
    Measure.infinitePi_map_pi _ (by intro; fun_prop), gaussianReal_map_const_mul]
  simp only [gaussianReal_map_const_mul, mul_zero]
  have hvar : NNReal.mk (2 ^ 2) (sq_nonneg 2) * original.stateSD ^ 2 =
      rescaled.stateSD ^ 2 := by
    apply NNReal.eq
    norm_num [original, rescaled, NNReal.coe_mul, NNReal.coe_pow]
  simp only [hvar]
  apply Measure.AbsolutelyContinuous.prod
  · have hv : rescaled.stateSD ^ 2 ≠ 0 := by norm_num [rescaled]
    exact (gaussianReal_absolutelyContinuous _ hv).trans (gaussianReal_absolutelyContinuous' _ hv)
  · have hv : original.observationSD = rescaled.observationSD := rfl
    rw [hv]

private theorem observations_ac (h u₀ : ℝ) :
    observationLaw h u₀ original ≪ observationLaw h u₀ rescaled := by
  unfold observationLaw
  have hs : Measurable scalePaths := by unfold scalePaths; fun_prop
  have hm := observations_measurable h rescaled
  rw [← same_observations h, ← Measure.map_map hm hs]
  exact (scaled_measure h u₀).map hm

private theorem law_probability (h u₀ : ℝ) (p : Parameters) :
    IsProbabilityMeasure (observationLaw h u₀ p) := by
  unfold observationLaw pathMeasure
  exact Measure.isProbabilityMeasure_map (observations_measurable h p).aemeasurable

private theorem no_consistent_aig (h u₀ : ℝ) (initial : Parameters)
    (estimate : (N : ℕ) → (Fin N → ℝ) → Parameters) :
    ¬ AIGConsistent h u₀ initial estimate := by
  intro hcon
  have hp : original.Admissible := by norm_num [Parameters.Admissible, original]
  have hq : rescaled.Admissible := by norm_num [Parameters.Admissible, rescaled]
  have h₁ := hcon original hp
  have h₂ := (observations_ac h u₀).ae_le (hcon rescaled hq)
  have := law_probability h u₀ original
  have hh : ∀ᵐ y ∂observationLaw h u₀ original, False := by
    filter_upwards [h₁, h₂] with y hy₁ hy₂
    have heq := tendsto_nhds_unique hy₁.2 hy₂.2
    have hc := congrArg (fun x : ParameterCoordinates => x.2.1) heq
    norm_num [Parameters.coordinates, original, rescaled] at hc
  exact IsProbabilityMeasure.ne_zero _ (by simpa using hh)

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2410_04443.main) := by
  intro h
  have hvalid : original.Admissible := by
    norm_num [Parameters.Admissible, original]
  obtain ⟨estimate, hestimate⟩ := h 1 1 zero_lt_one zero_lt_one original hvalid
  exact no_consistent_aig 1 1 original estimate hestimate
