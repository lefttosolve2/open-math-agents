import OMAStatements.S_mo_168970

-- Problem: Do isonormal Gaussian processes have measurable sample paths?
-- Upstream: OMA.S_mo_168970.main
-- Credit: @apullin

open MeasureTheory ProbabilityTheory
open scoped NNReal

/-- A rational-linear map that vanishes on the rationals but not on √2 cannot be Borel. -/
private theorem exists_nonmeasurable_real : ∃ f : ℝ → ℝ, ¬ Measurable f := by
  let p := Submodule.span ℚ ({1} : Set ℝ)
  have hx : Real.sqrt 2 ∉ p := by
    intro h
    obtain ⟨q, hq⟩ := Submodule.mem_span_singleton.mp h
    exact irrational_sqrt_two ⟨q, by simpa [Rat.smul_def] using hq⟩
  obtain ⟨φ, hne, hφ⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hx inferInstance
  let f : ℝ →+ ℝ := (Rat.castHom ℝ).toAddMonoidHom.comp φ.toAddMonoidHom
  have hfq (q : ℚ) : f (q : ℝ) = 0 := by
    have hp : (q : ℝ) ∈ p := Submodule.mem_span_singleton.mpr ⟨q, by simp [Rat.smul_def]⟩
    have hh : φ (q : ℝ) ∈ (⊥ : Submodule ℚ ℚ) := hφ ▸ Submodule.mem_map_of_mem hp
    change (↑(φ (q : ℝ)) : ℝ) = 0
    simp [(Submodule.mem_bot ℚ).mp hh]
  refine ⟨f, fun hf => hne ?_⟩
  have hc := Measure.AddMonoidHom.continuous_of_measurable f hf
  have heq : (f : ℝ → ℝ) = fun _ => 0 :=
    Rat.denseRange_cast.equalizer hc continuous_const (funext hfq)
  have hz : (↑(φ (Real.sqrt 2)) : ℝ) = 0 := congrFun heq (Real.sqrt 2)
  exact_mod_cast hz

private theorem stdGaussian_map_dual {E : Type} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (L : E →L[ℝ] ℝ) :
    (stdGaussian E).map L = gaussianReal 0 (‖L‖₊ ^ 2) := by
  rw [IsGaussian.map_eq_gaussianReal, integral_strongDual_stdGaussian, variance_dual_stdGaussian]
  congr 1
  apply NNReal.coe_injective
  simp

private theorem stdGaussian_map_inner {E : Type} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (h : E) :
    (stdGaussian E).map (inner ℝ h) = gaussianReal 0 (‖h‖₊ ^ 2) := by
  change (stdGaussian E).map (innerSL ℝ h) = _
  rw [stdGaussian_map_dual]
  congr 1
  apply NNReal.coe_injective
  simp

/-- Completing the source measure preserves the law of a measurable function. -/
private theorem map_completion_eq {α β : Type} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) {f : α → β} (hf : Measurable f) :
    Measure.map (fun x : NullMeasurableSpace α μ => f (x : α)) μ.completion =
      Measure.map f μ := by
  ext s hs
  rw [Measure.map_apply (hf.nullMeasurable (μ := μ)).measurable' hs, Measure.map_apply hf hs]
  rfl

private theorem gaussian_ae_re_ne (r : ℝ) :
    ∀ᵐ x : NullMeasurableSpace ℂ (stdGaussian ℂ) ∂(stdGaussian ℂ).completion, (x : ℂ).re ≠ r := by
  have hm : (stdGaussian ℂ).map Complex.reCLM = gaussianReal 0 1 := by
    rw [stdGaussian_map_dual, Complex.reCLM_nnnorm, one_pow]
  have : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  rw [ae_iff]
  simp only [not_ne_iff]
  change stdGaussian ℂ (Complex.reCLM ⁻¹' {r}) = 0
  rw [← Measure.map_apply Complex.reCLM.continuous.measurable (measurableSet_singleton r), hm]
  exact measure_singleton r

/-- Change the original inner-product process on the outcome line with real part `h.re`. -/
private noncomputable def perturbed (f : ℝ → ℝ) (h : ℂ)
    (x : NullMeasurableSpace ℂ (stdGaussian ℂ)) : ℝ :=
  inner ℝ h (x : ℂ) + if (x : ℂ).re = h.re then f h.im else 0

private theorem perturbed_ae (f : ℝ → ℝ) (h : ℂ) :
    perturbed f h =ᵐ[(stdGaussian ℂ).completion] fun x => inner ℝ h (x : ℂ) :=
  (gaussian_ae_re_ne h.re).mono fun _ hx => by simp [perturbed, hx]

private theorem perturbed_measurable (f : ℝ → ℝ) (h : ℂ) : Measurable (perturbed f h) := by
  have hm : Measurable (fun x : ℂ => inner ℝ h x) := (innerSL ℝ h).continuous.measurable
  exact hm.nullMeasurable.measurable'.congr_ae (perturbed_ae f h).symm

private theorem perturbed_law (f : ℝ → ℝ) (n : ℕ) (h : Fin n → ℂ) (a : Fin n → ℝ) :
    Measure.map (fun x => ∑ i, a i * perturbed f (h i) x) (stdGaussian ℂ).completion
      = gaussianReal 0 (‖∑ i, a i • h i‖₊ ^ 2) := by
  let v : ℂ := ∑ i, a i • h i
  have hinner (y : ℂ) : inner ℝ v y = ∑ i, a i * inner ℝ (h i) y := by
    simp only [v, sum_inner, real_inner_smul_left]
  have he :
      (fun x => ∑ i, a i * perturbed f (h i) x) =ᵐ[(stdGaussian ℂ).completion]
        fun x => inner ℝ v (x : ℂ) := by
    filter_upwards [Filter.eventually_all.2 (fun i => perturbed_ae f (h i))] with x hx
    simp only [hx]
    exact (hinner (x : ℂ)).symm
  have hm : Measurable (fun x : ℂ => inner ℝ v x) := (innerSL ℝ v).continuous.measurable
  rw [Measure.map_congr he, map_completion_eq _ hm, stdGaussian_map_inner]

private theorem perturbed_path (f : ℝ → ℝ) (hf : ¬ Measurable f)
    (x : NullMeasurableSpace ℂ (stdGaussian ℂ)) :
    ¬ Measurable (fun h => perturbed f h x) := by
  intro hp
  -- On this line, subtracting the original continuous path recovers f.
  let line : ℝ → ℂ := fun t => ((x : ℂ).re : ℂ) + (t : ℂ) * Complex.I
  have hl : Measurable line := by
    dsimp [line]
    fun_prop
  have hm : Measurable (fun h : ℂ => inner ℝ h (x : ℂ)) :=
    (continuous_id.inner continuous_const).measurable
  apply hf
  convert (hp.comp hl).sub (hm.comp hl) using 1
  ext t
  simp [Function.comp_def, line, perturbed, Complex.mul_re, Complex.mul_im]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_168970.main) := by
  intro claim
  obtain ⟨f, hf⟩ := exists_nonmeasurable_real
  let μ := stdGaussian ℂ
  have : IsProbabilityMeasure μ.completion := ⟨measure_univ (μ := stdGaussian ℂ)⟩
  have h := claim ℂ (NullMeasurableSpace ℂ μ) μ.completion (perturbed f)
    inferInstance (perturbed_measurable f) (perturbed_law f)
  obtain ⟨x, hx⟩ := h.exists
  exact perturbed_path f hf x hx
