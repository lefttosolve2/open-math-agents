import OMAStatements.S_mo_178848

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal

namespace VariationKernelAux

open OMA.S_mo_178848

noncomputable def singularity (s : ℝ) : ℝ :=
  (Ioc (0 : ℝ) 1).indicator (fun x => x ^ (-(1 / 2) : ℝ)) s

lemma singularity_measurable : Measurable singularity :=
  (measurable_id.pow_const _).indicator measurableSet_Ioc

lemma singularity_nonneg (s : ℝ) : 0 ≤ singularity s := by
  by_cases hs : s ∈ Ioc (0 : ℝ) 1
  · simpa [singularity, hs] using Real.rpow_nonneg hs.1.le (-(1/2) : ℝ)
  · simp [singularity, hs]

lemma singularity_integrable : Integrable singularity := by
  apply (integrable_indicator_iff measurableSet_Ioc).2
  exact (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1)
    (r := -(1/2)) (by norm_num)).1

lemma singularity_diverges {u : ℝ} (hu : 0 < u) (h₁ : u ≤ 1) :
    (∫⁻ s in Ioo 0 u, ‖singularity s‖ₑ ^ (2 : ℝ)) = ∞ := by
  have he : (fun s : ℝ => ‖singularity s‖ₑ ^ (2 : ℝ)) =ᵐ[volume.restrict (Ioo 0 u)]
      fun s => ‖s ^ (-1 : ℝ)‖ₑ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    have hmem : s ∈ Ioc (0 : ℝ) 1 := ⟨hs.1, hs.2.le.trans h₁⟩
    simp only [singularity, indicator_of_mem hmem, Real.enorm_eq_ofReal (Real.rpow_nonneg hs.1.le _)]
    rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hs.1.le _)
      (by norm_num : (0 : ℝ) ≤ 2),
      ← Real.rpow_mul hs.1.le]
    norm_num
  rw [lintegral_congr_ae he]
  by_contra h
  have hi : IntegrableOn (fun s : ℝ => s ^ (-1 : ℝ)) (Ioo 0 u) :=
    ⟨(measurable_id.pow_const _).aestronglyMeasurable,
      hasFiniteIntegral_iff_enorm.mpr (lt_top_iff_ne_top.mpr h)⟩
  exact (lt_irrefl (-1 : ℝ)) ((intervalIntegral.integrableOn_Ioo_rpow_iff hu).mp hi)

lemma make_counterexample (t : Option NNReal) (ht : ∀ u, t = some u → 0 < u)
    (allMoments : Bool) : HasCounterexample t allMoments := by
  let m : MeasurableSpace Unit := ⊤
  let P : @Measure Unit m := Measure.dirac ()
  let _ : MeasurableSpace Unit := m
  let _ : IsProbabilityMeasure P := Measure.dirac.isProbabilityMeasure
  let ℱ : Filtration NNReal m := ⊤
  let A : NNReal → Unit → ℝ := fun r _ => ∫ s in Ioc 0 (r : ℝ), singularity s
  have hcont : Continuous (fun r : NNReal => A r ()) := by
    have heq : (fun r : NNReal => A r ()) = fun r : NNReal => ∫ s in 0..(r : ℝ), singularity s := by
      funext r
      exact (intervalIntegral.integral_of_le r.2).symm
    rw [heq]
    exact (singularity_integrable.continuous_primitive 0).comp continuous_subtype_val
  have hmono : Monotone (fun r : NNReal => A r ()) := by
    intro x y hxy
    exact setIntegral_mono_set singularity_integrable.integrableOn
      (Eventually.of_forall singularity_nonneg)
      (Ioc_subset_Ioc le_rfl (show (x : ℝ) ≤ y from hxy)).eventuallyLE
  have hbound (r : NNReal) : |A r ()| ≤ ∫ s, singularity s := by
    calc
      |A r ()| = A r () := abs_of_nonneg (setIntegral_nonneg measurableSet_Ioc
        (fun s _ => singularity_nonneg s))
      _ ≤ _ := by
        rw [← setIntegral_univ]
        exact setIntegral_mono_set singularity_integrable.integrableOn
          (Eventually.of_forall singularity_nonneg) (subset_univ _).eventuallyLE
  let D : Decomposition Unit P :=
    { filtration := ℱ
      M := 0
      A := A
      b := fun s _ => singularity s
      local_martingale := Locally.of_prop (martingale_zero ℝ ℱ P)
      continuous_M := ae_of_all _ (fun _ => continuous_const)
      adapted_A := stronglyAdapted_const' ℱ (fun r => A r ())
      continuous_A := ae_of_all _ (fun ⟨⟩ => hcont)
      finite_variation_A := ae_of_all _ (fun ⟨⟩ =>
        (hmono.monotoneOn univ).boundedVariationOn (fun r _ => hbound r))
      measurable_b := singularity_measurable.comp measurable_fst
      integrable_b := ae_of_all _ (fun _ => singularity_integrable.integrableOn)
      integral_A := ae_of_all _ (fun _ _ => rfl) }
  refine ⟨Unit, m, P, inferInstance, D, 2, by norm_num, ?_, ?_⟩
  · intro r hr _
    change (∫⁻ _ : Unit, ‖∫ s in timeSet t, singularity s‖ₑ ^ r ∂P) < ∞
    rw [lintegral_const]
    simp [ENNReal.rpow_lt_top_of_nonneg (by linarith : 0 ≤ r)]
  · have hd : (∫⁻ s in timeSet t, ‖singularity s‖ₑ ^ (2 : ℝ)) = ∞ := by
      suffices ∃ u : ℝ, 0 < u ∧ u ≤ 1 ∧ Ioo 0 u ⊆ timeSet t by
        obtain ⟨u, h₀, h₁, hu⟩ := this
        exact top_unique (singularity_diverges h₀ h₁ ▸ lintegral_mono_set hu)
      cases t with
      | none => exact ⟨1, one_pos, le_rfl, fun _ hs => hs.1⟩
      | some r =>
        refine ⟨min (r : ℝ) 1, lt_min (ht r rfl) one_pos, min_le_right _ _, ?_⟩
        exact fun s hs => ⟨hs.1, hs.2.le.trans (min_le_left _ _)⟩
    refine Or.inr ⟨1, le_rfl, ?_⟩
    change (∫⁻ _ : Unit, (∫⁻ s in timeSet t, ‖singularity s‖ₑ ^ (2 : ℝ)) ^ (1 : ℝ) ∂P) = ∞
    simpa only [ENNReal.rpow_one, lintegral_const, measure_univ, mul_one] using hd

end VariationKernelAux

open OMA.S_mo_178848 VariationKernelAux

theorem OMA.solution : type_of% @OMA.S_mo_178848.main := by
  intro t ht
  exact ⟨make_counterexample t ht false, make_counterexample t ht true⟩
