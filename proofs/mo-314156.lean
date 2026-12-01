import OMAStatements.S_mo_314156

open OMA.S_mo_314156 MeasureTheory Set Filter
open scoped ENNReal NNReal RealInnerProductSpace

namespace MinKernelTrace

noncomputable abbrev timeMeasure : Measure ℝ := volume.restrict (Ici 0)

def tailSet (t : ℝ) : Set ℝ≥0 := {x | t ≤ (x : ℝ)}

lemma tailSet_measurable (t : ℝ) : MeasurableSet (tailSet t) :=
  measurableSet_le measurable_const measurable_coe_nnreal_real

noncomputable def tail (π : Measure ℝ≥0) [IsFiniteMeasure π] (t : ℝ) : Lp ℝ 2 π :=
  indicatorConstLp 2 (tailSet_measurable t) (measure_ne_top π (tailSet t)) (1 : ℝ)

lemma inner_tail (π : Measure ℝ≥0) [IsFiniteMeasure π] (t : ℝ) (f : Lp ℝ 2 π) :
    ⟪tail π t, f⟫ = ∫ x in tailSet t, f x ∂π := by
  rw [tail, L2.inner_indicatorConstLp_eq_inner_setIntegral]
  simp

lemma inner_tail_self (π : Measure ℝ≥0) [IsFiniteMeasure π] (t : ℝ) :
    ENNReal.ofReal ⟪tail π t, tail π t⟫ = π (tailSet t) := by
  rw [inner_tail]
  have h : (∫ x in tailSet t, tail π t x ∂π) = ∫ _ in tailSet t, (1 : ℝ) ∂π :=
    integral_congr_ae ((ae_restrict_iff' (tailSet_measurable t)).mpr
      (indicatorConstLp_coeFn_mem (p := 2) (hs := tailSet_measurable t)
        (hμs := measure_ne_top π (tailSet t)) (c := (1 : ℝ))))
  rw [h, setIntegral_const, smul_eq_mul, mul_one, measureReal_def,
    ENNReal.ofReal_toReal (measure_ne_top π _)]

lemma time_Iic (r : ℝ) : timeMeasure (Iic r) = ENNReal.ofReal r := by
  rw [timeMeasure, Measure.restrict_apply measurableSet_Iic]
  rw [show Iic r ∩ Ici 0 = Icc 0 r from Set.ext fun _ ↦ and_comm,
    Real.volume_Icc, sub_zero]

lemma tail_moment (π : Measure ℝ≥0) [IsFiniteMeasure π] :
    (∫⁻ t, π (tailSet t) ∂timeMeasure) = ∫⁻ x, (x : ℝ≥0∞) ∂π := by
  have hm : MeasurableSet {p : ℝ × ℝ≥0 | p.1 ≤ (p.2 : ℝ)} :=
    measurableSet_le measurable_fst (measurable_coe_nnreal_real.comp measurable_snd)
  let F (t : ℝ) (x : ℝ≥0) : ℝ≥0∞ := if t ≤ (x : ℝ) then 1 else 0
  have hF : Measurable (Function.uncurry F) :=
    Measurable.ite hm measurable_const measurable_const
  have h1 (t : ℝ) : (∫⁻ x, F t x ∂π) = π (tailSet t) := by
    change (∫⁻ x, (tailSet t).indicator (fun _ ↦ (1 : ℝ≥0∞)) x ∂π) = _
    rw [lintegral_indicator (tailSet_measurable t), lintegral_const, one_mul,
      Measure.restrict_apply_univ]
  have h2 (x : ℝ≥0) : (∫⁻ t, F t x ∂timeMeasure) = (x : ℝ≥0∞) := by
    change (∫⁻ t, (Iic (x : ℝ)).indicator (fun _ ↦ (1 : ℝ≥0∞)) t ∂timeMeasure) = _
    rw [lintegral_indicator measurableSet_Iic, lintegral_const, one_mul,
      Measure.restrict_apply_univ]
    exact (time_Iic (x : ℝ)).trans (ENNReal.ofReal_coe_nnreal (p := x))
  calc
    _ = ∫⁻ t, ∫⁻ x, F t x ∂π ∂timeMeasure := lintegral_congr (fun t ↦ (h1 t).symm)
    _ = ∫⁻ x, ∫⁻ t, F t x ∂timeMeasure ∂π := lintegral_lintegral_swap hF.aemeasurable
    _ = _ := lintegral_congr h2

lemma integrable_coe_of_moment {π : Measure ℝ≥0}
    (hm : (∫⁻ x, (x : ℝ≥0∞) ∂π) < ∞) : Integrable (fun x : ℝ≥0 ↦ (x : ℝ)) π := by
  refine ⟨measurable_coe_nnreal_real.aestronglyMeasurable, ?_⟩
  have hn (x : ℝ≥0) : ‖(x : ℝ)‖ₑ = (x : ℝ≥0∞) := by
    simp only [Real.enorm_eq_ofReal_abs, abs_of_nonneg (NNReal.coe_nonneg x), ENNReal.ofReal_coe_nnreal]
  simpa only [hasFiniteIntegral_iff_enorm, hn] using hm

lemma kernel_layer (π : Measure ℝ≥0) [IsFiniteMeasure π]
    (hm : (∫⁻ x, (x : ℝ≥0∞) ∂π) < ∞) (f : Lp ℝ 2 π) :
    0 ≤ kernelDiagonal π f ∧
      ENNReal.ofReal (kernelDiagonal π f) = ∫⁻ t, ENNReal.ofReal (⟪tail π t, f⟫ ^ 2) ∂timeMeasure := by
  let F (z : ℝ≥0 × ℝ≥0) (t : ℝ) : ℝ :=
    if t ≤ min (z.1 : ℝ) (z.2 : ℝ) then f z.1 * f z.2 else 0
  have hf : Measurable (f : ℝ≥0 → ℝ) := (Lp.stronglyMeasurable f).measurable
  have hF : Measurable (Function.uncurry F) := by
    apply Measurable.ite
    · exact measurableSet_le measurable_snd
        (((measurable_coe_nnreal_real.comp measurable_fst).min
          (measurable_coe_nnreal_real.comp measurable_snd)).comp measurable_fst)
    · exact (hf.comp (measurable_fst.comp measurable_fst)).mul
        (hf.comp (measurable_snd.comp measurable_fst))
    · exact measurable_const
  have hsection (r c : ℝ) (hr : 0 ≤ r) :
      (∫ t, (Iic r).indicator (fun _ ↦ c) t ∂timeMeasure) = r * c := by
    rw [integral_indicator measurableSet_Iic, setIntegral_const, smul_eq_mul,
      measureReal_def, time_Iic, ENNReal.toReal_ofReal hr]
  have hsection_norm (z : ℝ≥0 × ℝ≥0) :
      (∫ t, ‖F z t‖ ∂timeMeasure) = min (z.1 : ℝ) (z.2 : ℝ) * ‖f z.1 * f z.2‖ := by
    calc
      _ = ∫ t, (Iic (min (z.1 : ℝ) (z.2 : ℝ))).indicator (fun _ ↦ ‖f z.1 * f z.2‖) t ∂timeMeasure := by
        refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
        change ‖F z t‖ = if t ≤ min (z.1 : ℝ) (z.2 : ℝ) then ‖f z.1 * f z.2‖ else 0
        by_cases h : t ≤ min (z.1 : ℝ) (z.2 : ℝ)
        · simp only [F, h, if_true]
        · simp only [F, h, if_false, norm_zero]
      _ = _ := hsection _ _ (le_min z.1.2 z.2.2)
  have hsqrt : MemLp (fun x : ℝ≥0 ↦ Real.sqrt (x : ℝ)) 2 π := by
    apply (memLp_two_iff_integrable_sq (by fun_prop)).mpr
    have hs (x : ℝ≥0) : Real.sqrt (x : ℝ) ^ 2 = (x : ℝ) := Real.sq_sqrt x.2
    simpa only [hs] using integrable_coe_of_moment hm
  have hg : Integrable (fun x : ℝ≥0 ↦ Real.sqrt (x : ℝ) * f x) π :=
    hsqrt.integrable_mul (Lp.memLp f)
  have hInt : Integrable (Function.uncurry F) ((π.prod π).prod timeMeasure) := by
    apply (integrable_prod_iff hF.aestronglyMeasurable).mpr
    constructor
    · apply ae_of_all
      intro z
      have hfin : timeMeasure (Iic (min (z.1 : ℝ) (z.2 : ℝ))) ≠ ∞ :=
        (time_Iic _).trans_ne ENNReal.ofReal_ne_top
      exact (integrableOn_const (C := f z.1 * f z.2) hfin).integrable_indicator measurableSet_Iic
    · apply (hg.mul_prod hg).mono hF.aestronglyMeasurable.norm.integral_prod_right'
      apply ae_of_all
      intro z
      change ‖∫ t, ‖F z t‖ ∂timeMeasure‖ ≤ _
      rw [hsection_norm, Real.norm_eq_abs]
      have hnonneg : 0 ≤ min (z.1 : ℝ) (z.2 : ℝ) * ‖f z.1 * f z.2‖ :=
        mul_nonneg (le_min (NNReal.coe_nonneg _) (NNReal.coe_nonneg _)) (norm_nonneg _)
      rw [abs_of_nonneg hnonneg]
      simp only [norm_mul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
      have hmin : min (z.1 : ℝ) (z.2 : ℝ) ≤ Real.sqrt (z.1 : ℝ) * Real.sqrt (z.2 : ℝ) := by
        have hx := NNReal.coe_nonneg z.1
        have hy := NNReal.coe_nonneg z.2
        rw [← Real.sqrt_mul hx (z.2 : ℝ)]
        apply Real.le_sqrt (le_min hx hy) (mul_nonneg hx hy) |>.mpr
        rw [pow_two]
        exact mul_le_mul (min_le_left ..) (min_le_right ..) (le_min hx hy) hx
      calc
        _ ≤ (Real.sqrt (z.1 : ℝ) * Real.sqrt (z.2 : ℝ)) * (|f z.1| * |f z.2|) :=
          mul_le_mul_of_nonneg_right hmin (by positivity)
        _ = _ := by ring
  have hz (z : ℝ≥0 × ℝ≥0) :
      (∫ t, F z t ∂timeMeasure) = min (z.1 : ℝ) (z.2 : ℝ) * (f z.1 * f z.2) :=
    hsection _ _ (le_min z.1.2 z.2.2)
  have ht (t : ℝ) : (∫ z, F z t ∂π.prod π) = ⟪tail π t, f⟫ ^ 2 := by
    rw [inner_tail, ← integral_indicator (tailSet_measurable t), pow_two,
      ← integral_prod_mul]
    apply integral_congr_ae
    exact ae_of_all _ fun z ↦ by
      by_cases h₁ : t ≤ (z.1 : ℝ) <;> by_cases h₂ : t ≤ (z.2 : ℝ) <;>
        simp [F, tailSet, h₁, h₂]
  have hKernel : Integrable (fun z : ℝ≥0 × ℝ≥0 ↦ min (z.1 : ℝ) (z.2 : ℝ) * (f z.1 * f z.2))
      (π.prod π) := by
    simpa only [Function.uncurry, hz] using hInt.integral_prod_left
  have hQ : kernelDiagonal π f = ∫ t, ⟪tail π t, f⟫ ^ 2 ∂timeMeasure := by
    calc
      _ = ∫ z, min (z.1 : ℝ) (z.2 : ℝ) * (f z.1 * f z.2) ∂π.prod π := by
        rw [integral_prod _ hKernel, kernelDiagonal]
        simp_rw [← integral_const_mul]
        congr 1
        ext x
        congr 1
        ext y
        ring
      _ = ∫ z, ∫ t, F z t ∂timeMeasure ∂π.prod π := by simp_rw [hz]
      _ = ∫ t, ⟪tail π t, f⟫ ^ 2 ∂timeMeasure := by
        rw [integral_integral_swap hInt]
        simp_rw [ht]
  constructor
  · rw [hQ]
    exact integral_nonneg (fun _ ↦ sq_nonneg _)
  · rw [hQ, ofReal_integral_eq_lintegral_ofReal]
    · simpa only [Function.uncurry, ht] using hInt.integral_prod_right
    · exact ae_of_all _ fun _ ↦ sq_nonneg _

lemma tail_inner_measurable (π : Measure ℝ≥0) [IsFiniteMeasure π] (f : Lp ℝ 2 π) :
    Measurable (fun t ↦ (⟪tail π t, f⟫ : ℝ)) := by
  have h : StronglyMeasurable (fun z : ℝ × ℝ≥0 ↦ if z.1 ≤ (z.2 : ℝ) then f z.2 else 0) :=
    (Measurable.ite (measurableSet_le measurable_fst
      (measurable_coe_nnreal_real.comp measurable_snd))
      ((Lp.stronglyMeasurable f).measurable.comp measurable_snd) measurable_const).stronglyMeasurable
  convert (h.integral_prod_right' (ν := π)).measurable using 1
  funext t
  rw [inner_tail, ← integral_indicator (tailSet_measurable t)]
  rfl

lemma tail_inner_zero_of_rat (π : Measure ℝ≥0) [IsFiniteMeasure π] (f : Lp ℝ 2 π)
    (h : ∀ r : ℚ, (⟪tail π (r : ℝ), f⟫ : ℝ) = 0) (t : ℝ) : ⟪tail π t, f⟫ = 0 := by
  obtain ⟨u, hmono, hlt, hu⟩ := Real.exists_seq_rat_strictMono_tendsto t
  have hanti : Antitone (fun n ↦ tailSet (u n : ℝ)) := by
    intro i j hij x hx
    change (u j : ℝ) ≤ (x : ℝ) at hx
    exact (Rat.cast_le.mpr (hmono.monotone hij)).trans hx
  have hcap : (⋂ n, tailSet (u n : ℝ)) = tailSet t := by
    ext x
    simp only [mem_iInter, tailSet, mem_ofPred_eq]
    exact ⟨fun hh ↦ le_of_tendsto hu (Eventually.of_forall hh), fun htx n ↦ (hlt n).le.trans htx⟩
  have hf : Integrable (f : ℝ≥0 → ℝ) π :=
    (Lp.memLp f).integrable (by norm_num)
  have ht := tendsto_setIntegral_of_antitone (μ := π) (f := (f : ℝ≥0 → ℝ))
    (fun n ↦ tailSet_measurable (u n : ℝ)) hanti ⟨0, hf.integrableOn⟩
  rw [hcap, ← inner_tail] at ht
  simp_rw [← inner_tail, h] at ht
  exact tendsto_nhds_unique ht tendsto_const_nhds

lemma parseval (π : Measure ℝ≥0) (ι : Type) (b : HilbertBasis ι ℝ (Lp ℝ 2 π))
    (f : Lp ℝ 2 π) : HasSum (fun i ↦ ⟪f, b i⟫ ^ 2) ⟪f, f⟫ := by
  have he : (fun i ↦ ⟪f, b i⟫ ^ 2) = (fun i ↦ ⟪f, b i⟫ * ⟪b i, f⟫) := by
    funext i
    rw [pow_two, real_inner_comm (b i) f]
  rw [he]
  exact b.hasSum_inner_mul_inner f f

set_option maxHeartbeats 1200000 in
theorem trace_ennreal : ∀ (π : Measure ℝ≥0) [IsProbabilityMeasure π],
    (∫⁻ x, (x : ℝ≥0∞) ∂π) < ∞ →
    ∀ (ι : Type) (b : HilbertBasis ι ℝ (Lp ℝ 2 π)),
      (∑' i, ENNReal.ofReal (kernelDiagonal π (b i))) = ∫⁻ x, (x : ℝ≥0∞) ∂π := by
  intro π _ hm ι b
  let score (i : ι) (t : ℝ) : ℝ := ⟪tail π t, b i⟫ ^ 2
  let J : Set ι := ⋃ r : ℚ, Function.support (fun i ↦ score i (r : ℝ))
  have hJ : J.Countable := Set.countable_iUnion fun r ↦ (parseval π ι b (tail π r)).summable.countable_support
  let : Countable J := hJ.to_subtype
  have hzero (i : ι) (hi : i ∉ J) (t : ℝ) : score i t = 0 := by
    change (⟪tail π t, b i⟫ : ℝ) ^ 2 = 0
    rw [tail_inner_zero_of_rat π (b i) ?_ t, zero_pow (by decide)]
    intro r
    have hz : score i (r : ℝ) = 0 := by
      by_contra hn
      exact hi (mem_iUnion.mpr ⟨r, hn⟩)
    exact sq_eq_zero_iff.mp hz
  have hsupport (t : ℝ) : Function.support (fun i ↦ ENNReal.ofReal (score i t)) ⊆ J := by
    intro i hi
    by_contra hn
    apply hi
    change ENNReal.ofReal (score i t) = 0
    rw [hzero i hn t, ENNReal.ofReal_zero]
  have hsupInt : Function.support (fun i ↦ ∫⁻ t, ENNReal.ofReal (score i t) ∂timeMeasure) ⊆ J := by
    intro i hi
    by_contra hn
    apply hi
    simp [hzero i hn]
  calc
    _ = ∑' i, ∫⁻ t, ENNReal.ofReal (score i t) ∂timeMeasure :=
      tsum_congr fun i ↦ (kernel_layer π hm (b i)).2
    _ = ∑' i : J, ∫⁻ t, ENNReal.ofReal (score i t) ∂timeMeasure :=
      (tsum_subtype_eq_of_support_subset hsupInt).symm
    _ = ∫⁻ t, ∑' i : J, ENNReal.ofReal (score i t) ∂timeMeasure :=
      (lintegral_tsum (fun i : J ↦
        ((tail_inner_measurable π (b i)).pow_const 2).ennreal_ofReal.aemeasurable)).symm
    _ = ∫⁻ t, π (tailSet t) ∂timeMeasure := by
      apply lintegral_congr
      intro t
      rw [tsum_subtype_eq_of_support_subset (hsupport t),
        ← ENNReal.ofReal_tsum_of_nonneg (fun i ↦ sq_nonneg _) (parseval π ι b (tail π t)).summable,
        (parseval π ι b (tail π t)).tsum_eq, inner_tail_self]
    _ = _ := tail_moment π

end MinKernelTrace

open MinKernelTrace

theorem OMA.solution : type_of% @OMA.S_mo_314156.main := by
  intro π _ hm ι b
  let a (i : ι) := kernelDiagonal π (b i)
  have ha (i : ι) : 0 ≤ a i := (kernel_layer π hm (b i)).1
  have hTrace : (∑' i, ENNReal.ofReal (a i)) = ∫⁻ x, (x : ℝ≥0∞) ∂π := trace_ennreal π hm ι b
  have hfin : (∑' i, ENNReal.ofReal (a i)) ≠ ∞ := (hTrace.trans_lt hm).ne
  have hSum : Summable a := by
    have hs : Summable (fun i ↦ ((a i).toNNReal : ℝ)) :=
      ENNReal.tsum_coe_ne_top_iff_summable_coe.mp hfin
    simpa only [Real.coe_toNNReal _ (ha _)] using hs
  have hIntegral :
      ENNReal.ofReal (∫ x, (x : ℝ) ∂π) = ∫⁻ x, (x : ℝ≥0∞) ∂π := by
    rw [ofReal_integral_eq_lintegral_ofReal (integrable_coe_of_moment hm)
      (ae_of_all _ fun x ↦ NNReal.coe_nonneg x)]
    simp only [ENNReal.ofReal_coe_nnreal]
  have he : ENNReal.ofReal (∑' i, a i) = ENNReal.ofReal (∫ x, (x : ℝ) ∂π) :=
    (ENNReal.ofReal_tsum_of_nonneg ha hSum).trans (hTrace.trans hIntegral.symm)
  have he' := congrArg ENNReal.toReal he
  rw [ENNReal.toReal_ofReal (tsum_nonneg ha),
    ENNReal.toReal_ofReal (integral_nonneg fun x ↦ NNReal.coe_nonneg x)] at he'
  exact he' ▸ hSum.hasSum
