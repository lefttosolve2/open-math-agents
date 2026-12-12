import OMAStatements.S_mo_194231

open OMA.S_mo_194231
open MeasureTheory FourierTransform Filter Topology
open scoped SchwartzMap ENNReal

namespace OMA.P_mo_194231

theorem fourier_ae {f : Plane → ℂ} (h₁ : Integrable f) (h₂ : MemLp f 2 volume) :
    ((𝓕 (h₂.toLp f) : H) : Plane → ℂ) =ᵐ[volume] 𝓕 f := by
  let p : H := 𝓕 (h₂.toLp f)
  change (p : Plane → ℂ) =ᵐ[volume] 𝓕 f
  have hc : Continuous (𝓕 f) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar continuous_inner h₁
  refine ae_eq_of_integral_contDiff_smul_eq ((Lp.memLp p).locallyIntegrable (by norm_num))
    hc.locallyIntegrable ?_
  intro g hg hg'
  have hs : HasCompactSupport (Complex.ofRealCLM ∘ g) := hg'.comp_left rfl
  have hd := Complex.ofRealCLM.contDiff.comp hg
  let G := hs.toSchwartzMap hd
  have he := congrArg (fun d : 𝓢'(Plane, ℂ) => d G)
    (Lp.fourier_toTemperedDistribution_eq (h₂.toLp f))
  simp only [TemperedDistribution.fourier_apply, Lp.toTemperedDistribution_apply] at he
  have hfub := VectorFourier.integral_fourierIntegral_smul_eq_flip
    (L := innerₗ Plane) (μ := volume) (ν := volume)
    Real.continuous_fourierChar continuous_inner h₁ (G.integrable (μ := volume))
  rw [flip_innerₗ] at hfub
  change (∫ x, 𝓕 f x • G x) = ∫ x, f x • 𝓕 (G : Plane → ℂ) x at hfub
  calc
    _ = ∫ x, G x • p x := rfl
    _ = ∫ x, (𝓕 G) x • (h₂.toLp f) x := he.symm
    _ = ∫ x, f x • 𝓕 (G : Plane → ℂ) x := by
      apply integral_congr_ae
      filter_upwards [h₂.coeFn_toLp] with x hx
      rw [hx, SchwartzMap.fourier_coe, smul_eq_mul, smul_eq_mul, mul_comm]
    _ = ∫ x, 𝓕 f x • G x := hfub.symm
    _ = _ := by
      congr with x
      change 𝓕 f x * (g x : ℂ) = (g x : ℂ) * 𝓕 f x
      exact mul_comm _ _

theorem moment_sum (a b t : ℝ) (n : ℕ) (w : Plane)
    (hf : IntegrableOn (signal a b t) (Metric.closedBall (0 : Plane) n)) :
    HasSum (moment a b t n w)
      (∫ x in Metric.closedBall (0 : Plane) (n : ℝ),
        Complex.exp (-((inner ℝ x w : ℝ) : ℂ) * Complex.I) * signal a b t x) := by
  let s := Metric.closedBall (0 : Plane) (n : ℝ)
  let z (x : Plane) : ℂ := -((inner ℝ x w : ℝ) : ℂ) * Complex.I
  let c (k : ℕ) : ℝ := ((n : ℝ) * ‖w‖) ^ k / k.factorial
  have hc : Summable c := NormedSpace.expSeries_div_summable _
  have hz : Continuous z := by fun_prop
  refine hasSum_integral_of_dominated_convergence
    (fun k x => c k * ‖signal a b t x‖) ?_ ?_ ?_ ?_ ?_
  · intro k
    exact (((hz.pow k).div_const _).aestronglyMeasurable.mul hf.aestronglyMeasurable)
  · intro k
    filter_upwards [ae_restrict_mem (μ := (volume : Measure Plane))
      (s := s) Metric.isClosed_closedBall.measurableSet] with x hx
    have hxn : ‖x‖ ≤ n := by simpa [s, Metric.mem_closedBall, dist_zero_right] using hx
    have hzw : ‖z x‖ ≤ (n : ℝ) * ‖w‖ := by
      simp only [z, norm_mul, norm_neg, Complex.norm_real, Complex.norm_I, mul_one,
        Real.norm_eq_abs]
      exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hxn (norm_nonneg _))
    change ‖z x ^ k / (k.factorial : ℂ) * signal a b t x‖ ≤ _
    simp only [norm_mul, norm_div, norm_pow, Complex.norm_natCast, c]
    gcongr
  · exact ae_of_all _ fun x => hc.mul_right _
  · simpa only [tsum_mul_right] using hf.norm.const_mul (∑' k, c k)
  · exact ae_of_all _ fun x => by
      simpa only [← Complex.exp_eq_exp_ℂ] using
        (NormedSpace.expSeries_div_hasSum_exp (z x)).mul_right (signal a b t x)

theorem norm_sq (p : H) : ‖p‖ ^ 2 = ∫ x, ‖p x‖ ^ 2 := by
  rw [Lp.norm_def, toReal_eLpNorm (Lp.aestronglyMeasurable p),
    lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by simp) (Lp.aestronglyMeasurable p)]
  have hpow : (2 : ℝ) = (2 : ℕ) := rfl
  simp only [ENNReal.toReal_ofNat, hpow, Real.rpow_natCast]
  rw [show (((2 : ℕ) : ℝ)⁻¹) = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]
  exact Real.sq_sqrt (integral_nonneg fun x => sq_nonneg _)

end OMA.P_mo_194231

open OMA.P_mo_194231

set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_mo_194231.main := by
  intro a b t _ _ _ hf
  let s (n : ℕ) := Metric.closedBall (0 : Plane) (n : ℝ)
  let f := signal a b t
  have hs (n : ℕ) : MeasurableSet (s n) := Metric.isClosed_closedBall.measurableSet
  have h₁ (n : ℕ) : IntegrableOn f (s n) := by
    letI : IsFiniteMeasure ((volume : Measure Plane).restrict (s n)) :=
      isFiniteMeasure_restrict.mpr (isCompact_closedBall _ _).measure_ne_top
    exact (hf.restrict (s n)).integrable (by norm_num)
  constructor
  · exact fun n w => (moment_sum a b t n w (h₁ n)).summable
  let q (n : ℕ) : H := (hf.indicator (hs n)).toLp ((s n).indicator f)
  let P (n : ℕ) : H := 𝓕 (q n)
  have ht (n : ℕ) : ‖P n - 𝓕 (hf.toLp f)‖ ^ 2 =
      ∫ x in (s n)ᶜ, ‖f x‖ ^ 2 := by
    let T := Lp.fourierTransformₗᵢ Plane ℂ
    change ‖T (q n) - T (hf.toLp f)‖ ^ 2 = _
    rw [← map_sub, T.norm_map, norm_sq, ← integral_indicator (hs n).compl]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (q n) (hf.toLp f),
      (hf.indicator (hs n)).coeFn_toLp, hf.coeFn_toLp] with x hx hy hz
    rw [hx, Pi.sub_apply, show q n x = (s n).indicator f x from hy, hz]
    by_cases h : x ∈ s n <;> simp [Set.indicator, h, f]
  refine ⟨P, ?_, ?_, ?_⟩
  · intro n
    have hi : Integrable ((s n).indicator f) := (integrable_indicator_iff (hs n)).2 (h₁ n)
    filter_upwards [fourier_ae hi (hf.indicator (hs n))] with ξ hξ
    rw [show P n ξ = 𝓕 ((s n).indicator f) ξ from hξ, Real.fourier_eq',
      (moment_sum a b t n ((2 * Real.pi) • ξ) (h₁ n)).tsum_eq, ← integral_indicator (hs n)]
    apply integral_congr_ae
    exact ae_of_all _ fun x => by
      by_cases hx : x ∈ s n <;>
        simp [Set.indicator, hx, inner_smul_right, smul_eq_mul, neg_mul, f]
  · exact ht
  · have he : ⋂ n : ℕ, (s n)ᶜ = ∅ := by
      rw [← Set.compl_iUnion]
      simp [s, Metric.iUnion_closedBall_nat]
    have ha : Antitone fun n => (s n)ᶜ := fun i j hij =>
      Set.compl_subset_compl.mpr (Metric.closedBall_subset_closedBall (by exact_mod_cast hij))
    have hlim := tendsto_setIntegral_of_antitone (fun n => (hs n).compl) ha
      ⟨0, ((memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).1 hf).integrableOn⟩
    rw [he, setIntegral_empty] at hlim
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using
      (Real.continuous_sqrt.continuousAt.tendsto.comp (hlim.congr fun n => (ht n).symm))
