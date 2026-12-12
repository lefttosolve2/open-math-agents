import OMAStatements.S_mo_194231
import Mathlib

-- Problem: mo-194231
-- Upstream: https://mathoverflow.net/questions/194231
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

open MeasureTheory FourierTransform Filter Topology
noncomputable section


noncomputable section
namespace OMA.Aux_mo_194231

open OMA.S_mo_194231
open scoped SchwartzMap TemperedDistribution ContDiff

private def ball (n : ℕ) : Set Plane := Metric.closedBall 0 (n : ℝ)

private theorem ball_measurable (n : ℕ) : MeasurableSet (ball n) :=
  Metric.isClosed_closedBall.measurableSet

private theorem integrableOn_ball {f : Plane → ℂ} (hf : MemLp f 2 volume) (n : ℕ) :
    IntegrableOn f (ball n) volume := by
  have : IsFiniteMeasure ((volume : Measure Plane).restrict (ball n)) :=
    ⟨by simpa [ball] using
      (isCompact_closedBall (0 : Plane) (n : ℝ)).measure_lt_top (μ := volume)⟩
  exact (hf.restrict (ball n)).integrable (by norm_num)

private theorem fourier_ae {f : Plane → ℂ} (h₁ : Integrable f)
    (h₂ : MemLp f 2 volume) :
    (⇑(𝓕 (h₂.toLp f) : H)) =ᵐ[volume] (𝓕 f : Plane → ℂ) := by
  apply ae_eq_of_integral_contDiff_smul_eq
  · exact (Lp.memLp _).locallyIntegrable (by norm_num)
  · exact (VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ h₁).locallyIntegrable
  intro g hg hgcompact
  have hc : HasCompactSupport (Complex.ofRealCLM ∘ g) := hgcompact.comp_left rfl
  have hd : ContDiff ℝ ∞ (Complex.ofRealCLM ∘ g) := by fun_prop
  let u := hc.toSchwartzMap hd
  have he := congrArg (fun T : 𝓢'(Plane, ℂ) => T u)
    (Lp.fourier_toTemperedDistribution_eq (h₂.toLp f))
  simp only [TemperedDistribution.fourier_apply, Lp.toTemperedDistribution_apply] at he
  have he' : (∫ x, (𝓕 u) x • f x) = ∫ x, u x • (𝓕 (h₂.toLp f) : H) x := by
    refine Eq.trans (integral_congr_ae ?_) he
    filter_upwards [h₂.coeFn_toLp] with x hx
    rw [hx]
  have hswap : (∫ x, 𝓕 (u : Plane → ℂ) x • f x) =
      ∫ x, u x • 𝓕 f x := by
    change (∫ x, VectorFourier.fourierIntegral Real.fourierChar volume
      (innerₗ Plane) (u : Plane → ℂ) x • f x) =
        ∫ x, u x • VectorFourier.fourierIntegral Real.fourierChar volume (innerₗ Plane) f x
    simpa only [flip_innerₗ] using
      (VectorFourier.integral_fourierIntegral_smul_eq_flip (L := innerₗ Plane)
        Real.continuous_fourierChar continuous_inner
        (u.integrable : Integrable (u : Plane → ℂ) volume) h₁)
  simpa [u, Function.comp_def, Complex.real_smul] using he'.symm.trans hswap

private def phase (w x : Plane) : ℂ := -((inner ℝ x w : ℝ) : ℂ) * Complex.I

private theorem moment_sum (a b t : ℝ) (hf : MemLp (signal a b t) 2 volume)
    (n : ℕ) (w : Plane) :
    HasSum (moment a b t n w)
      (∫ x in ball n, Complex.exp (phase w x) * signal a b t x) := by
  let μ := (volume : Measure Plane).restrict (ball n)
  let F (k : ℕ) (x : Plane) := (phase w x ^ k / (k.factorial : ℂ)) * signal a b t x
  let c (k : ℕ) : ℝ := ((n : ℝ) * ‖w‖) ^ k / k.factorial
  have hf₁ : Integrable (signal a b t) μ := integrableOn_ball hf n
  have hbound (k : ℕ) : ∀ᵐ x ∂μ, ‖F k x‖ ≤ c k * ‖signal a b t x‖ := by
    filter_upwards [ae_restrict_mem (ball_measurable n)] with x hx
    have hxn : ‖x‖ ≤ n := by simpa [ball, Metric.mem_closedBall, dist_zero_right] using hx
    have hp : ‖phase w x‖ ≤ (n : ℝ) * ‖w‖ := by
      simpa [phase, norm_mul, Real.norm_eq_abs] using
        (abs_real_inner_le_norm x w).trans (mul_le_mul_of_nonneg_right hxn (norm_nonneg w))
    simp only [F, c, norm_mul, norm_div, norm_pow, Complex.norm_natCast]
    gcongr
  have hdom (k : ℕ) : Integrable (fun x => c k * ‖signal a b t x‖) μ :=
    hf₁.norm.const_mul _
  have hi (k : ℕ) : Integrable (F k) μ := by
    refine (hdom k).mono' ?_ (hbound k)
    have hcontinuous : Continuous (fun x => phase w x ^ k / (k.factorial : ℂ)) := by
      unfold phase
      fun_prop
    exact hcontinuous.aestronglyMeasurable.mul hf₁.aestronglyMeasurable
  have hs : Summable (fun k => ∫ x, ‖F k x‖ ∂μ) := by
    apply ((Real.summable_pow_div_factorial ((n : ℝ) * ‖w‖)).mul_right
      (∫ x, ‖signal a b t x‖ ∂μ)).of_nonneg_of_le
    · exact fun k => integral_nonneg (fun _ => norm_nonneg _)
    · intro k
      change (∫ x, ‖F k x‖ ∂μ) ≤ c k * ∫ x, ‖signal a b t x‖ ∂μ
      rw [← integral_const_mul]
      exact integral_mono_ae (hi k).norm (hdom k) (hbound k)
  have he : (∫ x, ∑' k, F k x ∂μ) =
      ∫ x, Complex.exp (phase w x) * signal a b t x ∂μ := by
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun x => by
      simpa only [F, Complex.exp_eq_exp_ℂ] using
        ((NormedSpace.expSeries_div_hasSum_exp (phase w x)).mul_right (signal a b t x)).tsum_eq
  exact he ▸ hasSum_integral_of_summable_integral_norm hi hs

private theorem fourier_cutoff (f : Plane → ℂ) (n : ℕ) (ξ : Plane) :
    𝓕 ((ball n).indicator f) ξ =
      ∫ x in ball n, Complex.exp (phase ((2 * Real.pi) • ξ) x) * f x := by
  rw [Real.fourier_eq', ← integral_indicator (ball_measurable n)]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro x
  by_cases hx : x ∈ ball n
  · simp only [Set.indicator_of_mem hx, smul_eq_mul, phase, real_inner_smul_right]
    push_cast
    ring_nf
  · simp [Set.indicator_of_notMem hx]

private theorem norm_sq_integral (v : H) :
    ‖v‖ ^ 2 = ∫ x : Plane, ‖v x‖ ^ 2 := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), L2.inner_def,
    ← integral_re (L2.integrable_inner v v)]
  simp only [inner_self_eq_norm_sq_to_K, RCLike.re_ofReal_pow]

private theorem cutoff_error {f : Plane → ℂ} (hf : MemLp f 2 volume) (n : ℕ) :
    ‖(hf.indicator (ball_measurable n)).toLp ((ball n).indicator f) - hf.toLp f‖ ^ 2 =
      ∫ x in (ball n)ᶜ, ‖f x‖ ^ 2 := by
  rw [norm_sq_integral, ← integral_indicator (ball_measurable n).compl]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub
    ((hf.indicator (ball_measurable n)).toLp ((ball n).indicator f)) (hf.toLp f),
    (hf.indicator (ball_measurable n)).coeFn_toLp, hf.coeFn_toLp] with x hx hcut hfull
  rw [hx, Pi.sub_apply, hcut, hfull]
  by_cases hb : x ∈ ball n
  · have hc : x ∉ (ball n)ᶜ := by simpa using hb
    simp [Set.indicator_of_mem hb, Set.indicator_of_notMem hc]
  · have hc : x ∈ (ball n)ᶜ := hb
    simp [Set.indicator_of_notMem hb, Set.indicator_of_mem hc]

private theorem energy_tendsto_zero {f : Plane → ℂ} (hf : MemLp f 2 volume) :
    Tendsto (fun n => ∫ x in (ball n)ᶜ, ‖f x‖ ^ 2) atTop (𝓝 0) := by
  have hc : AECover (volume : Measure Plane) atTop ball :=
    aecover_closedBall tendsto_natCast_atTop_atTop
  have hi : Integrable (fun x => ‖f x‖ ^ 2) volume :=
    hf.integrable_norm_pow (p := 2) (by norm_num)
  have ht := (hc.integral_tendsto_of_countably_generated hi).const_sub
    (∫ x, ‖f x‖ ^ 2)
  rw [sub_self] at ht
  refine ht.congr (fun n => ?_)
  rw [setIntegral_compl (ball_measurable n) hi]

end OMA.Aux_mo_194231

open OMA.S_mo_194231 OMA.Aux_mo_194231 in
theorem OMA.solution : type_of% @OMA.S_mo_194231.main := by
  intro a b t _ _ _ hf
  let f := signal a b t
  let hcut (n : ℕ) : MemLp ((ball n).indicator f) 2 volume :=
    hf.indicator (ball_measurable n)
  let P (n : ℕ) : H := 𝓕 ((hcut n).toLp ((ball n).indicator f))
  have herr (n : ℕ) : ‖P n - 𝓕 (hf.toLp f)‖ ^ 2 = ∫ x in (ball n)ᶜ, ‖f x‖ ^ 2 := by
    let T := Lp.fourierTransformₗᵢ Plane ℂ
    change ‖T ((hcut n).toLp ((ball n).indicator f)) - T (hf.toLp f)‖ ^ 2 = _
    rw [← map_sub T, T.norm_map]
    exact cutoff_error hf n
  refine ⟨fun n w => (moment_sum a b t hf n w).summable, P, ?_, herr, ?_⟩
  · intro n
    have h₁ : Integrable ((ball n).indicator f) :=
      (integrableOn_ball hf n).integrable_indicator (ball_measurable n)
    filter_upwards [fourier_ae h₁ (hcut n)] with ξ hξ
    exact hξ.trans ((fourier_cutoff f n ξ).trans
      (moment_sum a b t hf n ((2 * Real.pi) • ξ)).tsum_eq.symm)
  · apply tendsto_iff_norm_sub_tendsto_zero.mpr
    have ht := (energy_tendsto_zero hf).congr (fun n => (herr n).symm)
    have hroot := Real.continuous_sqrt.continuousAt.tendsto.comp ht
    simpa [Function.comp_def, Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg _)] using hroot
