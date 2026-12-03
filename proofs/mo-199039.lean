import OMAStatements.S_mo_199039
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

/-!
Finite-dimensional Gaussian averaging turns continuity of the characteristic functional
into a uniform bound on the probability of a large dual norm. Fourier inversion and
Cauchy–Schwarz give the point evaluation bound needed to control the Gaussian test in
Lᵖ. A countable dense family of Schwartz tests then gives the almost-sure bound.
-/

namespace OMA.S_mo_199039

open MeasureTheory FourierTransform Filter Set Topology
open scoped SchwartzMap ENNReal

noncomputable section

lemma weight_growth (r : ℝ) : (weight r).HasTemperateGrowth :=
  Function.hasTemperateGrowth_one_add_norm_sq_rpow ℝ (r / 2)

lemma weight_pos (r x : ℝ) : 0 < weight r x := by
  unfold weight
  positivity

lemma weightedTest_val (r : ℝ) (f : Test) (x : ℝ) :
    weightedTest r f x = weight r x * f x :=
  SchwartzMap.smulLeftCLM_apply_apply (weight_growth r) f x

lemma frequencyWeight_val (s : ℝ) (f : 𝓢(ℝ, ℂ)) (x : ℝ) :
    frequencyWeight s f x = (weight s x : ℂ) * f x := by
  rw [frequencyWeight, SchwartzMap.smulLeftCLM_apply_apply (weight_growth s)]
  rfl

lemma weight_mul_neg (s x : ℝ) : weight (-s) x * weight s x = 1 := by
  unfold weight
  rw [← Real.rpow_add (by positivity : 0 < 1 + ‖x‖ ^ 2)]
  rw [show -s / 2 + s / 2 = 0 by ring, Real.rpow_zero]

lemma weight_sq (s x : ℝ) : weight s x ^ 2 = (1 + ‖x‖ ^ 2) ^ s := by
  unfold weight
  rw [pow_two, ← Real.rpow_add (by positivity : 0 < 1 + ‖x‖ ^ 2)]
  congr 1
  ring

lemma integrable_weight_neg_sq {s : ℝ} (hs : 1 / 2 < s) :
    Integrable (fun x : ℝ ↦ weight (-s) x ^ 2) volume := by
  simp_rw [weight_sq]
  convert (integrable_rpow_neg_one_add_norm_sq (μ := (volume : Measure ℝ))
    (r := 2 * s) (by simpa using (show (1 : ℝ) < 2 * s by linarith))) using 2
  congr 1
  ring

lemma weight_memLp_two {s : ℝ} (hs : 1 / 2 < s) :
    MemLp (weight (-s)) 2 (volume : Measure ℝ) :=
  (memLp_two_iff_integrable_sq (weight_growth _).1.continuous.aestronglyMeasurable).2
    (integrable_weight_neg_sq hs)

lemma fourier_eval_bound (g : 𝓢(ℝ, ℂ)) (x : ℝ) :
    ‖g x‖ ≤ ∫ y, ‖𝓕 g y‖ := by
  have hv : 𝓕⁻ (𝓕 g : 𝓢(ℝ, ℂ)) = g := fourierInv_fourier_eq g
  calc
    ‖g x‖ = ‖(𝓕⁻ (𝓕 g : 𝓢(ℝ, ℂ)) : 𝓢(ℝ, ℂ)) x‖ := by rw [hv]
    _ ≤ _ := by
      rw [SchwartzMap.fourierInv_coe]
      exact VectorFourier.norm_fourierIntegral_le_integral_norm _ _ _ _ _

lemma sobolev_eval_bound (s r : ℝ) (hs : 1 / 2 < s) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (f : Test) (x : ℝ),
      ‖weightedTest r f x‖ ≤ C * ‖sobolevTest s r f‖ := by
  let C := (∫ y : ℝ, ‖weight (-s) y‖ ^ (2 : ℝ)) ^ (1 / 2 : ℝ)
  refine ⟨C, by positivity, ?_⟩
  intro f x
  let g : 𝓢(ℝ, ℂ) := SchwartzMap.postcompCLM Complex.ofRealCLM (weightedTest r f)
  let G : 𝓢(ℝ, ℂ) := frequencyWeight s (𝓕 g)
  have hg : ‖weightedTest r f x‖ = ‖g x‖ := by
    simp [g, SchwartzMap.postcompCLM_apply]
  have hpoint (y : ℝ) : ‖𝓕 g y‖ = ‖weight (-s) y‖ * ‖G y‖ := by
    rw [show G y = (weight s y : ℂ) * (𝓕 g) y from frequencyWeight_val s (𝓕 g) y,
      norm_mul, Complex.norm_real, ← mul_assoc, ← norm_mul, weight_mul_neg, norm_one, one_mul]
  have hL2 : ‖sobolevTest s r f‖ = (∫ y, ‖G y‖ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
    change ‖G.toLp 2 volume‖ = _
    rw [SchwartzMap.norm_toLp' (by norm_num) (by simp)]
    norm_num
  rw [hg, hL2]
  apply (fourier_eval_bound g x).trans
  simp_rw [hpoint]
  have hconj : (2 : ℝ).HolderConjugate 2 := by
    rw [Real.holderConjugate_iff]; norm_num
  have h1 : MemLp (fun y : ℝ ↦ ‖weight (-s) y‖) (ENNReal.ofReal 2) volume := by
    simpa using (weight_memLp_two hs).norm
  have h2 : MemLp (fun y : ℝ ↦ ‖G y‖) (ENNReal.ofReal 2) volume := by
    simpa using (G.memLp 2 volume).norm
  simpa [C] using integral_mul_norm_le_Lp_mul_Lq hconj h1 h2

lemma sobolev_injective (s r : ℝ) (hs : 1 / 2 < s) :
    Function.Injective (sobolevTest s r) := by
  obtain ⟨C, _, hC⟩ := sobolev_eval_bound s r hs
  apply (injective_iff_map_eq_zero _).mpr
  intro f hf
  ext x
  have hh := hC f x
  rw [hf, norm_zero, mul_zero, norm_le_zero_iff, weightedTest_val] at hh
  simpa [(weight_pos r x).ne'] using hh

def derivativeTest : ℕ → Test →L[ℝ] Test
  | 0 => ContinuousLinearMap.id ℝ Test
  | n + 1 => (SchwartzMap.derivCLM ℝ ℝ).comp (derivativeTest n)

lemma derivativeTest_val (n : ℕ) (f : Test) :
    ⇑(derivativeTest n f) = iteratedDeriv n f := by
  induction n with
  | zero => simp [derivativeTest]
  | succ n ih =>
    ext x
    simp [derivativeTest, SchwartzMap.derivCLM_apply, iteratedDeriv_succ, ih]

def seminormTest (i : ℕ × ℕ) : Test →L[ℝ] Test :=
  (SchwartzMap.smulLeftCLM ℝ (fun x : ℝ ↦ x ^ i.1)).comp (derivativeTest i.2)

lemma seminormTest_val (i : ℕ × ℕ) (f : Test) (x : ℝ) :
    ‖seminormTest i f x‖ = ‖x‖ ^ i.1 * ‖iteratedFDeriv ℝ i.2 f x‖ := by
  have hi : (fun x : ℝ ↦ x ^ i.1).HasTemperateGrowth := by fun_prop
  rw [seminormTest, ContinuousLinearMap.comp_apply, SchwartzMap.smulLeftCLM_apply_apply hi]
  simp [norm_pow, derivativeTest_val, norm_iteratedFDeriv_eq_norm_iteratedDeriv]

/-- Each Schwartz seminorm is controlled by an L² norm of a weighted derivative. -/
lemma test_secondCountable : SecondCountableTopology Test := by
  have : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by simp⟩
  let A (i : ℕ × ℕ) := (sobolevTest 1 0).comp (seminormTest i)
  let F (f : Test) (i : ℕ × ℕ) := A i f
  have hcont : Continuous F := continuous_pi (fun i ↦ (A i).continuous)
  obtain ⟨C, hC, hpoint⟩ := sobolev_eval_bound 1 0 (by norm_num)
  have hbound (i : ℕ × ℕ) (f : Test) :
      schwartzSeminormFamily ℝ ℝ ℝ i f ≤ C * ‖A i f‖ := by
    change SchwartzMap.seminorm ℝ i.1 i.2 f ≤ _
    apply SchwartzMap.seminorm_le_bound ℝ _ _ _ (mul_nonneg hC (norm_nonneg _))
    intro x
    rw [← seminormTest_val]
    simpa [weightedTest_val, weight, A] using hpoint (seminormTest i f) x
  apply Topology.IsInducing.secondCountableTopology (f := F)
  rw [Topology.isInducing_iff_nhds]
  intro f
  apply le_antisymm (hcont.tendsto f).le_comap
  rw [← tendsto_id']
  apply ((schwartz_withSeminorms ℝ ℝ ℝ).tendsto_nhds _ _).2
  intro i ε hε
  have hf : Tendsto F (comap F (𝓝 (F f))) (𝓝 (F f)) := tendsto_comap
  have hi := (tendsto_pi_nhds.mp hf) i
  have hnorm : Tendsto (fun g : Test ↦ C * ‖A i (g - f)‖)
      (comap F (𝓝 (F f))) (𝓝 0) := by
    simpa [F, map_sub] using (tendsto_const_nhds (x := C)).mul (hi.sub (tendsto_const_nhds (x := A i f))).norm
  filter_upwards [(tendsto_order.mp hnorm).2 ε hε] with g hg
  exact (hbound i (g - f)).trans_lt hg

end
end OMA.S_mo_199039

namespace OMA.S_mo_199039

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped SchwartzMap ENNReal

noncomputable section

abbrev asCLM (u : RealTempered) : Test →L[ℝ] ℝ := u

lemma eval_measurable (f : Test) : Measurable (fun u : RealTempered ↦ u f) := by
  rw [measurable_iff_comap_le]
  exact le_iSup (fun g : Test ↦ (borel ℝ).comap (fun u : RealTempered ↦ u g)) f

def loss (y : ℝ) : ℝ := 1 - Real.cos y

lemma loss_nonneg (y : ℝ) : 0 ≤ loss y := sub_nonneg.mpr (Real.cos_le_one y)

lemma loss_le_two (y : ℝ) : loss y ≤ 2 := by
  have := Real.neg_one_le_cos y
  unfold loss
  linarith

lemma integrable_bounded_of_measurable {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {f : Ω → ℝ}
    (hf : Measurable f) (C : ℝ) (hC : ∀ x, ‖f x‖ ≤ C) : Integrable f μ :=
  (integrable_const C).mono' hf.aestronglyMeasurable (Eventually.of_forall hC)

lemma integrable_loss {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {g : Ω → ℝ} (hg : Measurable g) :
    Integrable (fun x ↦ loss (g x)) μ :=
  integrable_bounded_of_measurable ((by unfold loss; fun_prop : Measurable loss).comp hg)
    2 (fun x ↦ by rw [Real.norm_of_nonneg (loss_nonneg _)]; apply loss_le_two)

lemma integral_loss_eq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {g : Ω → ℝ} (hg : Measurable g) :
    ∫ x, loss (g x) ∂μ = 1 - (∫ x, Complex.exp ((g x : ℂ) * Complex.I) ∂μ).re := by
  have hI : Integrable (fun x ↦ Complex.exp ((g x : ℂ) * Complex.I)) μ :=
    (integrable_const (1 : ℝ)).mono' (by fun_prop)
      (Eventually.of_forall fun x ↦ (Complex.norm_exp_ofReal_mul_I _).le)
  have hre : (∫ x, (Complex.exp ((g x : ℂ) * Complex.I)).re ∂μ) =
      (∫ x, Complex.exp ((g x : ℂ) * Complex.I) ∂μ).re := integral_re hI
  rw [← hre]
  have hh : (fun x ↦ (Complex.exp ((g x : ℂ) * Complex.I)).re) = fun x ↦ Real.cos (g x) := by
    ext x
    rw [Complex.exp_mul_I, Complex.add_re, Complex.cos_ofReal_re, Complex.mul_re,
      Complex.I_re, Complex.I_im, Complex.sin_ofReal_im]
    ring
  rw [hh]
  have hi : Integrable (fun x ↦ Real.cos (g x)) μ :=
    integrable_bounded_of_measurable (Real.continuous_cos.measurable.comp hg) 1
      (by simpa only [Real.norm_eq_abs] using fun x ↦ Real.abs_cos_le_one (g x))
  simp [loss, integral_sub (integrable_const _) hi]

lemma loss_char (μ : Measure RealTempered) [IsProbabilityMeasure μ] (f : Test) :
    ∫ u, loss (u f) ∂μ = 1 - (characteristic μ f).re :=
  integral_loss_eq (eval_measurable f)

lemma loss_char_le (μ : Measure RealTempered) [IsProbabilityMeasure μ] (f : Test) :
    1 - (characteristic μ f).re ≤ 2 :=
  (loss_char μ f).symm.trans_le <| by
    simpa using integral_mono (integrable_loss (μ := μ) (eval_measurable f))
      (integrable_const (2 : ℝ)) (fun _ ↦ loss_le_two _)

lemma loss_char_zero (μ : Measure RealTempered) [IsProbabilityMeasure μ] :
    1 - (characteristic μ 0).re = 0 := by
  rw [← loss_char]
  simp [loss, show ∀ u : RealTempered, u 0 = 0 from fun u ↦ (asCLM u).map_zero]

lemma characteristic_control (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (μ : Measure RealTempered) [IsProbabilityMeasure μ]
    (χ : Lp ℝ p (volume : Measure ℝ) → ℂ) (hχ : Continuous χ)
    (hχf : ∀ f : Test, χ (f.toLp p volume) = characteristic μ f)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ f : Test,
      1 - (characteristic μ f).re ≤ ε + A * ‖f.toLp p volume‖ ^ p.toReal := by
  have h₀ : 1 - (χ 0).re = 0 := by
    have hz : (0 : Test).toLp p volume = 0 :=
      (SchwartzMap.toLpCLM ℝ ℝ p volume).map_zero
    simpa only [← hχf 0, hz] using loss_char_zero μ
  have hc : Continuous (fun v ↦ 1 - (χ v).re) :=
    continuous_const.sub (Complex.continuous_re.comp hχ)
  have hnear : ∀ᶠ v in 𝓝 (0 : Lp ℝ p (volume : Measure ℝ)), 1 - (χ v).re < ε :=
    hc.continuousAt.eventually (Iio_mem_nhds (by simpa only [h₀] using hε))
  obtain ⟨δ, hδ, hδf⟩ := Metric.eventually_nhds_iff.mp hnear
  refine ⟨2 / δ ^ p.toReal, by positivity, ?_⟩
  intro f
  by_cases h : ‖f.toLp p volume‖ < δ
  · have hl := hδf (show dist (f.toLp p volume) 0 < δ by simpa using h)
    rw [hχf f] at hl
    exact hl.le.trans (le_add_of_nonneg_right (by positivity))
  · have hpow : δ ^ p.toReal ≤ ‖f.toLp p volume‖ ^ p.toReal :=
      Real.rpow_le_rpow hδ.le (le_of_not_gt h) ENNReal.toReal_nonneg
    apply (loss_char_le μ f).trans
    have hprod := mul_le_mul_of_nonneg_left hpow
      (show 0 ≤ 2 / δ ^ p.toReal by positivity)
    rw [div_mul_cancel₀ _ (Real.rpow_pos_of_pos hδ _).ne'] at hprod
    linarith

section Gaussian

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

lemma gaussian_integral_sq (L : E →L[ℝ] ℝ) :
    ∫ x, L x ^ 2 ∂(stdGaussian E) = ‖L‖ ^ 2 := by
  rw [← variance_dual_stdGaussian L, variance_eq_integral L.continuous.aemeasurable]
  simp [integral_strongDual_stdGaussian]

lemma gaussian_loss (L : E →L[ℝ] ℝ) :
    ∫ x, loss (L x) ∂(stdGaussian E) = 1 - Real.exp (- ‖L‖ ^ 2 / 2) := by
  rw [integral_loss_eq L.continuous.measurable]
  change 1 - (charFunDual (stdGaussian E) L).re = _
  rw [charFunDual_stdGaussian]
  rw [show (- (‖L‖ : ℂ) ^ 2 / 2) = ((- ‖L‖ ^ 2 / 2 : ℝ) : ℂ) by push_cast; rfl,
    Complex.exp_ofReal_re]

lemma dual_test_measurable (T : E →L[ℝ] Test) :
    Measurable (fun z : RealTempered × E ↦ z.1 (T z.2)) := by
  let b := (stdOrthonormalBasis ℝ E).toBasis
  have hsum (u : RealTempered) (x : E) :
      u (T x) = ∑ i, b.repr x i * u (T (b i)) := by
    let L := (asCLM u).comp T
    change L x = _
    calc
      L x = L (∑ i, b.repr x i • b i) := congrArg L (b.sum_repr x).symm
      _ = _ := by
        simp only [map_sum, map_smul, smul_eq_mul]
        rfl
  rw [show (fun z : RealTempered × E ↦ z.1 (T z.2)) =
      (fun z ↦ ∑ i, b.repr z.2 i * z.1 (T (b i))) from funext fun z ↦ hsum z.1 z.2]
  apply Finset.measurable_sum
  intro i _
  have hrepr : Continuous (fun x : E ↦ b.repr x i) :=
    (b.coord i).continuous_of_finiteDimensional
  exact (hrepr.measurable.comp measurable_snd).mul
    ((eval_measurable (T (b i))).comp measurable_fst)

omit [MeasurableSpace E] [BorelSpace E] in
lemma test_point_continuous (T : E →L[ℝ] Test) :
    Continuous (fun z : E × ℝ ↦ T z.1 z.2) := by
  let b := (stdOrthonormalBasis ℝ E).toBasis
  have hsum (x : E) (y : ℝ) :
      T x y = ∑ i, b.repr x i * T (b i) y := by
    calc
      T x y = T (∑ i, b.repr x i • b i) y := congrArg (fun z ↦ T z y) (b.sum_repr x).symm
      _ = _ := by
        rw [map_sum]
        simp [sum_apply, smul_eq_mul]
  rw [show (fun z : E × ℝ ↦ T z.1 z.2) =
      (fun z ↦ ∑ i, b.repr z.1 i * T (b i) z.2) from funext fun z ↦ hsum z.1 z.2]
  apply continuous_finsetSum
  intro i _
  exact ((b.coord i).continuous_of_finiteDimensional.comp continuous_fst).mul
    ((T (b i)).continuous.comp continuous_snd)

lemma loss_gaussian_swap (μ : Measure RealTempered) [IsProbabilityMeasure μ]
    (T : E →L[ℝ] Test) :
    ∫ u, (1 - Real.exp (- ‖(asCLM u).comp T‖ ^ 2 / 2)) ∂μ =
    ∫ x, (1 - (characteristic μ (T x)).re) ∂(stdGaussian E) := by
  simp_rw [← gaussian_loss, ← loss_char]
  exact integral_integral_swap (integrable_loss (dual_test_measurable T))

lemma loss_gaussian_integrable (μ : Measure RealTempered) [IsProbabilityMeasure μ]
    (T : E →L[ℝ] Test) :
    Integrable (fun u ↦ 1 - Real.exp (- ‖(asCLM u).comp T‖ ^ 2 / 2)) μ := by
  simp_rw [← gaussian_loss]
  exact (integrable_loss (dual_test_measurable T)).integral_prod_left

end Gaussian
end
end OMA.S_mo_199039
namespace OMA.S_mo_199039

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped SchwartzMap ENNReal

noncomputable section

lemma normalizing_weight (r q x : ℝ) :
    weight (-(r * q)) x * weight r x ^ q = 1 := by
  unfold weight
  rw [← Real.rpow_mul (by positivity : 0 ≤ 1 + ‖x‖ ^ 2),
    ← Real.rpow_add (by positivity : 0 < 1 + ‖x‖ ^ 2)]
  rw [show -(r * q) / 2 + r / 2 * q = 0 by ring, Real.rpow_zero]

lemma rpow_le_one_add_sq {y q : ℝ} (hy : 0 ≤ y) (hq : 0 ≤ q) (hq₂ : q ≤ 2) :
    y ^ q ≤ 1 + y ^ 2 := by
  by_cases h : y ≤ 1
  · exact (Real.rpow_le_one hy h hq).trans (le_add_of_nonneg_right (sq_nonneg y))
  · have hh := Real.rpow_le_rpow_of_exponent_le (le_of_not_ge h) hq₂
    rw [Real.rpow_two] at hh
    linarith [sq_nonneg y]

section Energy

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The Gaussian Lᵖ moment is bounded independently of the dimension of the test space. -/
lemma gaussian_energy (p : ℝ≥0∞) [hp₁ : Fact (1 ≤ p)] (hp₂ : p < 2)
    (r C : ℝ) (hC : 0 ≤ C) (hr : 1 < r * p.toReal) (T : E →L[ℝ] Test)
    (hT : ∀ a x, ‖weightedTest r (T a) x‖ ≤ C * ‖a‖) :
    Integrable (fun a ↦ ‖(T a).toLp p volume‖ ^ p.toReal) (stdGaussian E) ∧
    (∫ a, ‖(T a).toLp p volume‖ ^ p.toReal ∂(stdGaussian E)) ≤
      (1 + C ^ 2) * ∫ x : ℝ, weight (-(r * p.toReal)) x := by
  let γ := stdGaussian E
  let q := p.toReal
  have hpT : p ≠ ⊤ := ne_top_of_lt hp₂
  have hp0 : p ≠ 0 := ne_of_gt (zero_lt_one.trans_le hp₁.out)
  have hq : 0 < q := ENNReal.toReal_pos hp0 hpT
  have hq₂ : q ≤ 2 := by simpa [q] using ENNReal.toReal_mono (by norm_num : (2 : ℝ≥0∞) ≠ ⊤) hp₂.le
  let B := weight (-(r * q))
  have hB : Integrable B volume :=
    integrable_rpow_neg_one_add_norm_sq (by simpa using hr)
  let F (z : ℝ × E) := B z.1 * (1 + (weightedTest r (T z.2) z.1) ^ 2)
  have hFc : Continuous F := by
    have h := (test_point_continuous ((weightedTest r).comp T)).comp
      (continuous_snd.prodMk continuous_fst : Continuous (Prod.swap : ℝ × E → E × ℝ))
    exact ((weight_growth _).1.continuous.comp continuous_fst).mul
      (continuous_const.add (h.pow 2))
  have hfNonneg (z : ℝ × E) : 0 ≤ F z := by
    exact mul_nonneg (weight_pos _ _).le (by positivity)
  let L (x : ℝ) : E →L[ℝ] ℝ :=
    { toLinearMap :=
        { toFun := fun a ↦ weightedTest r (T a) x
          map_add' := by simp
          map_smul' := by simp }
      cont := (test_point_continuous ((weightedTest r).comp T)).comp
        (continuous_id.prodMk continuous_const) }
  have hL (x : ℝ) : ‖L x‖ ≤ C :=
    (L x).opNorm_le_bound hC (fun a ↦ hT a x)
  have hLsq (x : ℝ) : Integrable (fun a ↦ L x a ^ 2) γ :=
    (IsGaussian.memLp_two_id.continuousLinearMap_comp (L x)).integrable_sq
  have hfFiber (x : ℝ) : Integrable (fun a ↦ F (x, a)) γ := by
    exact ((integrable_const (1 : ℝ)).add (hLsq x)).const_mul (B x)
  have hfInt (x : ℝ) : (∫ a, F (x, a) ∂γ) = B x * (1 + ‖L x‖ ^ 2) := by
    change (∫ a, B x * (1 + L x a ^ 2) ∂γ) = _
    rw [integral_const_mul, integral_add (integrable_const _) (hLsq x),
      gaussian_integral_sq]
    simp
  have hfBound (x : ℝ) : ‖∫ a, F (x, a) ∂γ‖ ≤ B x * (1 + C ^ 2) := by
    rw [hfInt, Real.norm_of_nonneg (mul_nonneg (weight_pos _ _).le (by positivity))]
    exact mul_le_mul_of_nonneg_left (by have := hL x; nlinarith [norm_nonneg (L x)]) (weight_pos _ _).le
  have hfOuter : Integrable (fun x ↦ ∫ a, F (x, a) ∂γ) volume := by
    apply (hB.mul_const (1 + C ^ 2)).mono'
    · exact hFc.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
    · exact Eventually.of_forall hfBound
  have hfProd : Integrable F (volume.prod γ) := by
    apply (integrable_prod_iff hFc.aestronglyMeasurable).2
    refine ⟨Eventually.of_forall hfFiber, ?_⟩
    simpa only [Real.norm_of_nonneg (hfNonneg _)] using hfOuter
  have hLp (a : E) : ‖(T a).toLp p volume‖ ^ q = ∫ x, ‖T a x‖ ^ q := by
    rw [SchwartzMap.norm_toLp' hp0 hpT,
      Real.rpow_inv_rpow (integral_nonneg fun _ ↦ by positivity) hq.ne']
  have hpoint (x : ℝ) (a : E) : ‖T a x‖ ^ q ≤ F (x, a) := by
    change _ ≤ B x * (1 + (weightedTest r (T a) x) ^ 2)
    rw [weightedTest_val, ← sq_abs (weight r x * T a x)]
    have heq : B x * (‖weight r x * T a x‖ ^ q) = ‖T a x‖ ^ q := by
      rw [norm_mul, Real.norm_of_nonneg (weight_pos r x).le,
        Real.mul_rpow (weight_pos r x).le (norm_nonneg _),
        ← mul_assoc, normalizing_weight, one_mul]
    rw [← heq, ← Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (rpow_le_one_add_sq (norm_nonneg _) hq.le hq₂) (weight_pos _ _).le
  have haBound : ∀ᵐ a ∂γ, ‖(T a).toLp p volume‖ ^ q ≤ ∫ x, F (x, a) := by
    filter_upwards [hfProd.prod_left_ae] with a ha
    rw [hLp]
    exact integral_mono ((T a).memLp p volume |>.integrable_norm_rpow hp0 hpT) ha
      (fun x ↦ hpoint x a)
  have hc : Continuous (fun a ↦ ‖(T a).toLp p volume‖ ^ q) :=
    (Real.continuous_rpow_const hq.le).comp
      (((SchwartzMap.toLpCLM ℝ ℝ p volume).comp T).continuous.norm)
  have hi : Integrable (fun a ↦ ‖(T a).toLp p volume‖ ^ q) γ := by
    apply hfProd.integral_prod_right.mono' hc.aestronglyMeasurable
    filter_upwards [haBound] with a ha
    simpa only [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)] using ha
  refine ⟨hi, (integral_mono_ae hi hfProd.integral_prod_right haBound).trans ?_⟩
  rw [← integral_prod_symm F hfProd, integral_prod F hfProd, ← integral_const_mul]
  exact integral_mono hfOuter (hB.const_mul (1 + C ^ 2)) fun x ↦
    (le_abs_self _).trans (by simpa only [Real.norm_eq_abs, mul_comm] using hfBound x)

lemma gaussian_event (μ : Measure RealTempered) [IsProbabilityMeasure μ]
    (T : E →L[ℝ] Test) (B : Set RealTempered) (hB : MeasurableSet B)
    (hT : ∀ u ∈ B, 1 ≤ ‖(asCLM u).comp T‖) :
    (1 - Real.exp (-(1 : ℝ) / 2)) * μ.real B ≤
      ∫ a, (1 - (characteristic μ (T a)).re) ∂(stdGaussian E) := by
  let k := 1 - Real.exp (-(1 : ℝ) / 2)
  rw [← loss_gaussian_swap]
  calc
    k * μ.real B = ∫ u, B.indicator (fun _ ↦ k) u ∂μ := by
      rw [integral_indicator hB, setIntegral_const]
      simp [mul_comm]
    _ ≤ _ := integral_mono ((integrable_const k).indicator hB) (loss_gaussian_integrable μ T) <| by
      intro u
      by_cases hu : u ∈ B
      · rw [indicator_of_mem hu]
        have hn := hT u hu
        dsimp only [k]
        apply sub_le_sub_left
        apply Real.exp_le_exp.mpr
        nlinarith
      · rw [indicator_of_notMem hu]
        exact sub_nonneg.mpr (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by norm_num)))

end Energy
end
end OMA.S_mo_199039
namespace OMA.S_mo_199039

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped SchwartzMap ENNReal

noncomputable section

def badTest {H : Type*} [SeminormedAddCommGroup H] [NormedSpace ℝ H]
    (J : Test →L[ℝ] H) (R : ℝ) (f : Test) : Set RealTempered :=
  {u | R * ‖J f‖ < ‖u f‖}

lemma badTest_measurable {H : Type*} [SeminormedAddCommGroup H] [NormedSpace ℝ H]
    (J : Test →L[ℝ] H) (R : ℝ) (f : Test) : MeasurableSet (badTest J R f) :=
  measurableSet_lt measurable_const (eval_measurable f).norm

lemma bounded_of_dense {s r R : ℝ} {d : ℕ → Test} (hd : DenseRange d)
    (u : RealTempered) (hu : ∀ n, u ∉ badTest (sobolevTest s r) R (d n)) :
    ∀ f : Test, ‖u f‖ ≤ R * ‖sobolevTest s r f‖ := by
  have hc : IsClosed {f : Test | ‖u f‖ ≤ R * ‖sobolevTest s r f‖} :=
    isClosed_le (asCLM u).continuous.norm
      (continuous_const.mul (sobolevTest s r).continuous.norm)
  have hs : range d ⊆ {f : Test | ‖u f‖ ≤ R * ‖sobolevTest s r f‖} := by
    rintro _ ⟨n, rfl⟩
    exact le_of_not_gt (show ¬ R * ‖sobolevTest s r (d n)‖ < ‖u (d n)‖ from hu n)
  exact fun f ↦ hc.closure_subset_iff.mpr hs (hd f)

lemma weightedSobolev_eq {s r : ℝ} {d : ℕ → Test} (hd : DenseRange d) :
    weightedSobolev s r = ⋃ m : ℕ, (⋃ n, badTest (sobolevTest s r) m (d n))ᶜ := by
  ext u
  constructor
  · rintro ⟨C, hC⟩
    obtain ⟨m, hm⟩ := exists_nat_ge C
    refine mem_iUnion.mpr ⟨m, ?_⟩
    simp only [mem_compl_iff, mem_iUnion, not_exists]
    intro n
    have h := (hC (d n)).trans (mul_le_mul_of_nonneg_right hm (norm_nonneg _))
    exact not_lt_of_ge h
  · intro hu
    rcases mem_iUnion.mp hu with ⟨m, hm⟩
    exact ⟨m, bounded_of_dense hd u (fun n hn ↦ hm (mem_iUnion.mpr ⟨n, hn⟩))⟩

section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

lemma characteristic_gaussian_bound (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp₂ : p < 2)
    (μ : Measure RealTempered) [IsProbabilityMeasure μ]
    (r C : ℝ) (hC : 0 ≤ C) (hr : 1 < r * p.toReal)
    (ε A t : ℝ) (hA : 0 ≤ A) (ht : 0 < t)
    (hchar : ∀ f : Test, 1 - (characteristic μ f).re ≤ ε + A * ‖f.toLp p volume‖ ^ p.toReal)
    (T : E →L[ℝ] Test) (hpoint : ∀ a x, ‖weightedTest r (T a) x‖ ≤ C * ‖a‖) :
    (∫ a, 1 - (characteristic μ ((t • T) a)).re ∂(stdGaussian E)) ≤
      ε + A * (t ^ p.toReal * ((1 + C ^ 2) * ∫ x : ℝ, weight (-(r * p.toReal)) x)) := by
  obtain ⟨hi, hb⟩ := gaussian_energy p hp₂ r C hC hr T hpoint
  have hpt (a : E) : ‖((t • T) a).toLp p volume‖ ^ p.toReal =
      t ^ p.toReal * ‖(T a).toLp p volume‖ ^ p.toReal := by
    change ‖(SchwartzMap.toLpCLM ℝ ℝ p volume) ((t • T) a)‖ ^ p.toReal = _
    rw [smul_apply, map_smul, norm_smul_of_nonneg ht.le,
      Real.mul_rpow ht.le (norm_nonneg _)]
    rfl
  have hl : Integrable (fun a ↦ 1 - (characteristic μ ((t • T) a)).re) (stdGaussian E) := by
    simp_rw [← loss_char]
    exact (integrable_loss (dual_test_measurable (t • T))).integral_prod_right
  calc
    (∫ a, 1 - (characteristic μ ((t • T) a)).re ∂(stdGaussian E))
        ≤ ∫ a, ε + A * (t ^ p.toReal * ‖(T a).toLp p volume‖ ^ p.toReal) ∂(stdGaussian E) := by
      apply integral_mono hl ((integrable_const ε).add ((hi.const_mul _).const_mul _))
      intro a
      change 1 - (characteristic μ ((t • T) a)).re ≤
        ε + A * (t ^ p.toReal * ‖(T a).toLp p volume‖ ^ p.toReal)
      rw [← hpt]
      exact hchar _
    _ = ε + A * (t ^ p.toReal * ∫ a, ‖(T a).toLp p volume‖ ^ p.toReal ∂(stdGaussian E)) := by
      rw [integral_add (integrable_const _) ((hi.const_mul _).const_mul _),
        integral_const_mul, integral_const_mul]
      simp
    _ ≤ _ := add_le_add_right (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hb (Real.rpow_nonneg ht.le p.toReal)) hA) ε

end

set_option maxHeartbeats 800000 in
lemma finite_tail {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (p : ℝ≥0∞) [hp₁ : Fact (1 ≤ p)] (hp₂ : p < 2)
    (μ : Measure RealTempered) [IsProbabilityMeasure μ]
    (r C : ℝ) (hC : 0 ≤ C) (hr : 1 < r * p.toReal)
    (J : Test →L[ℝ] H) (hJ : Function.Injective J)
    (hpoint : ∀ (f : Test) (x : ℝ), ‖weightedTest r f x‖ ≤ C * ‖J f‖)
    (ε A t : ℝ) (hA : 0 ≤ A) (ht : 0 < t)
    (hchar : ∀ f : Test, 1 - (characteristic μ f).re ≤ ε + A * ‖f.toLp p volume‖ ^ p.toReal)
    (f : Fin n → Test) :
    (1 - Real.exp (-(1 : ℝ) / 2)) * μ.real (⋃ i, badTest J t⁻¹ (f i)) ≤
      ε + A * (t ^ p.toReal * ((1 + C ^ 2) * ∫ x : ℝ, weight (-(r * p.toReal)) x)) := by
  classical
  -- Lift the span of the Hilbert-space tests through the injective map J.
  let E : Submodule ℝ H :=
    Submodule.span ℝ (range (J ∘ f))
  have : FiniteDimensional ℝ E := FiniteDimensional.span_of_finite ℝ (finite_range _)
  borelize (↥E)
  have hE : E ≤ J.toLinearMap.range := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact ⟨f i, rfl⟩
  let e := LinearEquiv.ofInjective J.toLinearMap hJ
  let L : E →ₗ[ℝ] Test := e.symm.toLinearMap.comp (Submodule.inclusion hE)
  let T : E →L[ℝ] Test := ⟨L, L.continuous_of_finiteDimensional⟩
  have hJT (a : E) : J (T a) = (a : H) :=
    LinearEquiv.ofInjective_symm_apply J.toLinearMap
      (h := hJ) (Submodule.inclusion hE a)
  have hTe (i : Fin n) : ∃ a : E, T a = f i ∧ ‖a‖ = ‖J (f i)‖ := by
    let a : E := ⟨J (f i), Submodule.subset_span ⟨i, rfl⟩⟩
    exact ⟨a, hJ (hJT a), rfl⟩
  let B := ⋃ i, badTest J t⁻¹ (f i)
  have hB : MeasurableSet B := MeasurableSet.iUnion fun i ↦ badTest_measurable J _ (f i)
  have hnorm (u : RealTempered) (hu : u ∈ B) : 1 ≤ ‖(asCLM u).comp (t • T)‖ := by
    obtain ⟨i, hi⟩ := mem_iUnion.mp hu
    obtain ⟨a, ha, hna⟩ := hTe i
    have hcontra : ‖a‖ < t * ‖u (f i)‖ := by
      have hh : t⁻¹ * ‖a‖ < ‖u (f i)‖ := by
        rw [hna]
        exact hi
      rwa [← div_eq_inv_mul, div_lt_iff₀ ht, mul_comm] at hh
    have hop := ((asCLM u).comp (t • T)).le_opNorm a
    have happ : ((asCLM u).comp (t • T)) a = t * u (f i) := by
      change (asCLM u) ((t • T) a) = _
      rw [smul_apply, map_smul, ha, smul_eq_mul]
    rw [happ, norm_mul, Real.norm_of_nonneg ht.le] at hop
    exact le_of_not_gt fun h ↦
      (not_lt_of_ge (mul_le_of_le_one_left (norm_nonneg a) h.le)) (hcontra.trans_le hop)
  have hg := characteristic_gaussian_bound p hp₂ μ r C hC hr ε A t hA ht hchar T
    (fun a x ↦ by
      change ‖weightedTest r (T a) x‖ ≤ C * ‖(a : H)‖
      rw [← hJT a]
      exact hpoint (T a) x)
  exact (gaussian_event μ (t • T) B hB hnorm).trans hg

end
end OMA.S_mo_199039

open OMA.S_mo_199039 MeasureTheory Filter Set Topology
open scoped SchwartzMap ENNReal

theorem OMA.solution : type_of% @OMA.S_mo_199039.main := by
  classical
  intro p hp₁ hp₂ μ hμ hχ s r hs hr
  obtain ⟨χ, hχc, hχf⟩ := hχ
  have : SecondCountableTopology Test := test_secondCountable
  obtain ⟨d, hd⟩ := TopologicalSpace.exists_dense_seq Test
  have hmeas : MeasurableSet (weightedSobolev s r) := by
    rw [weightedSobolev_eq hd]
    exact MeasurableSet.iUnion fun m ↦ (MeasurableSet.iUnion
      fun n ↦ badTest_measurable (sobolevTest s r) m (d n)).compl
  let : InnerProductSpace ℝ (Lp ℂ 2 (volume : Measure ℝ)) :=
    InnerProductSpace.complexToReal
  have hnull : μ (weightedSobolev s r)ᶜ = 0 := by
    by_contra hnull
    let M := μ.real (weightedSobolev s r)ᶜ
    have hM : 0 < M := ENNReal.toReal_pos hnull (measure_ne_top _ _)
    let k := 1 - Real.exp (-(1 : ℝ) / 2)
    have hk : 0 < k := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
    let ε := k * M / 4
    have hε : 0 < ε := by dsimp [ε]; positivity
    obtain ⟨A, hA, hcontrol⟩ := characteristic_control p μ χ hχc hχf ε hε
    obtain ⟨C, hC, hpoint⟩ := sobolev_eval_bound s r hs
    let K := (1 + C ^ 2) * ∫ x : ℝ, weight (-(r * p.toReal)) x
    have hq : 0 < p.toReal :=
      ENNReal.toReal_pos (ne_of_gt (zero_lt_one.trans_le hp₁.out)) (ne_top_of_lt hp₂)
    let t := (ε / (1 + |A * K|)) ^ (p.toReal)⁻¹
    have ht : 0 < t := by dsimp [t]; positivity
    have hscale : A * (t ^ p.toReal * K) ≤ ε := by
      dsimp only [t]
      rw [Real.rpow_inv_rpow (by positivity) hq.ne']
      have hh : 0 < 1 + |A * K| := by positivity
      rw [show A * (ε / (1 + |A * K|) * K) = (ε * (A * K)) / (1 + |A * K|) by ring]
      apply (div_le_iff₀ hh).mpr
      calc
        ε * (A * K) ≤ ε * |A * K| := mul_le_mul_of_nonneg_left (le_abs_self _) hε.le
        _ ≤ ε * (1 + |A * K|) := by gcongr; linarith
    -- Increase the finite test families to cover the entire dense sequence.
    let B (m : ℕ) := ⋃ i : Fin m, badTest (sobolevTest s r) t⁻¹ (d i)
    have hB : Monotone B := by
      intro m n hmn u hu
      obtain ⟨i, hi⟩ := mem_iUnion.mp hu
      exact mem_iUnion.mpr ⟨⟨i, i.isLt.trans_le hmn⟩, hi⟩
    have hsubset : (weightedSobolev s r)ᶜ ⊆ ⋃ m, B m := by
      intro u hu
      by_contra h
      apply hu
      refine ⟨t⁻¹, bounded_of_dense hd u ?_⟩
      intro n hn
      exact h (mem_iUnion.mpr ⟨n + 1, mem_iUnion.mpr ⟨⟨n, Nat.lt_succ_self _⟩, hn⟩⟩)
    have hmass (m : ℕ) : μ.real (B m) ≤ (2 * ε) / k := by
      apply (le_div_iff₀ hk).mpr
      rw [mul_comm]
      exact (finite_tail p hp₂ μ r C hC hr (sobolevTest s r) (sobolev_injective s r hs) hpoint
        ε A t hA ht hcontrol (fun i : Fin m ↦ d i)).trans (by change ε + A * (t ^ p.toReal * K) ≤ _; linarith)
    have hbound : μ (weightedSobolev s r)ᶜ ≤ ENNReal.ofReal ((2 * ε) / k) := by
      apply (measure_mono hsubset).trans
      rw [hB.measure_iUnion]
      apply iSup_le
      intro m
      rw [← ENNReal.ofReal_toReal (measure_ne_top μ (B m))]
      exact ENNReal.ofReal_le_ofReal (hmass m)
    have hfinal : M ≤ (2 * ε) / k := by
      have he := ENNReal.toReal_mono (by simp : ENNReal.ofReal ((2 * ε) / k) ≠ ⊤) hbound
      rwa [ENNReal.toReal_ofReal (by positivity)] at he
    have hhalf : (2 * ε) / k = M / 2 := by
      dsimp [ε]
      field_simp
      ring
    rw [hhalf] at hfinal
    linarith
  rw [← compl_compl (weightedSobolev s r), measure_compl hmeas.compl (measure_ne_top _ _), hnull]
  simp
