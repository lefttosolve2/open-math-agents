import OMAStatements.S_mo_249969

/-!
# Two probability estimates for rectangular Gaussian matrices

Credit: @mariebks. The source question is https://mathoverflow.net/questions/249969.
For dimensions in fixed proportions, the two hypotheses bound the cost of making each
cross inner product positive by constant multiples of the same scale. The lower bound
on the cost is the upper bound on the probability. Conditioning on the large singular
directions of the first matrix gives a route to it. For the other direction, one can
force a common positive coordinate in all rows and columns. The full clique event in
Deka, Luo and Wu (https://arxiv.org/abs/2510.09196, Theorem 2.2) also implies this
one-sided probability estimate.
-/

namespace OMA.R_mo_249969_R1

open Filter OMA.S_mo_249969
open scoped Topology

/-- Upper probability estimate from conditioning on the first matrix. -/
def H1 : Prop := ∀ α β : ℝ, 0 < α → 0 < β → (dimensionFilter α β).NeBot →
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ d in dimensionFilter α β,
    c * (d.2.1 : ℝ) ^ (3/2 : ℝ) * Real.sqrt (Real.log (d.2.1 : ℝ)) ≤
      -Real.logb 2 (orthantProbability d.1 d.2.1 d.2.2)

/-- Lower probability estimate from a common positive coordinate. -/
def H2 : Prop := ∀ α β : ℝ, 0 < α → 0 < β → (dimensionFilter α β).NeBot →
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ d in dimensionFilter α β,
    -Real.logb 2 (orthantProbability d.1 d.2.1 d.2.2) ≤
      C * (d.2.1 : ℝ) ^ (3/2 : ℝ) * Real.sqrt (Real.log (d.2.1 : ℝ))

theorem below_limit {ι : Type*} {l : Filter ι} {n F : ι → ℝ} {c r : ℝ}
    (hn : Tendsto n l atTop) (hc : 0 < c) (hr : r ≤ 3/2)
    (hl : ∀ᶠ i in l, c * n i ^ (3/2 : ℝ) * Real.sqrt (Real.log (n i)) ≤ F i) :
    Tendsto (fun i => (-F i / n i ^ r : ℝ)) l atBot := by
  have hbase : Tendsto (fun i => c * Real.sqrt (Real.log (n i))) l atTop :=
    (tendsto_const_mul_atTop_of_pos hc).2 (Real.tendsto_sqrt_atTop.comp (Real.tendsto_log_atTop.comp hn))
  have hdiv : Tendsto (fun i => F i / n i ^ r) l atTop := by
    apply tendsto_atTop_mono' l _ hbase
    filter_upwards [hl, hn.eventually_ge_atTop 1] with i hi hi1
    have hn0 : 0 < n i := lt_of_lt_of_le zero_lt_one hi1
    apply (le_div_iff₀ (Real.rpow_pos_of_pos hn0 r)).mpr
    calc
      _ ≤ c * Real.sqrt (Real.log (n i)) * n i ^ (3/2 : ℝ) := by
        gcongr
      _ = c * n i ^ (3/2 : ℝ) * Real.sqrt (Real.log (n i)) := by ring
      _ ≤ _ := hi
  simpa only [Function.comp_def, neg_div] using tendsto_neg_atTop_atBot.comp hdiv

theorem above_limit {ι : Type*} {l : Filter ι} {n F : ι → ℝ} {C r : ℝ}
    (hn : Tendsto n l atTop) (hr : 3/2 < r)
    (hpos : ∀ᶠ i in l, 0 ≤ F i)
    (hu : ∀ᶠ i in l, F i ≤ C * n i ^ (3/2 : ℝ) * Real.sqrt (Real.log (n i))) :
    Tendsto (fun i => (-F i / n i ^ r : ℝ)) l (𝓝 0) := by
  have hsmall := (isLittleO_log_rpow_rpow_atTop (1/2 : ℝ) (sub_pos.mpr hr)).tendsto_div_nhds_zero.comp hn
  have hs : Tendsto (fun i => C * (Real.sqrt (Real.log (n i)) / n i ^ (r-3/2))) l (𝓝 0) := by
    simpa only [Real.sqrt_eq_rpow, Function.comp_def, mul_zero] using hsmall.const_mul C
  have hdiv : Tendsto (fun i => F i / n i ^ r) l (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hs
    · filter_upwards [hpos, hn.eventually_gt_atTop 0] with i hi hn0
      exact div_nonneg hi (Real.rpow_pos_of_pos hn0 _).le
    · filter_upwards [hu, hn.eventually_gt_atTop 0] with i hi hn0
      apply (div_le_iff₀ (Real.rpow_pos_of_pos hn0 r)).mpr
      have hpow : n i ^ r = n i ^ (r-3/2 : ℝ) * n i ^ (3/2 : ℝ) := by
        rw [← Real.rpow_add hn0]; ring_nf
      rw [hpow]
      have hne := (Real.rpow_pos_of_pos hn0 (r-3/2)).ne'
      apply hi.trans_eq
      field_simp
  simpa only [neg_zero, neg_div] using hdiv.neg

/-- The two estimates classify every admissible exponent, including the boundary. -/
theorem admissible_iff (hl : H1) (hu : H2) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hne : (dimensionFilter α β).NeBot) (r : ℝ) :
    r ∈ exponents α β ↔ 1 < r ∧ r ≤ 3/2 := by
  let n := fun d : ℕ × ℕ × ℕ => (d.2.1 : ℝ)
  let F := fun d : ℕ × ℕ × ℕ => -Real.logb 2 (orthantProbability d.1 d.2.1 d.2.2)
  let l := dimensionFilter α β
  have hnat : Tendsto (fun d : ℕ × ℕ × ℕ => d.2.1) l atTop := tendsto_comap.mono_left inf_le_left
  have hn : Tendsto n l atTop := tendsto_natCast_atTop_atTop.comp hnat
  obtain ⟨c,hc,hlow⟩ := hl α β hα hβ hne
  obtain ⟨C,_,hupp⟩ := hu α β hα hβ hne
  change (∀ᶠ i in l, c * n i ^ (3/2 : ℝ) * Real.sqrt (Real.log (n i)) ≤ F i) at hlow
  change (∀ᶠ i in l, F i ≤ C * n i ^ (3/2 : ℝ) * Real.sqrt (Real.log (n i))) at hupp
  have hpos : ∀ᶠ i in l, 0 ≤ F i := by
    filter_upwards [hlow, hn.eventually_gt_atTop 0] with i hi hn0
    exact le_trans (by positivity) hi
  constructor
  · rintro ⟨h1,L,hL,hlim⟩
    refine ⟨h1, le_of_not_gt (fun hgt => ?_)⟩
    have h0 := (continuous_coe_real_ereal.tendsto 0).comp (above_limit hn hgt hpos hupp)
    have h0' : Tendsto (fun d : ℕ × ℕ × ℕ =>
        ((Real.logb 2 (orthantProbability d.1 d.2.1 d.2.2) / (d.2.1 : ℝ) ^ r : ℝ) : EReal))
        l (𝓝 0) := by simpa only [Function.comp_def,F,n,neg_neg,EReal.coe_zero] using h0
    have hz := tendsto_nhds_unique hlim h0'
    exact hL.ne hz
  · rintro ⟨h1,hr⟩
    refine ⟨h1,⊥,EReal.bot_lt_coe (0 : ℝ),?_⟩
    have h := EReal.tendsto_coe_atBot.comp (below_limit hn hc hr hlow)
    simpa only [Function.comp_def,F,n,neg_neg] using h

theorem main : H1 → H2 → type_of% @OMA.S_mo_249969.main := by
  intro hl hu α β hα hβ hn
  refine ⟨3/2, (admissible_iff hl hu hα hβ hn _).2 ⟨by norm_num,le_rfl⟩, ?_⟩
  intro r hr
  exact ((admissible_iff hl hu hα hβ hn r).1 hr).2

end OMA.R_mo_249969_R1


/-!
# Sharp asymptotics for the Gaussian product orthant probability

Source: Daniel Soudry, https://mathoverflow.net/questions/249969.
Credit: @mariebks.

For independent Gaussian matrices of sizes m by n and n by k, the negative
natural logarithm of the probability that their product is entrywise positive
is asymptotic to sqrt(m n k log n). The relative error tends to zero uniformly
while the two outer-to-inner dimension ratios stay in a fixed positive compact
interval. The last theorem deduces the particular probability bound requested
by this project step from the sharp limit.

GaussianSharpAspect.uniform gives the uniform result. GaussianSharpAspect.base_two
gives the original logarithm convention, and GaussianSharpLimit.leading_constant
gives the fixed-proportion coefficient.
-/

namespace GaussianUpperProof


open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal NNReal Interval

namespace GaussianRotationBound

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E]

noncomputable abbrev U : Measure ℝ := volume.restrict (Ioc 0 1)
instance unit_prob : IsProbabilityMeasure U := by
  constructor
  simp [U,Real.volume_Ioc]

noncomputable abbrev K : ℝ := Real.pi/2

noncomputable def rot (s : ℝ) (z : E × E) : E × E := ContinuousLinearMap.rotation (K*s) z

lemma rot_cont : Continuous (fun w : ℝ × (E × E) => rot w.1 w.2) := by
  unfold rot; simp only [ContinuousLinearMap.rotation_apply]; fun_prop

lemma rot_point_cont (z : E × E) : Continuous (fun s : ℝ => rot s z) := by
  unfold rot
  simp only [ContinuousLinearMap.rotation_apply]
  fun_prop

lemma rot_law (s : ℝ) : MeasurePreserving (rot s : E × E → E × E)
    ((stdGaussian E).prod (stdGaussian E)) ((stdGaussian E).prod (stdGaussian E)) := by
  exact ⟨(ContinuousLinearMap.rotation (K*s)).continuous.measurable,
    IsGaussian.map_rotation_eq_self (by simp) _⟩

lemma rot_deriv (z : E × E) (s : ℝ) :
    HasDerivAt (fun t => (rot t z).1) (K • (rot s z).2) s := by
  let u : ℝ → ℝ := fun t => K*t
  have hu : HasDerivAt u K s := by simpa [u] using (hasDerivAt_id s).const_mul K
  have h := (hu.cos.smul_const z.1).add (hu.sin.smul_const z.2)
  have heq : K • (rot s z).2 = (-Real.sin (u s)*K) • z.1 + (Real.cos (u s)*K) • z.2 := by
    change K • (-Real.sin (u s) • z.1 + Real.cos (u s) • z.2) = _
    rw [smul_add,smul_smul,smul_smul,mul_comm K, mul_comm K]
  rw [heq]
  exact h

lemma rotation_fundamental (f : E → ℝ) (A : E → E →L[ℝ] ℝ) (hA : Continuous A)
    (hf : ∀ x, HasFDerivAt f (A x) x) (t : ℝ) (z : E × E) :
    ∫ s, (t*K) * A (rot s z).1 (rot s z).2 ∂U = t*(f z.2 - f z.1) := by
  have hd (s : ℝ) : HasDerivAt (fun w => t * f (rot w z).1)
      ((t*K)*A (rot s z).1 (rot s z).2) s := by
    rw [show (t*K)*A (rot s z).1 (rot s z).2 = t*A (rot s z).1 (K • (rot s z).2)
        by rw [map_smul]; simp only [smul_eq_mul]; ring]
    exact ((hf _).comp_hasDerivAt s (rot_deriv z s)).const_mul t
  have hcont : Continuous (fun s : ℝ => (t*K)*A (rot s z).1 (rot s z).2) := by
    have hr : Continuous (fun s : ℝ => rot s z) := rot_point_cont z
    exact continuous_const.mul ((hA.comp hr.fst).clm_apply hr.snd)
  have hft := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0:ℝ)) (b := 1)
    (fun s _ => hd s) (hcont.intervalIntegrable _ _)
  rw [intervalIntegral.integral_of_le zero_le_one] at hft
  simpa [U,rot,ContinuousLinearMap.rotation_apply,K,mul_sub] using hft

lemma rotations_jensen (f : E → ℝ) (A : E → E →L[ℝ] ℝ) (hA : Continuous A)
    (hf : ∀ x, HasFDerivAt f (A x) x) (t : ℝ) (z : E × E) :
    ENNReal.ofReal (Real.exp (t*(f z.2 - f z.1))) ≤
      ∫⁻ s, ENNReal.ofReal (Real.exp ((t*K)*A (rot s z).1 (rot s z).2)) ∂U := by
  let g := fun s => (t*K)*A (rot s z).1 (rot s z).2
  have hr : Continuous (fun s : ℝ => rot s z) := rot_point_cont z
  have hg : Continuous g := continuous_const.mul ((hA.comp hr.fst).clm_apply hr.snd)
  have hi : Integrable g U := (hg.integrableOn_Icc).mono_set Ioc_subset_Icc_self
  have hi' : Integrable (Real.exp ∘ g) U := ((Real.continuous_exp.comp hg).integrableOn_Icc).mono_set Ioc_subset_Icc_self
  have hj := convexOn_exp.map_integral_le (μ := U) Real.continuous_exp.continuousOn isClosed_univ
    (ae_of_all _ fun _ => mem_univ _) hi hi'
  rw [← rotation_fundamental f A hA hf t z]
  exact (ENNReal.ofReal_le_ofReal hj).trans_eq
    (ofReal_integral_eq_lintegral_ofReal hi' (ae_of_all _ fun _ => (Real.exp_pos _).le))

lemma dual_exp (a : E →L[ℝ] ℝ) (t : ℝ) :
    ∫⁻ x, ENNReal.ofReal (Real.exp (t*a x)) ∂stdGaussian E =
      ENNReal.ofReal (Real.exp (‖a‖^2*t^2/2)) := by
  have hmap := IsGaussian.map_eq_gaussianReal (μ := stdGaussian E) a
  rw [integral_strongDual_stdGaussian,variance_dual_stdGaussian] at hmap
  have hI : Integrable (fun x => Real.exp (t*a x)) (stdGaussian E) := by
    have h := integrable_exp_mul_gaussianReal (μ := 0) (v := (‖a‖^2).toNNReal) t
    rw [← hmap] at h
    exact h.comp_measurable a.continuous.measurable
  rw [← ofReal_integral_eq_lintegral_ofReal hI (ae_of_all _ fun _ => (Real.exp_pos _).le)]
  congr 1
  change mgf a (stdGaussian E) t = _
  rw [mgf_gaussianReal hmap, Real.coe_toNNReal _ (sq_nonneg _)]
  ring_nf


lemma symm_exp (f : E → ℝ) (A : E → E →L[ℝ] ℝ) (hA : Continuous A)
    (hf : ∀ x, HasFDerivAt f (A x) x) {L : ℝ} (hL : ∀ x, ‖A x‖ ≤ L) (t : ℝ) :
    ∫⁻ z : E × E, ENNReal.ofReal (Real.exp (t*(f z.2-f z.1))) ∂(stdGaussian E).prod (stdGaussian E) ≤
      ENNReal.ofReal (Real.exp (L^2*(t*K)^2/2)) := by
  let μ := stdGaussian E
  let J := fun z : E × E => ENNReal.ofReal (Real.exp ((t*K)*A z.1 z.2))
  have hJ : Measurable J := ENNReal.continuous_ofReal.measurable.comp
    (Real.continuous_exp.comp (continuous_const.mul ((hA.comp continuous_fst).clm_apply continuous_snd))).measurable
  have hM : Measurable (fun zs : (E × E) × ℝ => J (rot zs.2 zs.1)) :=
    hJ.comp ((rot_cont (E := E)).comp (continuous_snd.prodMk continuous_fst)).measurable
  let W := ENNReal.ofReal (Real.exp (L^2*(t*K)^2/2))
  have hbase : ∫⁻ z, J z ∂μ.prod μ ≤ W := by
    rw [lintegral_prod _ hJ.aemeasurable]
    calc
      _ ≤ ∫⁻ _ : E, W ∂μ := by
        apply lintegral_mono
        intro x
        change (∫⁻ y, ENNReal.ofReal (Real.exp ((t*K)*A x y)) ∂stdGaussian E) ≤ _
        rw [dual_exp (A x) (t*K)]
        apply ENNReal.ofReal_le_ofReal
        apply Real.exp_le_exp.mpr
        have hs : ‖A x‖ ^ 2 ≤ L^2 := pow_le_pow_left₀ (norm_nonneg _) (hL x) 2
        gcongr
      _ = W := by simp [μ]
  calc
    _ ≤ ∫⁻ z : E × E, ∫⁻ s, J (rot s z) ∂U ∂μ.prod μ :=
      lintegral_mono fun z => rotations_jensen f A hA hf t z
    _ = ∫⁻ s, ∫⁻ z : E × E, J (rot s z) ∂μ.prod μ ∂U :=
      lintegral_lintegral_swap (f := fun z s => J (rot s z)) hM.aemeasurable
    _ ≤ ∫⁻ _ : ℝ, W ∂U := by
      apply lintegral_mono
      intro s
      exact ((rot_law s).lintegral_comp hJ).le.trans hbase
    _ = W := by simp

lemma symm_subG (f : E → ℝ) (A : E → E →L[ℝ] ℝ) (hA : Continuous A)
    (hf : ∀ x, HasFDerivAt f (A x) x) (L : ℝ≥0) (hL : ∀ x, ‖A x‖ ≤ L) :
    HasSubgaussianMGF (fun z : E × E => f z.2 - f z.1) (L^2 * (Real.toNNReal K)^2)
      ((stdGaussian E).prod (stdGaussian E)) := by
  have hcont : Continuous f := continuous_iff_continuousAt.mpr fun x => (hf x).continuousAt
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hint (t : ℝ) : Integrable
      (fun z : E × E => Real.exp (t*(f z.2-f z.1))) ((stdGaussian E).prod (stdGaussian E)) := by
    refine ⟨(Real.continuous_exp.comp (continuous_const.mul
      ((hcont.comp continuous_snd).sub (hcont.comp continuous_fst)))).aestronglyMeasurable,?_⟩
    apply (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ => (Real.exp_pos _).le)).2
    exact (symm_exp f A hA hf hL t).trans_lt ENNReal.ofReal_lt_top
  refine ⟨hint,fun t => ?_⟩
  have hb := symm_exp f A hA hf hL t
  rw [← ofReal_integral_eq_lintegral_ofReal (hint t) (ae_of_all _ fun _ => (Real.exp_pos _).le)] at hb
  have hreal := (ENNReal.ofReal_le_ofReal_iff (Real.exp_pos _).le).1 hb
  change (∫ z : E × E, Real.exp (t*(f z.2-f z.1)) ∂(stdGaussian E).prod (stdGaussian E)) ≤ _
  apply hreal.trans_eq
  congr 1
  push_cast
  rw [Real.coe_toNNReal K hK]
  ring

end GaussianRotationBound



open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal NNReal

namespace GaussianCentering

/-- Integrating the independent copy via Jensen transfers a sub-Gaussian bound for
differences of copies to the variable centered at its mean. -/
theorem center_of_independent_diff {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : Ω → ℝ} (hfi : Integrable f μ) {c : ℝ≥0}
    (hd : HasSubgaussianMGF (fun z : Ω × Ω => f z.2 - f z.1) c (μ.prod μ)) :
    HasSubgaussianMGF (fun y => f y - ∫ x, f x ∂μ) c μ := by
  let F := fun (t : ℝ) (z : Ω × Ω) => Real.exp (t*(f z.2-f z.1))
  have hF (t : ℝ) : Integrable (F t) (μ.prod μ) := hd.integrable_exp_mul t
  let G := fun (t : ℝ) (y : Ω) => Real.exp (t*(f y - ∫ x, f x ∂μ))
  have hj (t : ℝ) : ∀ᵐ y ∂μ, G t y ≤ ∫ x, F t (x,y) ∂μ := by
    filter_upwards [(hF t).prod_left_ae] with y hy
    have hi : Integrable (fun x => t*(f y-f x)) μ :=
      ((integrable_const (f y)).sub hfi).const_mul t
    have h := convexOn_exp.map_integral_le (μ := μ) Real.continuous_exp.continuousOn isClosed_univ
      (ae_of_all _ fun _ => mem_univ _) hi hy
    simpa [F,G,Function.comp_def,integral_const_mul,integral_sub (integrable_const _) hfi] using h
  have hint (t : ℝ) : Integrable (G t) μ := by
    apply (hF t).integral_prod_right.mono'
    · exact (Real.continuous_exp.comp_aestronglyMeasurable
        ((hfi.aestronglyMeasurable.sub aestronglyMeasurable_const).const_mul t))
    · filter_upwards [hj t] with y hy
      rwa [Real.norm_eq_abs,abs_of_nonneg (Real.exp_pos _).le]
  refine ⟨hint,fun t => ?_⟩
  calc
    _ = ∫ y, G t y ∂μ := rfl
    _ ≤ ∫ y, ∫ x, F t (x,y) ∂μ ∂μ := integral_mono_ae (hint t) (hF t).integral_prod_right (hj t)
    _ = ∫ z, F t z ∂μ.prod μ := (integral_prod_symm _ (hF t)).symm
    _ ≤ _ := hd.mgf_le t

end GaussianCentering



open MeasureTheory ProbabilityTheory Set Filter Metric ContinuousLinearMap
open scoped Topology ENNReal NNReal ContDiff Convolution

namespace GaussianSmoothApprox

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

theorem smooth_approx {f : E → ℝ} {L : ℝ≥0} (hf : LipschitzWith L f) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : E → ℝ, ContDiff ℝ ∞ g ∧ LipschitzWith L g ∧ ∀ x, dist (g x) (f x) ≤ L*ε := by
  let μ : Measure E := Measure.addHaar
  let φ : ContDiffBump (0 : E) := ⟨ε/2,ε,half_pos hε,half_lt_self hε⟩
  let g : E → ℝ := φ.normed μ ⋆[lsmul ℝ ℝ, μ] f
  have hi : LocallyIntegrable f μ := hf.continuous.locallyIntegrable
  have hsm : ContDiff ℝ ∞ g := φ.hasCompactSupport_normed.contDiff_convolution_left _ φ.contDiff_normed hi
  refine ⟨g,hsm,?_,?_⟩
  · apply LipschitzWith.of_dist_le_mul
    intro x y
    have hint (x : E) : Integrable (fun s => φ.normed μ s * f (x-s)) μ :=
      φ.hasCompactSupport_normed.convolutionExists_left_of_continuous_right (lsmul ℝ ℝ)
        φ.integrable_normed.locallyIntegrable hf.continuous x
    have hconst : Integrable (fun s => φ.normed μ s * ((L:ℝ)*dist x y)) μ :=
      φ.integrable_normed.mul_const _
    change dist (∫ s, φ.normed μ s * f (x-s) ∂μ) (∫ s, φ.normed μ s * f (y-s) ∂μ) ≤ _
    rw [dist_eq_norm,← integral_sub (hint x) (hint y)]
    apply (norm_integral_le_integral_norm _).trans
    calc
      _ ≤ ∫ s, φ.normed μ s * ((L:ℝ)*dist x y) ∂μ := by
        apply integral_mono ((hint x).sub (hint y)).norm hconst
        intro s
        change ‖φ.normed μ s * f (x-s) - φ.normed μ s * f (y-s)‖ ≤ φ.normed μ s * ((L:ℝ)*dist x y)
        rw [← mul_sub,Real.norm_eq_abs,abs_mul,abs_of_nonneg (φ.nonneg_normed (μ := μ) s)]
        exact mul_le_mul_of_nonneg_left (by simpa only [Real.dist_eq,dist_sub_right] using hf.dist_le_mul (x-s) (y-s)) (φ.nonneg_normed (μ := μ) s)
      _ = _ := by rw [integral_mul_const,φ.integral_normed,one_mul]
  · intro x
    apply φ.dist_normed_convolution_le hi.aestronglyMeasurable
    intro y hy
    exact (hf.dist_le_mul y x).trans (mul_le_mul_of_nonneg_left hy.le L.coe_nonneg)

end GaussianSmoothApprox



open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal NNReal

namespace SubGaussianLimit

lemma pointwise_limit {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {c : ℝ≥0}
    {X : ℕ → Ω → ℝ} {Y : Ω → ℝ} (hX : ∀ n, HasSubgaussianMGF (X n) c μ)
    (hY : Measurable Y) (hlim : ∀ w, Tendsto (fun n => X n w) atTop (𝓝 (Y w))) :
    HasSubgaussianMGF Y c μ := by
  let F := fun (t : ℝ) (n : ℕ) (w : Ω) => ENNReal.ofReal (Real.exp (t*X n w))
  let G := fun (t : ℝ) (w : Ω) => ENNReal.ofReal (Real.exp (t*Y w))
  have hbound (t : ℝ) : ∫⁻ w, G t w ∂μ ≤ ENNReal.ofReal (Real.exp (c*t^2/2)) := by
    have h (w : Ω) : Tendsto (fun n => F t n w) atTop (𝓝 (G t w)) :=
      (ENNReal.continuous_ofReal.tendsto _).comp <| (Real.continuous_exp.tendsto _).comp <|
        (hlim w).const_mul t
    have hmeas (n : ℕ) : AEMeasurable (F t n) μ :=
      ENNReal.continuous_ofReal.measurable.comp_aemeasurable ((hX n).integrable_exp_mul t).aemeasurable
    calc
      _ = ∫⁻ w, liminf (fun n => F t n w) atTop ∂μ := lintegral_congr fun w => (h w).liminf_eq.symm
      _ ≤ _ := lintegral_liminf_le' hmeas
      _ ≤ _ := by
        refine liminf_le_of_frequently_le ?_ ⟨0,Eventually.of_forall fun _ => bot_le⟩
        apply Frequently.of_forall
        intro n
        change (∫⁻ w, ENNReal.ofReal (Real.exp (t*X n w)) ∂μ) ≤ _
        rw [← ofReal_integral_eq_lintegral_ofReal ((hX n).integrable_exp_mul t) (ae_of_all _ fun _ => (Real.exp_pos _).le)]
        exact ENNReal.ofReal_le_ofReal ((hX n).mgf_le t)
  have hint (t : ℝ) : Integrable (fun w => Real.exp (t*Y w)) μ := by
    refine ⟨(Real.continuous_exp.measurable.comp (measurable_const.mul hY)).aestronglyMeasurable,?_⟩
    apply (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ => (Real.exp_pos _).le)).2
    exact (hbound t).trans_lt ENNReal.ofReal_lt_top
  refine ⟨hint,fun t => ?_⟩
  have h := hbound t
  change (∫⁻ w, ENNReal.ofReal (Real.exp (t*Y w)) ∂μ) ≤ _ at h
  rw [← ofReal_integral_eq_lintegral_ofReal (hint t) (ae_of_all _ fun _ => (Real.exp_pos _).le)] at h
  exact (ENNReal.ofReal_le_ofReal_iff (Real.exp_pos _).le).1 h

end SubGaussianLimit

namespace GaussianConcentration

open GaussianRotationBound
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E]

theorem lipschitz_integrable {f : E → ℝ} {L : ℝ≥0} (hf : LipschitzWith L f) :
    Integrable f (stdGaussian E) := by
  have hi : Integrable (fun x : E => (L:ℝ)*‖x‖ + ‖f 0‖) (stdGaussian E) :=
    ((IsGaussian.integrable_id (μ := stdGaussian E)).norm.const_mul (L:ℝ)).add (integrable_const _)
  apply hi.mono' hf.continuous.aestronglyMeasurable
  apply ae_of_all
  intro x
  have hd := hf.dist_le_mul x 0
  rw [dist_zero_right,dist_eq_norm] at hd
  have htri := norm_add_le (f x - f 0) (f 0)
  rw [sub_add_cancel] at htri
  linarith

theorem difference_bound {f : E → ℝ} {L : ℝ≥0} (hf : LipschitzWith L f) :
    HasSubgaussianMGF (fun z : E × E => f z.2 - f z.1) (L^2 * (Real.toNNReal K)^2)
      ((stdGaussian E).prod (stdGaussian E)) := by
  let ε := fun n : ℕ => (1:ℝ)/((n:ℝ)+1)
  have hε (n : ℕ) : 0 < ε n := by dsimp [ε]; positivity
  choose g hsm hLip happ using (fun n : ℕ => GaussianSmoothApprox.smooth_approx hf (hε n))
  have hlim (x : E) : Tendsto (fun n => g n x) atTop (𝓝 (f x)) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    apply squeeze_zero (fun _ => dist_nonneg) (fun n => happ n x)
    have he : Tendsto ε atTop (𝓝 0) := by
      exact tendsto_one_div_add_atTop_nhds_zero_nat
    simpa using he.const_mul (L:ℝ)
  apply SubGaussianLimit.pointwise_limit (X := fun n (z : E × E) => g n z.2 - g n z.1)
  · intro n
    apply symm_subG (g n) (fderiv ℝ (g n)) ((hsm n).continuous_fderiv (by simp))
    · intro x; exact ((hsm n).differentiable (by simp) x).hasFDerivAt
    · exact fun _ => norm_fderiv_le_of_lipschitz ℝ (hLip n)
  · exact (hf.continuous.measurable.comp measurable_snd).sub (hf.continuous.measurable.comp measurable_fst)
  · exact fun z => (hlim z.2).sub (hlim z.1)

theorem centered_bound {f : E → ℝ} {L : ℝ≥0} (hf : LipschitzWith L f) :
    HasSubgaussianMGF (fun x => f x - ∫ y, f y ∂stdGaussian E)
      (L^2 * (Real.toNNReal K)^2) (stdGaussian E) :=
  GaussianCentering.center_of_independent_diff (lipschitz_integrable hf) (difference_bound hf)

end GaussianConcentration

namespace GaussianMetricBounds

open GaussianConcentration GaussianRotationBound Metric
open scoped RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E]

theorem metric_neighborhood (S : Set E) (hS : (1/2:ℝ) ≤ (stdGaussian E).real S) {r : ℝ} (hr : 0 ≤ r) :
    (stdGaussian E).real {x | r ≤ infDist x S} ≤ 2*Real.exp (-r^2/(2*K^2)) := by
  let μ := stdGaussian E
  let T := {x | r ≤ infDist x S}
  let B := {z : E × E | r ≤ infDist z.2 S - infDist z.1 S}
  have hsub : S ×ˢ T ⊆ B := by
    intro z hz
    change r ≤ infDist z.2 S - infDist z.1 S
    rw [infDist_zero_of_mem hz.1,sub_zero]
    exact hz.2
  have hprod := measureReal_mono (μ := μ.prod μ) hsub (measure_ne_top _ _)
  rw [measureReal_prod_prod] at hprod
  have htail := (difference_bound (E := E) (lipschitz_infDist_pt S)).measure_ge_le hr
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have htail' : (μ.prod μ).real B ≤ Real.exp (-r^2/(2*K^2)) := by
    simpa only [one_pow,one_mul,NNReal.coe_pow,Real.coe_toNNReal K hK] using htail
  have hhalf := mul_le_mul_of_nonneg_right hS (measureReal_nonneg (μ := μ) (s := T))
  linarith [hprod.trans htail']

theorem expected_norm_sq :
    ∫ x : E, ‖x‖^2 ∂stdGaussian E = Module.finrank ℝ E := by
  let b := stdOrthonormalBasis ℝ E
  let a := fun i => innerSL ℝ (b i)
  have hm (i) : ∫ x : E, (a i x)^2 ∂stdGaussian E = 1 := by
    have h := variance_dual_stdGaussian (a i)
    rw [variance_eq_integral (a i).continuous.aemeasurable,integral_strongDual_stdGaussian] at h
    simpa [a,innerSL_apply_norm,b.orthonormal.1 i] using h
  calc
    _ = ∫ x : E, ∑ i, (a i x)^2 ∂stdGaussian E := integral_congr_ae (ae_of_all _ fun x => (b.sum_sq_inner_right x).symm)
    _ = ∑ i, ∫ x : E, (a i x)^2 ∂stdGaussian E := integral_finsetSum _ (fun i _ =>
      (IsGaussian.memLp_dual _ (a i) 2 (by simp)).integrable_sq)
    _ = _ := by simp [hm]

theorem expected_norm_le :
    (∫ x : E, ‖x‖ ∂stdGaussian E) ≤ Real.sqrt (Module.finrank ℝ E) := by
  have h := variance_nonneg (fun x : E => ‖x‖) (stdGaussian E)
  have hmem : MemLp (fun x : E => ‖x‖) 2 (stdGaussian E) := (IsGaussian.memLp_two_id (μ := stdGaussian E)).norm
  rw [variance_eq_sub hmem] at h
  change 0 ≤ (∫ x : E, ‖x‖^2 ∂stdGaussian E) - _ at h
  rw [expected_norm_sq] at h
  exact (Real.le_sqrt (by positivity) (by positivity)).mpr (by linarith)

theorem norm_tail {r : ℝ} (hr : 0 ≤ r) :
    (stdGaussian E).real {x | Real.sqrt (Module.finrank ℝ E) + r ≤ ‖x‖} ≤
      Real.exp (-r^2/(2*K^2)) := by
  have h := (centered_bound (E := E) (@lipschitzWith_one_norm E _)).measure_ge_le hr
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have h' : (stdGaussian E).real {x | r ≤ ‖x‖ - ∫ z : E, ‖z‖ ∂stdGaussian E} ≤
      Real.exp (-r^2/(2*K^2)) := by
    simpa only [one_pow,one_mul,NNReal.coe_pow,Real.coe_toNNReal K hK] using h
  apply le_trans (measureReal_mono ?_ (measure_ne_top _ _)) h'
  intro x hx
  change _ + r ≤ ‖x‖ at hx
  change r ≤ ‖x‖ - _
  linarith [expected_norm_le (E := E)]

end GaussianMetricBounds



open MeasureTheory ProbabilityTheory Set Filter WithLp Matrix
open scoped RealInnerProductSpace ENNReal NNReal BigOperators

namespace GaussianMatrixProbe

abbrev V (n : ℕ) := EuclideanSpace ℝ (Fin n)
abbrev Flat (m n : ℕ) := EuclideanSpace ℝ (Fin m × Fin n)

noncomputable def op {m n : ℕ} (X : Flat m n) : V n →L[ℝ] V m :=
  (Matrix.toEuclideanLin (Matrix.of fun i j => X (i,j))).toContinuousLinearMap

lemma entry {m n : ℕ} (X : Flat m n) (v : V n) (i : Fin m) :
    op X v i = ∑ j, X (i,j)*v j := rfl

lemma op_cont {m n : ℕ} : Continuous (op : Flat m n → V n →L[ℝ] V m) := by
  let T : Flat m n →ₗ[ℝ] V n →L[ℝ] V m := {
    toFun := op
    map_add' := by intro x y; ext v i; simp [entry,add_mul,Finset.sum_add_distrib]
    map_smul' := by intro a x; ext v i; simp [entry,Finset.mul_sum,mul_assoc] }
  exact T.continuous_of_finiteDimensional

noncomputable def outer {m n : ℕ} (u : V m) (v : V n) : Flat m n := toLp 2 fun p => u p.1 * v p.2

lemma norm_outer_sq {m n : ℕ} (u : V m) (v : V n) :
    ‖outer u v‖^2 = ‖u‖^2 * ‖v‖^2 := by
  simp only [EuclideanSpace.real_norm_sq_eq,outer,PiLp.toLp_apply,Fintype.sum_prod_type,mul_pow]
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]

lemma inner_outer {m n : ℕ} (X : Flat m n) (u : V m) (v : V n) :
    ⟪op X v,u⟫ = ⟪X,outer u v⟫ := by
  simp only [PiLp.inner_apply,Real.inner_apply,entry,outer,PiLp.toLp_apply,Fintype.sum_prod_type,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- For a fixed vector, multiplying by a standard Gaussian matrix produces an isotropic
Gaussian vector with standard deviation equal to the input norm. -/
lemma map_fixed {m n : ℕ} (v : V n) :
    (stdGaussian (Flat m n)).map (fun X => op X v) =
      (stdGaussian (V m)).map (fun z => ‖v‖ • z) := by
  apply Measure.ext_of_charFun
  funext u
  have hleft : charFun ((stdGaussian (Flat m n)).map (fun X => op X v)) u =
      charFun (stdGaussian (Flat m n)) (outer u v) := by
    simp only [charFun_apply]
    rw [integral_map (op_cont.clm_apply continuous_const).aemeasurable (by fun_prop)]
    simp only [inner_outer]
  have hright : charFun ((stdGaussian (V m)).map (fun z => ‖v‖ • z)) u =
      charFun (stdGaussian (V m)) (‖v‖ • u) := by
    simp only [charFun_apply]
    rw [integral_map (φ := fun z : V m => ‖v‖ • z) (by fun_prop) (by fun_prop)]
    simp only [real_inner_smul_left,real_inner_smul_right]
  have hnorm : ‖outer u v‖ = ‖‖v‖ • u‖ := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by
    rw [norm_outer_sq,norm_smul,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg v),mul_pow,mul_comm])
  rw [hleft,hright,charFun_stdGaussian,charFun_stdGaussian,hnorm]

/-- Bessel's inequality bounds the error energy of a matrix on any orthonormal family
by the sum of the squares of all of its entries. -/
lemma frame_energy {m n r : ℕ} (X : Flat m n) (v : Fin r → V n) (hv : Orthonormal ℝ v) :
    ∑ j, ‖op X (v j)‖^2 ≤ ‖X‖^2 := by
  let row := fun i : Fin m => (toLp 2 fun t : Fin n => X (i,t) : V n)
  have hinner (i : Fin m) (j : Fin r) : op X (v j) i = ⟪v j,row i⟫ := by
    simp [entry,PiLp.inner_apply,Real.inner_apply,row]
  simp only [EuclideanSpace.real_norm_sq_eq, hinner, Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro i _
  have h := hv.sum_inner_products_le (s := Finset.univ) (row i)
  simpa [Real.norm_eq_abs,EuclideanSpace.real_norm_sq_eq,row] using h

end GaussianMatrixProbe

namespace GaussianProbeTail

open GaussianMatrixProbe
open scoped RealInnerProductSpace
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

lemma dual_witness (X : E →L[ℝ] F) {H : ℝ} (hH : 0 ≤ H) (hX : H < ‖X‖) :
    ∃ a : E →L[ℝ] ℝ, H < ‖a‖ ∧ ∀ x, a x ≤ ‖X x‖ := by
  have hex : ∃ v, H*‖v‖ < ‖X v‖ := by
    by_contra! hall
    exact (not_le_of_gt hX) (X.opNorm_le_bound hH hall)
  obtain ⟨v,hv⟩ := hex
  have hv0 : v ≠ 0 := by intro hz; simp [hz] at hv
  have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
  have hwpos : 0 < ‖X v‖ := lt_of_le_of_lt (mul_nonneg hH (norm_nonneg _)) hv
  let w := ‖X v‖⁻¹ • X v
  let a := (innerSL ℝ w).comp X
  have hw : ‖w‖ = 1 := by simp [w,norm_smul,Real.norm_eq_abs,abs_of_pos hwpos,hwpos.ne']
  have hav : a v = ‖X v‖ := by
    change ⟪‖X v‖⁻¹ • X v,X v⟫ = _
    rw [real_inner_smul_left,real_inner_self_eq_norm_sq]
    field_simp [hwpos.ne']
  refine ⟨a,?_,?_⟩
  · have h := a.le_opNorm v
    rw [hav,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)] at h
    nlinarith [lt_of_lt_of_le hv h]
  · intro x
    change ⟪w,X x⟫ ≤ _
    simpa only [hw,one_mul] using real_inner_le_norm w (X x)

/-- A random Gaussian input detects every operator of large norm with at least
the probability of a one-dimensional Gaussian interval. No sphere net is used. -/
theorem detect (X : E →L[ℝ] F) {H r : ℝ} (hH : 0 ≤ H) (hX : H < ‖X‖) (hr : 0 < r) :
    (gaussianReal 0 1).real (Icc r (r+1)) ≤ (stdGaussian E).real {x | r*H < ‖X x‖} := by
  obtain ⟨a,ha,hop⟩ := dual_witness X hH hX
  have hmap := IsGaussian.map_eq_gaussianReal (μ := stdGaussian E) a
  rw [integral_strongDual_stdGaussian,variance_dual_stdGaussian] at hmap
  have heq : (gaussianReal 0 1).map (fun z : ℝ => ‖a‖*z) = (stdGaussian E).map a := by
    rw [hmap,gaussianReal_map_const_mul,mul_zero,mul_one]
    congr 1; exact NNReal.eq (by simp)
  let T := Ioi (r*H)
  calc
    _ ≤ (gaussianReal 0 1).real ((fun z : ℝ => ‖a‖*z) ⁻¹' T) := by
      refine measureReal_mono ?_ (measure_ne_top _ _)
      intro z hz
      change r*H < ‖a‖*z
      have hle := mul_le_mul_of_nonneg_left hz.1 (norm_nonneg a)
      nlinarith [mul_pos hr (sub_pos.mpr ha)]
    _ = (stdGaussian E).real (a ⁻¹' T) := by
      rw [← map_measureReal_apply (f := fun z : ℝ => ‖a‖*z) (by fun_prop) measurableSet_Ioi,
        heq,map_measureReal_apply a.continuous.measurable measurableSet_Ioi]
    _ ≤ _ := measureReal_mono (fun x hx => lt_of_lt_of_le (show r*H < a x from hx) (hop x)) (measure_ne_top _ _)

end GaussianProbeTail

namespace GaussianMatrixMeasure
theorem product_lower {U V : Type*} [MeasurableSpace U] [MeasurableSpace V]
    (μ : Measure U) (ν : Measure V) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {E : Set (U × V)} (hE : MeasurableSet E) {S : Set U} (hS : MeasurableSet S)
    {b : ℝ} (hb : 0 ≤ b) (hf : ∀ x ∈ S, b ≤ ν.real (Prod.mk x ⁻¹' E)) :
    μ.real S * b ≤ (μ.prod ν).real E := by
  have hbound : ENNReal.ofReal b * μ S ≤ (μ.prod ν) E := by
    rw [Measure.prod_apply hE,← setLIntegral_const]
    calc
      _ ≤ ∫⁻ x in S, ν (Prod.mk x ⁻¹' E) ∂μ := by
        apply setLIntegral_mono_ae' hS
        filter_upwards with x hx
        exact (ENNReal.ofReal_le_ofReal (hf x hx)).trans_eq (ofReal_measureReal (measure_ne_top _ _))
      _ ≤ _ := lintegral_mono' Measure.restrict_le_self le_rfl
  have h := ENNReal.toReal_mono (measure_ne_top _ _) hbound
  simpa [measureReal_def,ENNReal.toReal_ofReal hb,mul_comm] using h


end GaussianMatrixMeasure

namespace GaussianOperatorMedian

open GaussianMatrixProbe GaussianProbeTail GaussianMetricBounds
open GaussianMatrixMeasure

theorem fiber_comparison {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (μ : Measure A) (ν : Measure B) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {S : Set A} {T : Set B} {E : Set (A × B)} (hS : MeasurableSet S)
    (hT : MeasurableSet T) (hE : MeasurableSet E)
    {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hq' : q ≤ 1)
    (hleft : ∀ x ∈ S, p ≤ ν.real (Prod.mk x ⁻¹' E))
    (hright : ∀ y ∈ T, μ.real ((fun x => (x,y)) ⁻¹' E) ≤ q) :
    μ.real S * p ≤ ν.real Tᶜ + q := by
  have h1 := product_lower μ ν hE hS hp hleft
  have h2 : ν.real T * (1-q) ≤ (ν.prod μ).real (Prod.swap ⁻¹' Eᶜ) := by
    apply product_lower ν μ (hE.compl.preimage measurable_swap) hT (sub_nonneg.mpr hq')
    intro y hy
    change _ ≤ μ.real (((fun x => (x,y)) ⁻¹' E)ᶜ)
    have hm : MeasurableSet ((fun x : A => (x,y)) ⁻¹' E) := hE.preimage (by fun_prop)
    rw [measureReal_compl hm,probReal_univ]
    linarith [hright y hy]
  rw [← map_measureReal_apply measurable_swap hE.compl,Measure.prod_swap,
    measureReal_compl hE,probReal_univ] at h2
  rw [measureReal_compl hT,probReal_univ]
  have ht1 : ν.real T ≤ 1 := by simpa using (measureReal_mono (μ := ν) (Set.subset_univ T) (measure_ne_top _ _))
  nlinarith [mul_nonneg (sub_nonneg.mpr ht1) hq]

theorem probe_bound (m n : ℕ) {R r B : ℝ} (hR : 0 < R) (hr : 0 < r) (hB : 0 ≤ B)
    {q₁ q₂ : ℝ} (hq₂ : 0 ≤ q₂) (hq₂' : q₂ ≤ 1)
    (h₁ : (stdGaussian (V n)).real {z | R < ‖z‖} ≤ q₁)
    (h₂ : (stdGaussian (V m)).real {z | B < ‖z‖} ≤ q₂) :
    (stdGaussian (Flat m n)).real {X | R*B/r < ‖op X‖} *
        (gaussianReal 0 1).real (Icc r (r+1)) ≤ q₁+q₂ := by
  let H := R*B/r
  let E := {p : Flat m n × V n | R*B < ‖op p.1 p.2‖}
  let S := {X : Flat m n | H < ‖op X‖}
  let T := {z : V n | ‖z‖ ≤ R}
  have hS : MeasurableSet S := measurableSet_lt measurable_const op_cont.norm.measurable
  have hT : MeasurableSet T := measurableSet_le continuous_norm.measurable measurable_const
  have hE : MeasurableSet E := measurableSet_lt measurable_const ((op_cont.comp continuous_fst).clm_apply continuous_snd).norm.measurable
  have h := fiber_comparison (stdGaussian (Flat m n)) (stdGaussian (V n)) hS hT hE
    (p := (gaussianReal 0 1).real (Icc r (r+1))) (q := q₂) measureReal_nonneg hq₂ hq₂' (by
      intro X hX
      have hb := detect (op X) (H := H) (r := r) (by dsimp [H]; positivity) hX hr
      rw [show r*H = R*B by dsimp [H]; field_simp] at hb
      exact hb) (by
      intro v hv
      let U := {w : V m | R*B < ‖w‖}
      have hU : MeasurableSet U := measurableSet_lt measurable_const continuous_norm.measurable
      change (stdGaussian (Flat m n)).real ((fun X => op X v) ⁻¹' U) ≤ q₂
      rw [← map_measureReal_apply (op_cont.clm_apply continuous_const).measurable hU,map_fixed,
        map_measureReal_apply (f := fun z : V m => ‖v‖ • z) (by fun_prop) hU]
      apply le_trans (measureReal_mono ?_ (measure_ne_top _ _)) h₂
      intro w hw
      change R*B < ‖‖v‖ • w‖ at hw
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg v)] at hw
      by_contra! hw'
      change ¬ B < ‖w‖ at hw'
      exact hw.not_ge (mul_le_mul (show ‖v‖ ≤ R from hv) (le_of_not_gt hw') (norm_nonneg _) hR.le))
  apply h.trans
  have hc : Tᶜ = {z : V n | R < ‖z‖} := by ext; simp [T]
  rw [hc]
  linarith

end GaussianOperatorMedian

namespace GaussianScalarMass
noncomputable abbrev G := gaussianReal 0 1
lemma planted_scalar {L : ℝ} (hL : 0 ≤ L) :
    (Real.sqrt (2*Real.pi))⁻¹ * Real.exp (-(L+1)^2/2) ≤ G.real (Icc L (L+1)) := by
  let c := (Real.sqrt (2*Real.pi))⁻¹ * Real.exp (-(L+1)^2/2)
  have hpos : 0 ≤ ∫ z in Icc L (L+1), gaussianPDFReal 0 1 z :=
    integral_nonneg fun x => gaussianPDFReal_nonneg 0 1 x
  rw [measureReal_def,gaussianReal_apply_eq_integral 0 (by norm_num : (1:ℝ≥0) ≠ 0),
    ENNReal.toReal_ofReal hpos]
  calc
    _ = ∫ _ in Icc L (L+1), c := by
      rw [setIntegral_const, Real.volume_real_Icc_of_le (by linarith)]
      simp [c]
    _ ≤ _ := by
      apply setIntegral_mono_on (by simp) (integrable_gaussianPDFReal 0 1).integrableOn measurableSet_Icc
      intro x hx
      dsimp [c,gaussianPDFReal]
      simp only [mul_one, sub_zero]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Real.exp_le_exp.mpr
      have hx0 := hL.trans hx.1
      have hsq := sq_le_sq' (by linarith : -(L+1) ≤ x) hx.2
      linarith

end GaussianScalarMass

namespace GaussianOperatorMedian

open GaussianMatrixProbe GaussianMetricBounds GaussianRotationBound

theorem probe_norm_tail (d n : ℕ) :
    (stdGaussian (V d)).real {z | Real.sqrt d + 8*Real.sqrt n < ‖z‖} ≤ Real.exp (-8*(n:ℝ)) := by
  let r := 8*Real.sqrt n
  have hr : 0 ≤ r := by dsimp [r]; positivity
  have h := norm_tail (E := V d) hr
  have hd : Module.finrank ℝ (V d) = d := by simp [V]
  rw [hd] at h
  apply le_trans (measureReal_mono (s₂ := {z : V d | Real.sqrt d + r ≤ ‖z‖}) ?_ (measure_ne_top _ _)) (h.trans ?_)
  · intro z hz; change Real.sqrt d + r < ‖z‖ at hz; exact hz.le
  · apply Real.exp_le_exp.mpr
    have hK0 : 0 < K := by dsimp [K]; positivity
    have hK : K < 2 := by dsimp [K]; linarith [Real.pi_lt_four]
    have hK2 : K^2 ≤ 4 := by nlinarith [mul_nonneg (sub_nonneg.mpr hK.le) (by linarith : 0 ≤ 2+K)]
    apply (div_le_iff₀ (by positivity)).mpr
    dsimp [r]
    have hs := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) n)
    have hmul := mul_le_mul_of_nonneg_left hK2 (Nat.cast_nonneg (α := ℝ) n)
    nlinarith

theorem op_norm_median (m n : ℕ) (hn : 4 ≤ n) :
    (1/2:ℝ) ≤ (stdGaussian (Flat m n)).real {X | ‖op X‖ ≤ 9*(Real.sqrt m+8*Real.sqrt n)} := by
  let r := Real.sqrt n
  let B := Real.sqrt m+8*r
  let μ := stdGaussian (Flat m n)
  let S := {X : Flat m n | 9*B < ‖op X‖}
  have hN : (4:ℝ) ≤ n := by exact_mod_cast hn
  have hr : 0 < r := Real.sqrt_pos.mpr (by linarith)
  have hr1 : 1 ≤ r := Real.one_le_sqrt.2 (by linarith)
  have hr2 : r^2 = n := Real.sq_sqrt (Nat.cast_nonneg n)
  have hq : Real.exp (-8*(n:ℝ)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hp := probe_bound m n (R := 9*r) (r := r) (B := B) (by positivity) hr (by dsimp [B]; positivity)
    (Real.exp_pos _).le hq (q₁ := Real.exp (-8*(n:ℝ))) (by
      simpa only [show 9*r = Real.sqrt n+8*Real.sqrt n by dsimp [r]; ring] using probe_norm_tail n n)
    (probe_norm_tail m n)
  rw [show 9*r*B/r = 9*B by field_simp] at hp
  have hc : (1/4:ℝ) ≤ (Real.sqrt (2*Real.pi))⁻¹ := by
    rw [← one_div (Real.sqrt (2*Real.pi))]
    exact one_div_le_one_div_of_le (by positivity) ((Real.sqrt_le_iff).2 ⟨by norm_num, by linarith [Real.pi_lt_four]⟩)
  have he : Real.exp (-2*(n:ℝ)) ≤ Real.exp (-(r+1)^2/2) := by
    apply Real.exp_le_exp.mpr
    nlinarith [sq_nonneg (r-1),mul_nonneg (sub_nonneg.mpr hr1) (by linarith : 0 ≤ r+1)]
  have hg := GaussianScalarMass.planted_scalar hr.le
  have hmass : (1/4:ℝ)*Real.exp (-2*(n:ℝ)) ≤ (gaussianReal 0 1).real (Icc r (r+1)) :=
    (mul_le_mul hc he (Real.exp_pos _).le (by positivity)).trans hg
  have hbad : μ.real S ≤ 1/2 := by
    have hmul := mul_le_mul_of_nonneg_left hmass (measureReal_nonneg (μ := μ) (s := S))
    change μ.real S * _ ≤ _ at hp
    have heq : Real.exp (-8*(n:ℝ)) = Real.exp (-2*(n:ℝ)) / Real.exp (6*(n:ℝ)) := by
      rw [← Real.exp_sub]; congr 1; ring
    rw [heq] at hp
    have hab : μ.real S * (1/4) ≤ 2 / Real.exp (6*(n:ℝ)) := by
      apply le_of_mul_le_mul_right (a := Real.exp (-2*(n:ℝ))) _ (Real.exp_pos _)
      calc
        _ = μ.real S * ((1/4)*Real.exp (-2*(n:ℝ))) := by ring
        _ ≤ _ := hmul.trans hp
        _ = _ := by ring
    have hexp := Real.add_one_le_exp (6*(n:ℝ))
    have hsmall : 2 / Real.exp (6*(n:ℝ)) ≤ 1/8 := by
      apply (div_le_iff₀ (Real.exp_pos _)).2
      linarith
    linarith
  have hS : MeasurableSet S := measurableSet_lt measurable_const op_cont.norm.measurable
  change _ ≤ μ.real {X | ‖op X‖ ≤ 9*B}
  rw [show {X : Flat m n | ‖op X‖ ≤ 9*B} = Sᶜ by ext; simp [S],measureReal_compl hS,probReal_univ]
  linarith

end GaussianOperatorMedian
namespace GaussianColumn

open GaussianConcentration GaussianRotationBound
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E]

noncomputable def loss {m : ℕ} (a : Fin m → E →L[ℝ] ℝ) (b : Fin m → ℝ) (x : E) : ℝ :=
  ∑ i, max 0 (-b i-a i x)

/-- The sum of negative parts costs √m times the Euclidean operator bound. -/
theorem loss_lipschitz {m : ℕ} (a : Fin m → E →L[ℝ] ℝ) (b : Fin m → ℝ)
    {s : ℝ≥0} (hs : ∀ x, ∑ i, a i x ^ 2 ≤ (s:ℝ)^2 * ‖x‖^2) :
    LipschitzWith (Real.toNNReal (Real.sqrt m) * s) (loss a b) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have point (i : Fin m) :
      |max 0 (-b i-a i x) - max 0 (-b i-a i y)| ≤ |a i (x-y)| := by
    rw [map_sub]
    rcases le_total 0 (-b i-a i x) with hx | hx <;> rcases le_total 0 (-b i-a i y) with hy | hy
    all_goals simp only [max_eq_right, max_eq_left, hx, hy, abs_le] <;> constructor <;>
      linarith [le_abs_self (a i x-a i y),neg_le_abs (a i x-a i y)]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin m => (1:ℝ)) (fun i => |a i (x-y)|)
  simp only [one_mul,one_pow,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,sq_abs] at hcs
  have h2 : (∑ i, |a i (x-y)|)^2 ≤ ((Real.sqrt m)*(s:ℝ)*‖x-y‖)^2 := by
    apply hcs.trans
    rw [mul_pow,mul_pow,Real.sq_sqrt (Nat.cast_nonneg m)]
    have hu := mul_le_mul_of_nonneg_left (hs (x-y)) (Nat.cast_nonneg (α := ℝ) m)
    linarith
  rw [Real.dist_eq,loss,loss,← Finset.sum_sub_distrib,dist_eq_norm,NNReal.coe_mul,
    Real.coe_toNNReal _ (Real.sqrt_nonneg _)]
  exact (Finset.abs_sum_le_sum_abs _ _).trans <| (Finset.sum_le_sum fun i _ => point i).trans <|
    le_of_sq_le_sq h2 (by positivity)

/-- Each residual coordinate with a sufficiently large standard deviation contributes
a definite amount to the expected negative part, with arbitrary correlations across coordinates. -/
theorem expected_negative (a : E →L[ℝ] ℝ) {b σ D : ℝ} (hσ : 0 < σ)
    (ha : σ ≤ ‖a‖) (hD : 0 ≤ D) (hb : b ≤ D*σ) :
    σ*(gaussianReal 0 1).real (Icc (D+1) (D+2)) ≤
      ∫ x, max 0 (-b-a x) ∂stdGaussian E := by
  let g := fun t : ℝ => max 0 (-b-t)
  have hg : Continuous g := continuous_const.max (continuous_const.sub continuous_id)
  have hmap := IsGaussian.map_eq_gaussianReal (μ := stdGaussian E) a
  rw [integral_strongDual_stdGaussian,variance_dual_stdGaussian] at hmap
  have hscale := gaussianReal_map_const_mul (μ := 0) (v := 1) (-‖a‖)
  have heq : (gaussianReal 0 1).map (fun x : ℝ => -‖a‖ * x) = (stdGaussian E).map a := by
    rw [hmap,hscale,mul_zero,mul_one]
    congr 1
    apply NNReal.eq
    simp [NNReal.coe_mk]
  have hchange : (∫ x, g (a x) ∂stdGaussian E) = ∫ z, g (-‖a‖*z) ∂gaussianReal 0 1 := by
    rw [← integral_map a.continuous.aemeasurable hg.aestronglyMeasurable,← heq]
    exact integral_map (by fun_prop) hg.aestronglyMeasurable
  change _ ≤ ∫ x, g (a x) ∂stdGaussian E
  rw [hchange]
  let I := Icc (D+1) (D+2)
  have hi : Integrable (fun z : ℝ => g (-‖a‖*z)) (gaussianReal 0 1) := by
    exact (integrable_const _).sup ((integrable_const _).sub
      ((IsGaussian.integrable_id (μ := gaussianReal 0 1)).const_mul (-‖a‖)))
  calc
    _ = ∫ _ in I, σ ∂gaussianReal 0 1 := by rw [setIntegral_const,smul_eq_mul,mul_comm]
    _ ≤ ∫ z in I, g (-‖a‖*z) ∂gaussianReal 0 1 := by
      apply setIntegral_mono_on (integrable_const _) hi.integrableOn measurableSet_Icc
      intro z hz
      have hz1 : D+1 ≤ z := hz.1
      apply le_trans _ (le_max_right _ _)
      nlinarith [mul_nonneg (sub_nonneg.mpr ha) (by linarith : 0 ≤ z),
        mul_nonneg hσ.le (sub_nonneg.mpr hz1)]
    _ ≤ _ := setIntegral_le_integral hi (ae_of_all _ fun _ => le_max_left _ _)

theorem mean_loss_lower {m : ℕ} (a : Fin m → E →L[ℝ] ℝ) (b : Fin m → ℝ)
    (S : Finset (Fin m)) {σ D : ℝ} (hσ : 0 < σ) (hD : 0 ≤ D)
    (ha : ∀ i ∈ S, σ ≤ ‖a i‖) (hb : ∀ i ∈ S, b i ≤ D*σ) :
    (S.card:ℝ)*σ*(gaussianReal 0 1).real (Icc (D+1) (D+2)) ≤ ∫ x, loss a b x ∂stdGaussian E := by
  unfold loss
  rw [integral_finsetSum]
  · have h := Finset.sum_le_sum (s := S) fun i hi => expected_negative (a i) hσ (ha i hi) hD (hb i hi)
    simp only [Finset.sum_const,nsmul_eq_mul] at h
    rw [mul_assoc]
    apply h.trans
    apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    exact fun _ _ _ => integral_nonneg fun _ => le_max_left _ _
  · intro i _
    exact (integrable_const _).sup ((integrable_const _).sub (IsGaussian.integrable_dual _ (a i)))

theorem column_probability {m : ℕ} (a : Fin m → E →L[ℝ] ℝ) (b : Fin m → ℝ)
    {s : ℝ≥0} (hs : ∀ x, ∑ i, a i x ^ 2 ≤ (s:ℝ)^2 * ‖x‖^2)
    {M : ℝ} (hM : 0 ≤ M) (hmean : M ≤ ∫ x, loss a b x ∂stdGaussian E) :
    (stdGaussian E).real {x | ∀ i, 0 < b i + a i x} ≤
      Real.exp (-M^2/(2*((Real.sqrt m)*(s:ℝ))^2*K^2)) := by
  have h := (centered_bound (loss_lipschitz a b hs)).neg.measure_ge_le hM
  let T := {x | M ≤ - (loss a b x - ∫ y, loss a b y ∂stdGaussian E)}
  have hsub : {x | ∀ i, 0 < b i + a i x} ⊆ T := by
    intro x hx
    have hz : loss a b x = 0 := Finset.sum_eq_zero fun i _ => max_eq_left (by linarith [hx i])
    change M ≤ -(loss a b x - _)
    rw [hz]; linarith
  apply (measureReal_mono hsub (measure_ne_top _ _)).trans
  apply h.trans_eq
  congr 2
  push_cast
  rw [Real.coe_toNNReal _ (Real.sqrt_nonneg _), Real.coe_toNNReal K (by dsimp [K]; positivity)]
  ring

end GaussianColumn

open Set Module
open scoped RealInnerProductSpace BigOperators

namespace GaussianGreedySubspace

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

lemma extend {r : ℕ} {v : Fin r → E} (hv : Orthonormal ℝ v) {u : E}
    (hu : ‖u‖ = 1) (ho : ∀ j, ⟪v j,u⟫ = 0) :
    Orthonormal ℝ (Fin.cons u v) := by
  constructor
  · intro i; refine Fin.cases ?_ (fun j => ?_) i
    · simpa using hu
    · simpa using hv.1 j
  · intro i
    induction i using Fin.cases with
    | zero =>
      intro j
      induction j using Fin.cases with
      | zero => simp
      | succ j => intro _; simpa [real_inner_comm] using ho j
    | succ i =>
      intro j
      induction j using Fin.cases with
      | zero => intro _; simpa using ho i
      | succ j => intro h; simpa using hv.2 (show i ≠ j by simpa using h)


/-- A maximal orthonormal family of large directions leaves bounded norm on its orthogonal
complement. The squared error budget pays for both the number and the total energy of these
directions. This avoids selecting singular vectors of a random matrix as measurable functions. -/
theorem split (X Y : E →L[ℝ] F) {K S : ℝ} (hK : 0 ≤ K) (hY : ‖Y‖ ≤ K)
    (hbudget : ∀ (r : ℕ) (v : Fin r → E), Orthonormal ℝ v →
      ∑ i, ‖(X-Y) (v i)‖^2 ≤ S) :
    ∃ (r : ℕ) (v : Fin r → E), Orthonormal ℝ v ∧ (r:ℝ)*K^2 ≤ S ∧
      (∑ j, ‖X (v j)‖^2) ≤ 4*S ∧
      ∀ x : E, (∀ j, ⟪v j,x⟫ = 0) → ‖X x‖ ≤ (2*K)*‖x‖ := by
  classical
  let P := fun r : ℕ => ∃ v : Fin r → E, Orthonormal ℝ v ∧ ∀ j, 2*K < ‖X (v j)‖
  let T := (Finset.range (Module.finrank ℝ E + 1)).filter P
  have hsize {r : ℕ} (h : P r) : r ≤ Module.finrank ℝ E := by
    obtain ⟨v,hv,_⟩ := h
    simpa using hv.linearIndependent.fintype_card_le_finrank
  have hmem {r : ℕ} (h : P r) : r ∈ T :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have := hsize h; omega),h⟩
  have h0 : 0 ∈ T := hmem ⟨Fin.elim0,by constructor <;> intro i <;> exact Fin.elim0 i,fun j => Fin.elim0 j⟩
  let r := T.max' ⟨0,h0⟩
  have hrT : r ∈ T := T.max'_mem _
  obtain ⟨v,hv,hbig⟩ := (Finset.mem_filter.mp hrT).2
  have hy (j : Fin r) : ‖Y (v j)‖ ≤ K := by
    simpa [hv.1 j] using (Y.le_opNorm (v j)).trans (mul_le_mul_of_nonneg_right hY (norm_nonneg _))
  have htriangle (j : Fin r) : ‖X (v j)‖ ≤ ‖(X-Y) (v j)‖ + ‖Y (v j)‖ := by
    simpa using norm_sub_le (X (v j)-Y (v j)) (-Y (v j))
  have he (j : Fin r) : K ≤ ‖(X-Y) (v j)‖ := by linarith [hy j,htriangle j,hbig j]
  have he' (j : Fin r) : ‖X (v j)‖ ≤ 2*‖(X-Y) (v j)‖ := by linarith [hy j,htriangle j,he j]
  refine ⟨r,v,hv,?_,?_,?_⟩
  · have ha := Finset.sum_le_sum (s := Finset.univ) fun (i : Fin r) _ => pow_le_pow_left₀ hK (he i) 2
    simpa using ha.trans (hbudget r v hv)
  · calc
      _ ≤ ∑ j, (2*‖(X-Y) (v j)‖)^2 := Finset.sum_le_sum fun j _ => pow_le_pow_left₀ (norm_nonneg _) (he' j) 2
      _ = 4 * ∑ j, ‖(X-Y) (v j)‖^2 := by rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intros; ring
      _ ≤ _ := by gcongr; exact hbudget r v hv
  · intro x horth
    by_contra! hx
    have hx0 : x ≠ 0 := by intro hz; simp [hz] at hx
    have hn := norm_pos_iff.mpr hx0
    let u := ‖x‖⁻¹ • x
    have hu : ‖u‖ = 1 := by simp [u,norm_smul,Real.norm_eq_abs,abs_of_pos hn,hn.ne']
    have hvu : Orthonormal ℝ (Fin.cons u v) := extend hv hu (fun j => by simp [u,inner_smul_right,horth j])
    have hXu : 2*K < ‖X u‖ := by
      rw [show X u = ‖x‖⁻¹ • X x by simp [u],norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos hn,← div_eq_inv_mul]
      exact (lt_div_iff₀ hn).mpr hx
    have hnext : P (r+1) := ⟨Fin.cons u v,hvu,fun j => Fin.cases (by simpa using hXu) (fun i => by simpa using hbig i) j⟩
    have hle : r+1 ≤ r := T.le_max' (r+1) (hmem hnext)
    omega

end GaussianGreedySubspace

open MeasureTheory ProbabilityTheory Set WithLp
open scoped RealInnerProductSpace ENNReal NNReal ComplexConjugate

namespace GaussianOrthogonal

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F]

lemma product_standard :
    ((stdGaussian E).prod (stdGaussian F)).map (toLp 2) = stdGaussian (WithLp 2 (E × F)) := by
  apply Measure.ext_of_charFun
  funext t
  rw [charFun_prod,charFun_stdGaussian,charFun_stdGaussian,charFun_stdGaussian,← Complex.exp_add]
  congr 1
  have h := WithLp.prod_norm_sq_eq_of_L2 t
  have hc := congrArg (fun x : ℝ => (x : ℂ)) h
  push_cast at hc
  change (↑‖t‖ : ℂ)^2 = (↑‖t.ofLp.1‖ : ℂ)^2 + (↑‖t.ofLp.2‖ : ℂ)^2 at hc
  linear_combination hc/2

lemma add_law (H : Submodule ℝ E) :
    MeasurePreserving (fun z : H × Hᗮ => (z.1 : E) + (z.2 : E))
      ((stdGaussian H).prod (stdGaussian Hᗮ)) (stdGaussian E) := by
  have h₁ : MeasurePreserving (toLp 2 : H × Hᗮ → WithLp 2 (H × Hᗮ))
      ((stdGaussian H).prod (stdGaussian Hᗮ)) (stdGaussian (WithLp 2 (H × Hᗮ))) :=
    ⟨(WithLp.homeomorphProd 2 H Hᗮ).symm.continuous.measurable,product_standard⟩
  have h₂ : MeasurePreserving H.orthogonalDecomposition.symm
      (stdGaussian (WithLp 2 (H × Hᗮ))) (stdGaussian E) :=
    ⟨H.orthogonalDecomposition.symm.continuous.measurable,stdGaussian_map _⟩
  exact h₂.comp h₁

lemma restricted_dual (H : Submodule ℝ E) (x : E) :
    (innerSL ℝ x).comp H.subtypeL = innerSL ℝ (H.orthogonalProjectionOnto x) := by
  ext u
  change ⟪x,(u:E)⟫ = ⟪H.orthogonalProjectionOnto x,u⟫
  simp

/-- The row variances of independent high and low components add to the full variance. -/
lemma split_dual_energy (H : Submodule ℝ E) (a : E →L[ℝ] ℝ) :
    ‖a‖^2 = ‖a.comp H.subtypeL‖^2 + ‖a.comp Hᗮ.subtypeL‖^2 := by
  obtain ⟨x,hx⟩ := (InnerProductSpace.toDual ℝ E).surjective a
  change innerSL ℝ x = a at hx
  rw [← hx,restricted_dual,restricted_dual,innerSL_apply_norm,innerSL_apply_norm,innerSL_apply_norm]
  exact Submodule.norm_sq_eq_add_norm_sq_projection x H

end GaussianOrthogonal

open MeasureTheory ProbabilityTheory Set WithLp
open scoped RealInnerProductSpace ENNReal NNReal

namespace GaussianSmallNorm

lemma one_laplace :
    ∫ x : ℝ, Real.exp (-x^2/2) ∂gaussianReal 0 1 = (Real.sqrt 2)⁻¹ := by
  rw [integral_gaussianReal_eq_integral_smul (by norm_num : (1:ℝ≥0) ≠ 0)]
  have hp (x : ℝ) : gaussianPDFReal 0 1 x • Real.exp (-x^2/2) =
      (Real.sqrt (2*Real.pi))⁻¹ * Real.exp (-1*x^2) := by
    simp only [gaussianPDFReal,smul_eq_mul,NNReal.coe_one,mul_one,sub_zero,mul_assoc,← Real.exp_add]
    congr 2; ring
  simp_rw [hp]
  rw [integral_const_mul,integral_gaussian,div_one,Real.sqrt_mul (by norm_num)]
  have hs := Real.sqrt_pos.mpr Real.pi_pos
  field_simp

lemma laplace {ι : Type*} [Fintype ι] :
    ∫ x : EuclideanSpace ℝ ι, Real.exp (-‖x‖^2/2) ∂stdGaussian (EuclideanSpace ℝ ι) =
      ((Real.sqrt 2)⁻¹)^Fintype.card ι := by
  rw [← map_pi_eq_stdGaussian,integral_map (by fun_prop) (by fun_prop)]
  have h (a : ι → ℝ) : Real.exp (-‖toLp 2 a‖^2/2) = ∏ i, Real.exp (-(a i)^2/2) := by
    rw [← Real.exp_sum,EuclideanSpace.real_norm_sq_eq]
    congr 1
    rw [← Finset.sum_div,Finset.sum_neg_distrib]
  simp_rw [h]
  rw [integral_fintype_prod_eq_pow (fun x : ℝ => Real.exp (-x^2/2)),one_laplace]

lemma small_probability {ι : Type*} [Fintype ι] :
    (stdGaussian (EuclideanSpace ℝ ι)).real {x | ‖x‖^2 ≤ (Fintype.card ι:ℝ)/2} ≤
      Real.exp ((1/4 - Real.log 2/2)*(Fintype.card ι:ℝ)) := by
  let d := (Fintype.card ι : ℝ)
  let μ := stdGaussian (EuclideanSpace ℝ ι)
  let f := fun x : EuclideanSpace ℝ ι => Real.exp (-‖x‖^2/2)
  have hi : Integrable f μ := by
    apply (integrable_const (μ := μ) (1:ℝ)).mono'
    · dsimp [f]; fun_prop
    · apply ae_of_all
      intro x
      change ‖Real.exp _‖ ≤ 1
      rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),Real.exp_le_one_iff]
      have := sq_nonneg ‖x‖; linarith
  have ht := mul_meas_ge_le_integral_of_nonneg (ae_of_all μ fun x => (Real.exp_pos (-‖x‖^2/2)).le) hi (Real.exp (-d/4))
  change Real.exp (-d/4)* μ.real {x | Real.exp (-d/4) ≤ Real.exp (-‖x‖^2/2)} ≤ _ at ht
  rw [laplace] at ht
  have heq : {x : EuclideanSpace ℝ ι | Real.exp (-d/4) ≤ Real.exp (-‖x‖^2/2)} = {x | ‖x‖^2 ≤ d/2} := by
    ext x; simp only [mem_ofPred_eq,Real.exp_le_exp]; constructor <;> intro h <;> linarith
  rw [heq] at ht
  have hs : (Real.sqrt 2)⁻¹ = Real.exp (-(Real.log 2)/2) := by
    rw [Real.sqrt_eq_rpow,Real.rpow_def_of_pos (by norm_num : (0:ℝ)<2),← Real.exp_neg]
    congr 1; ring
  change μ.real {x | ‖x‖^2 ≤ d/2} ≤ _
  rw [hs,← Real.exp_nat_mul] at ht
  apply le_of_mul_le_mul_left (a := Real.exp (-d/4)) _ (Real.exp_pos _)
  calc
    _ ≤ _ := ht
    _ = _ := by rw [← Real.exp_add]; congr 1; dsimp [d]; ring

end GaussianSmallNorm
namespace GaussianRowSplit

open GaussianMatrixProbe

noncomputable def row {m n : ℕ} (X : Flat m n) (i : Fin m) : V n := toLp 2 fun j => X (i,j)
noncomputable def rowL {m n : ℕ} (X : Flat m n) (i : Fin m) : V n →L[ℝ] ℝ := innerSL ℝ (row X i)

lemma apply_row {m n : ℕ} (X : Flat m n) (i : Fin m) (v : V n) :
    rowL X i v = op X v i := by
  simp [rowL,row,entry,PiLp.inner_apply,Real.inner_apply,mul_comm]

lemma total {m n : ℕ} (X : Flat m n) : ∑ i, ‖rowL X i‖^2 = ‖X‖^2 := by
  simp [rowL,innerSL_apply_norm,EuclideanSpace.real_norm_sq_eq,row,Fintype.sum_prod_type]

lemma energy_bound {m : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a : Fin m → E →L[ℝ] ℝ) (x : E) :
    ∑ i, (a i x)^2 ≤ (∑ i, ‖a i‖^2)*‖x‖^2 := by
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  simpa [mul_pow,Real.norm_eq_abs] using
    pow_le_pow_left₀ (norm_nonneg _) ((a i).le_opNorm x) 2

/-- The Frobenius error supplies a subspace of controlled dimension and total row energy.
On its orthogonal complement the matrix has uniformly bounded operator norm. -/
theorem exists_subspace {m n : ℕ} (X Y : Flat m n) {K S : ℝ} (hK : 0 ≤ K)
    (hY : ‖op Y‖ ≤ K) (hd : ‖X-Y‖^2 ≤ S) :
    ∃ H : Submodule ℝ (V n), (Module.finrank ℝ H:ℝ)*K^2 ≤ S ∧
      (∑ i, ‖(rowL X i).comp H.subtypeL‖^2) ≤ 4*S ∧
      ∀ x : Hᗮ, ‖op X (x : V n)‖ ≤ (2*K)*‖x‖ := by
  classical
  have herr : op X-op Y = op (X-Y) := by
    ext v i
    simp [entry,sub_mul,Finset.sum_sub_distrib]
  obtain ⟨r,v,hv,hr,he,hl⟩ := GaussianGreedySubspace.split (op X) (op Y) hK hY
    (fun r v hv => by rw [herr]; exact (frame_energy (X-Y) v hv).trans hd)
  let H := Submodule.span ℝ ((Finset.univ.image v : Finset (V n)) : Set (V n))
  let b : OrthonormalBasis (↥(Finset.univ : Finset (Fin r))) ℝ H := OrthonormalBasis.span hv Finset.univ
  have hdim : Module.finrank ℝ H = r := by simpa using Module.finrank_eq_card_basis b.toBasis
  refine ⟨H,by rwa [hdim],?_,?_⟩
  · have hrow (i : Fin m) : ‖(rowL X i).comp H.subtypeL‖^2 = ∑ j, (op X (v j) i)^2 := by
      rw [b.norm_dual]
      have hc (j : ↥(Finset.univ : Finset (Fin r))) : ((b j : H) : V n) = v j :=
        OrthonormalBasis.span_apply hv Finset.univ j
      simp only [ContinuousLinearMap.comp_apply,Submodule.subtypeL_apply,hc,apply_row]
      simp
    simp_rw [hrow]
    rw [Finset.sum_comm]
    simpa only [EuclideanSpace.real_norm_sq_eq] using he
  · intro x
    apply hl
    intro j
    apply (H.mem_orthogonal _).mp x.2
    exact Submodule.subset_span (by simp)

lemma low_bounds {m n : ℕ} (X : Flat m n) (H : Submodule ℝ (V n))
    {K S : ℝ} (hK : 0 ≤ K)
    (hh : (∑ i, ‖(rowL X i).comp H.subtypeL‖^2) ≤ 4*S)
    (hl : ∀ x : Hᗮ, ‖op X (x : V n)‖ ≤ (2*K)*‖x‖) :
    ‖X‖^2 - 4*S ≤ ∑ i, ‖(rowL X i).comp Hᗮ.subtypeL‖^2 ∧
    (∀ i, ‖(rowL X i).comp Hᗮ.subtypeL‖ ≤ 2*K) ∧
    (∀ x : Hᗮ, ∑ i, ((rowL X i).comp Hᗮ.subtypeL x)^2 ≤ (2*K)^2*‖x‖^2) := by
  have ht := total X
  simp_rw [GaussianOrthogonal.split_dual_energy H (rowL X _)] at ht
  rw [Finset.sum_add_distrib] at ht
  refine ⟨by linarith,?_,?_⟩
  · intro i
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro x
    rw [ContinuousLinearMap.comp_apply,Submodule.subtypeL_apply,apply_row]
    exact (PiLp.norm_apply_le _ _).trans (hl x)
  · intro x
    simp only [ContinuousLinearMap.comp_apply,Submodule.subtypeL_apply,apply_row]
    rw [← EuclideanSpace.real_norm_sq_eq,← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hl x) 2

end GaussianRowSplit
open scoped BigOperators

namespace GaussianRowCount

/-- A row whose variance exceeds the baseline either counts as usable or pays for its
large positive shift from the common squared-shift budget. -/
theorem many {m : ℕ} (v b : Fin m → ℝ) {σ U T M : ℝ}
    (hσ : 0 ≤ σ) (hT : 0 < T) (h0 : ∀ i, 0 ≤ v i) (hv : ∀ i, v i ≤ U)
    (hU : 0 < U)
    (hbudget : M*U^2 + (m:ℝ)*σ^2 + U^2*(∑ i, (b i)^2)/T^2 ≤ ∑ i, (v i)^2) :
    ∃ S : Finset (Fin m), M ≤ S.card ∧ (∀ i ∈ S, σ ≤ v i) ∧ (∀ i ∈ S, b i ≤ T) := by
  classical
  let S := Finset.univ.filter fun i => σ ≤ v i ∧ b i ≤ T
  have mem (i : Fin m) : i ∈ S ↔ σ ≤ v i ∧ b i ≤ T := by simp [S]
  refine ⟨S,?_,fun i hi => ((mem i).mp hi).1,fun i hi => ((mem i).mp hi).2⟩
  have hpoint (i : Fin m) : v i ^ 2 ≤ (if i ∈ S then U^2 else 0) + σ^2 + (U^2/T^2)*(b i)^2 := by
    have hterm : 0 ≤ (U^2/T^2)*(b i)^2 := by positivity
    have hcap := pow_le_pow_left₀ (h0 i) (hv i) 2
    by_cases hi : i ∈ S
    · rw [if_pos hi]; linarith [sq_nonneg σ]
    · rw [if_neg hi,zero_add]
      by_cases hsmall : v i ≤ σ
      · linarith [pow_le_pow_left₀ (h0 i) hsmall 2]
      · have hlarge : T < b i := by
          by_contra! hc
          exact hi ((mem i).mpr ⟨(lt_of_not_ge hsmall).le,hc⟩)
        have hsq := pow_le_pow_left₀ hT.le hlarge.le 2
        have hmul := mul_le_mul_of_nonneg_left hsq (show 0 ≤ U^2/T^2 by positivity)
        have he : U^2/T^2*T^2=U^2 := by field_simp
        rw [he] at hmul
        linarith [sq_nonneg σ]
  have hh := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hpoint i)
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    ← Finset.mul_sum] at hh
  have hind : (∑ i : Fin m, if i ∈ S then U^2 else 0) = (S.card:ℝ)*U^2 := by
    rw [← Finset.sum_filter]; simp
  rw [hind] at hh
  apply le_of_mul_le_mul_right (a := U^2) _ (by positivity)
  calc
    M*U^2 ≤ (∑ i, (v i)^2) - (m:ℝ)*σ^2 - U^2*(∑ i, (b i)^2)/T^2 := by linarith
    _ ≤ _ := by rw [div_mul_eq_mul_div] at hh; linarith

end GaussianRowCount
namespace GaussianMatrixMeasure

theorem product_upper {U V : Type*} [MeasurableSpace U] [MeasurableSpace V]
    (μ : Measure U) (ν : Measure V) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {E : Set (U × V)} (hE : MeasurableSet E) {S : Set U} (hS : MeasurableSet S)
    {b : ℝ} (hb : 0 ≤ b) (hf : ∀ x ∈ S, ν.real (Prod.mk x ⁻¹' E) ≤ b) :
    (μ.prod ν).real E ≤ μ.real Sᶜ + b := by
  by_cases hb1 : b ≤ 1
  · have h := product_lower μ ν hE.compl hS (sub_nonneg.mpr hb1) (fun x hx => by
      have hsx : MeasurableSet (Prod.mk x ⁻¹' E) := hE.preimage (by fun_prop)
      rw [Set.preimage_compl,measureReal_compl hsx,probReal_univ]
      linarith [hf x hx])
    rw [measureReal_compl hE,probReal_univ] at h
    rw [measureReal_compl hS,probReal_univ]
    have hmass : μ.real S ≤ 1 := measureReal_le_one
    nlinarith [mul_nonneg (sub_nonneg.mpr hmass) hb]
  · linarith [show (μ.prod ν).real E ≤ 1 from measureReal_le_one, measureReal_nonneg (μ := μ) (s := Sᶜ)]

end GaussianMatrixMeasure
namespace GaussianUpperColumn

open GaussianMatrixProbe GaussianRowSplit GaussianRotationBound

noncomputable def mass (D : ℝ) := (gaussianReal 0 1).real (Icc (D+1) (D+2))
noncomputable def rate (m : ℕ) (K M σ D : ℝ) :=
  (M*σ*mass D)^2 / (2*((Real.sqrt m)*(2*K))^2*GaussianRotationBound.K^2)

/-- For a fixed matrix, the high Gaussian projection has a norm tail and every remaining
high projection leaves a conditional negative-part concentration bound. -/
theorem conditional {m n : ℕ} (X Y : Flat m n) {K S R t σ D M : ℝ}
    (hK : 0 < K) (hS : 0 ≤ S) (ht : 0 ≤ t) (hσ : 0 < σ) (hD : 0 < D) (hM : 0 ≤ M)
    (hY : ‖op Y‖ ≤ K) (hd : ‖X-Y‖^2 ≤ S)
    (hR : Real.sqrt (S/K^2)+t ≤ R)
    (hbudget : M*(2*K)^2+(m:ℝ)*σ^2+(2*K)^2*(4*S*R^2)/(D*σ)^2 ≤ ‖X‖^2-4*S) :
    (stdGaussian (V n)).real {x | ∀ i, 0 < op X x i} ≤
      Real.exp (-t^2/(2*GaussianRotationBound.K^2)) + Real.exp (-rate m K M σ D) := by
  classical
  obtain ⟨H,hr,henergy,hop⟩ := exists_subspace X Y hK.le hY hd
  obtain ⟨hlow,hcap,hsum⟩ := low_bounds X H hK.le henergy hop
  let a := fun i => (rowL X i).comp Hᗮ.subtypeL
  let b := fun (u : H) i => (rowL X i).comp H.subtypeL u
  let Vpos := {x : V n | ∀ i, 0 < op X x i}
  have hm : MeasurableSet Vpos := by
    simp only [Vpos,Set.ofPred_forall]
    exact MeasurableSet.iInter fun i => measurableSet_lt measurable_const (by fun_prop)
  let F := fun z : H × Hᗮ => (z.1:V n) + (z.2:V n)
  let E := F ⁻¹' Vpos
  have hp := GaussianOrthogonal.add_law H
  have hE : MeasurableSet E := hm.preimage hp.measurable
  let A := {u : H | ‖u‖ < R}
  have hA : MeasurableSet A := measurableSet_lt (by fun_prop) measurable_const
  have hdim : (Module.finrank ℝ H:ℝ) ≤ S/K^2 := (le_div_iff₀ (by positivity)).mpr hr
  have htail : (stdGaussian H).real Aᶜ ≤ Real.exp (-t^2/(2*GaussianRotationBound.K^2)) := by
    apply le_trans (measureReal_mono ?_ (measure_ne_top _ _)) (GaussianMetricBounds.norm_tail ht)
    intro u hu
    change ¬ ‖u‖ < R at hu
    exact ((add_le_add_left (Real.sqrt_le_sqrt hdim) t).trans hR).trans (le_of_not_gt hu)
  have hfiber (u : H) (hu : u ∈ A) :
      (stdGaussian Hᗮ).real (Prod.mk u ⁻¹' E) ≤ Real.exp (-rate m K M σ D) := by
    have huR : ‖u‖ ≤ R := (show ‖u‖ < R from hu).le
    have hb : (∑ i, (b u i)^2) ≤ 4*S*R^2 :=
      (energy_bound (fun i => (rowL X i).comp H.subtypeL) u).trans
        (mul_le_mul henergy (pow_le_pow_left₀ (norm_nonneg _) huR 2) (sq_nonneg _) (by positivity))
    have hbudget' :
        M*(2*K)^2+(m:ℝ)*σ^2+(2*K)^2*(∑ i, b u i ^2)/(D*σ)^2 ≤ ∑ i, ‖a i‖^2 := by
      apply le_trans _ (hbudget.trans hlow)
      gcongr
    obtain ⟨T,hT,hσT,hbT⟩ := GaussianRowCount.many (fun i => ‖a i‖) (b u) hσ.le
      (mul_pos hD hσ) (fun i => norm_nonneg (a i)) hcap (by positivity) hbudget'
    have hmean := GaussianColumn.mean_loss_lower a (b u) T hσ hD.le hσT hbT
    have hmass : 0 ≤ mass D := measureReal_nonneg
    have hmean' : M*σ*mass D ≤ ∫ z, GaussianColumn.loss a (b u) z ∂stdGaussian Hᗮ :=
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hT hσ.le) hmass).trans hmean
    let s : ℝ≥0 := ⟨2*K,by positivity⟩
    have hc := GaussianColumn.column_probability a (b u) (s := s) hsum (by positivity) hmean'
    have hsub : Prod.mk u ⁻¹' E ⊆ {z | ∀ i, 0 < b u i + a i z} := by
      intro z hz i
      have hz' : 0 < op X ((u:V n) + (z:V n)) i := hz i
      simpa [a,b,apply_row] using hz'
    change (stdGaussian Hᗮ).real {z | ∀ i, 0 < b u i + a i z} ≤
      Real.exp (-(M*σ*mass D)^2/(2*(Real.sqrt m*(2*K))^2*GaussianRotationBound.K^2)) at hc
    rw [neg_div] at hc
    exact (measureReal_mono (μ := stdGaussian Hᗮ) hsub (measure_ne_top _ _)).trans hc
  have h := GaussianMatrixMeasure.product_upper (stdGaussian H) (stdGaussian Hᗮ) hE hA
    (Real.exp_pos _).le hfiber
  rw [← map_measureReal_apply hp.measurable hm,hp.map_eq] at h
  exact h.trans (add_le_add htail le_rfl)

end GaussianUpperColumn

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal BigOperators NNReal
open OMA.S_mo_249969

namespace GaussianMatrixMeasure

noncomputable abbrev G := gaussianReal 0 1
noncomputable abbrev vector (n : ℕ) : Measure (Fin n → ℝ) := Measure.pi (fun _ => G)

instance matrixLaw_probability (m n : ℕ) : IsProbabilityMeasure (matrixLaw m n) := by
  unfold matrixLaw
  infer_instance

theorem rows_preserving (m n : ℕ) :
    MeasurePreserving (fun X : (Fin m × Fin n → ℝ) => fun i t => X (i,t))
      (matrixLaw m n) (Measure.pi (fun _ : Fin m => vector n)) := by
  refine ⟨by fun_prop,?_⟩
  have hh := Measure.infinitePi_map_curry (fun (_ : Fin m) (_ : Fin n) => G)
  simp only [Measure.infinitePi_eq_pi] at hh
  exact hh

theorem cols_preserving (n k : ℕ) :
    MeasurePreserving (fun Y : (Fin n × Fin k → ℝ) => fun j t => Y (t,j))
      (matrixLaw n k) (Measure.pi (fun _ : Fin k => vector n)) := by
  let e := Equiv.prodComm (Fin n) (Fin k)
  have h := (rows_preserving k n).comp (measurePreserving_piCongrLeft
    (α := fun _ : Fin k × Fin n => ℝ) (fun _ => G) e)
  exact h

theorem all_cols {n k : ℕ} {S : Set (Fin n → ℝ)} (hS : MeasurableSet S) :
    (matrixLaw n k).real {Y | ∀ j : Fin k, (fun t => Y (t,j)) ∈ S} = ((vector n).real S)^k := by
  let T := Set.univ.pi fun _ : Fin k => S
  have hT : MeasurableSet T := MeasurableSet.univ_pi fun _ => hS
  have h := cols_preserving n k
  calc
    _ = (matrixLaw n k).real ((fun Y j t => Y (t,j)) ⁻¹' T) := by
      congr 1; ext; simp [T]
    _ = _ := by
      rw [← map_measureReal_apply h.measurable hT,h.map_eq]
      simp [T,measureReal_def,Measure.pi_pi]

end GaussianMatrixMeasure
open OMA.S_mo_249969

namespace GaussianUpperFinite

open GaussianMatrixMeasure GaussianMatrixProbe GaussianUpperColumn Metric

theorem preserving (m n : ℕ) : MeasurePreserving (toLp 2)
    (matrixLaw m n) (stdGaussian (Flat m n)) := ⟨by fun_prop,map_pi_eq_stdGaussian⟩

theorem vector_preserving (n : ℕ) : MeasurePreserving (toLp 2)
    (vector n) (stdGaussian (V n)) := ⟨by fun_prop,map_pi_eq_stdGaussian⟩

theorem matrix_transfer (m n k : ℕ) (A : Set (Flat m n)) (hA : MeasurableSet A)
    {q : ℝ} (hq : 0 ≤ q)
    (hf : ∀ X ∈ A, (stdGaussian (V n)).real {z | ∀ i, 0 < op X z i} ≤ q) :
    orthantProbability m n k ≤ (stdGaussian (Flat m n)).real Aᶜ + q^k := by
  let E := {Z : ((Fin m × Fin n → ℝ) × (Fin n × Fin k → ℝ)) |
    ∀ (i : Fin m) (j : Fin k), 0 < ∑ t : Fin n, Z.1 (i,t) * Z.2 (t,j)}
  have hE : MeasurableSet E := by
    simp only [E,Set.ofPred_forall]
    exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => measurableSet_lt
      measurable_const (Finset.measurable_fun_sum _ (fun t _ => by fun_prop))
  let S := (toLp 2) ⁻¹' A
  have hS : MeasurableSet S := hA.preimage (preserving m n).measurable
  have hall (X : Fin m × Fin n → ℝ) (hX : X ∈ S) : (matrixLaw n k).real (Prod.mk X ⁻¹' E) ≤ q^k := by
    let B := {z : V n | ∀ i, 0 < op (toLp 2 X) z i}
    have hB : MeasurableSet B := by
      simp only [B,Set.ofPred_forall]
      exact MeasurableSet.iInter fun i => measurableSet_lt measurable_const (by fun_prop)
    let T := (toLp 2) ⁻¹' B
    have hT : MeasurableSet T := hB.preimage (vector_preserving n).measurable
    have heq : Prod.mk X ⁻¹' E = {Y | ∀ j : Fin k, (fun t => Y (t,j)) ∈ T} := by
      ext Y
      exact ⟨fun h j i => h i j,fun h i j => h j i⟩
    rw [heq,all_cols hT]
    apply pow_le_pow_left₀ measureReal_nonneg _ k
    change (vector n).real ((toLp 2) ⁻¹' B) ≤ q
    rw [← map_measureReal_apply (vector_preserving n).measurable hB,(vector_preserving n).map_eq]
    exact hf _ hX
  have h := product_upper (matrixLaw m n) (matrixLaw n k) hE hS (pow_nonneg hq k) hall
  have hc : (matrixLaw m n).real Sᶜ = (stdGaussian (Flat m n)).real Aᶜ := by
    change (matrixLaw m n).real ((toLp 2) ⁻¹' Aᶜ) = _
    rw [← map_measureReal_apply (preserving m n).measurable hA.compl,(preserving m n).map_eq]
  rwa [hc] at h

/-- Explicit finite-size orthant bound with free parameters for the large dimension
asymptotics. The bad matrix cases arise from a Frobenius norm tail and distance to an
operator norm ball of Gaussian mass at least one half. -/
theorem finite_upper (m n k : ℕ) {K S R t σ D M : ℝ}
    (hn : 4 ≤ n) (hK : 0 < K) (hS : 0 ≤ S) (ht : 0 ≤ t)
    (hσ : 0 < σ) (hD : 0 < D) (hM : 0 ≤ M)
    (hmed : 9*(Real.sqrt m+8*Real.sqrt n) ≤ K)
    (hR : Real.sqrt (S/K^2)+t ≤ R)
    (hbudget : M*(2*K)^2+(m:ℝ)*σ^2+(2*K)^2*(4*S*R^2)/(D*σ)^2 ≤ (m:ℝ)*n/2-4*S) :
    orthantProbability m n k ≤
      (2*Real.exp (-S/(2*GaussianRotationBound.K^2)) +
       Real.exp ((1/4 - Real.log 2/2)*((m:ℝ)*n))) +
      (Real.exp (-t^2/(2*GaussianRotationBound.K^2)) + Real.exp (-rate m K M σ D))^k := by
  classical
  let μ := stdGaussian (Flat m n)
  let C := {Y : Flat m n | ‖op Y‖ ≤ K}
  have hC : (1/2:ℝ) ≤ μ.real C := (GaussianOperatorMedian.op_norm_median m n hn).trans
    (measureReal_mono (fun _ h => h.trans hmed) (measure_ne_top _ _))
  have hCn : C.Nonempty := by
    by_contra! h
    rw [h] at hC
    norm_num at hC
  let A := {X : Flat m n | infDist X C < Real.sqrt S ∧ (m:ℝ)*n/2 < ‖X‖^2}
  have hA : MeasurableSet A := (measurableSet_lt (continuous_infDist_pt C).measurable measurable_const).inter
    (measurableSet_lt measurable_const (by fun_prop : Measurable (fun X : Flat m n => ‖X‖^2)))
  let W := {X : Flat m n | Real.sqrt S ≤ infDist X C}
  let Z := {X : Flat m n | ‖X‖^2 ≤ (m:ℝ)*n/2}
  have hsub : Aᶜ ⊆ W ∪ Z := by
    intro X hx
    change ¬ (_ ∧ _) at hx
    change Real.sqrt S ≤ infDist X C ∨ ‖X‖^2 ≤ (m:ℝ)*n/2
    exact (not_and_or.mp hx).imp le_of_not_gt le_of_not_gt
  have hnear := GaussianMetricBounds.metric_neighborhood C hC (Real.sqrt_nonneg S)
  rw [Real.sq_sqrt hS] at hnear
  have hsmall : μ.real Z ≤ Real.exp ((1/4-Real.log 2/2)*((m:ℝ)*n)) := by
    simpa [μ,Z,GaussianMatrixProbe.Flat,Fintype.card_prod] using GaussianSmallNorm.small_probability (ι := Fin m × Fin n)
  have hbad := (measureReal_mono (μ := μ) hsub (measure_ne_top _ _)).trans
    ((measureReal_union_le W Z).trans (add_le_add hnear hsmall))
  apply (matrix_transfer m n k A hA (by positivity) ?_).trans (add_le_add hbad le_rfl)
  intro X hX
  obtain ⟨Y,hY,hXY⟩ := (infDist_lt_iff hCn).mp hX.1
  have hd : ‖X-Y‖^2 ≤ S := by
    rw [← Real.sq_sqrt hS]
    exact pow_le_pow_left₀ (norm_nonneg _) (by simpa [dist_eq_norm] using hXY.le) 2
  exact conditional X Y hK hS ht hσ hD hM hY hd hR (hbudget.trans (by linarith [hX.2]))

theorem orthant_pos (m n k : ℕ) (hn : 0 < n) : 0 < orthantProbability m n k := by
  classical
  let I := Icc (1:ℝ) 2
  let Box := fun (u v : ℕ) => Set.univ.pi (fun _ : Fin u × Fin v => I)
  have hmass := GaussianScalarMass.planted_scalar (by norm_num : (0:ℝ) ≤ 1)
  have hI : 0 < G.real I := by
    have h := hmass.trans_lt' (by positivity)
    norm_num [I,G,GaussianScalarMass.G] at h ⊢
    exact h
  have hbox (u v : ℕ) : 0 < (matrixLaw u v).real (Box u v) := by
    simpa [matrixLaw,Box,measureReal_def,Measure.pi_pi,G] using pow_pos hI (u*v)
  have hsub : Box m n ×ˢ Box n k ⊆ {Z | ∀ (i : Fin m) (j : Fin k),
      0 < ∑ t : Fin n, Z.1 (i,t)*Z.2 (t,j)} := by
    intro z hz i j
    haveI : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
    apply Finset.sum_pos
    · intro t _
      exact mul_pos (lt_of_lt_of_le zero_lt_one ((hz.1 (i,t) (Set.mem_univ _)).1))
        (lt_of_lt_of_le zero_lt_one ((hz.2 (t,j) (Set.mem_univ _)).1))
    · exact Finset.univ_nonempty
  have h := measureReal_mono (μ := (matrixLaw m n).prod (matrixLaw n k)) hsub (measure_ne_top _ _)
  rw [measureReal_prod_prod] at h
  exact (mul_pos (hbox m n) (hbox n k)).trans_le h

end GaussianUpperFinite

end GaussianUpperProof

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal BigOperators NNReal
open OMA.S_mo_249969

namespace GaussianMatrixMeasure

noncomputable abbrev G := gaussianReal 0 1
noncomputable abbrev vector (n : ℕ) : Measure (Fin n → ℝ) := Measure.pi (fun _ => G)

instance matrixLaw_probability (m n : ℕ) : IsProbabilityMeasure (matrixLaw m n) := by
  unfold matrixLaw
  infer_instance

theorem product_lower {U V : Type*} [MeasurableSpace U] [MeasurableSpace V]
    (μ : Measure U) (ν : Measure V) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {E : Set (U × V)} (hE : MeasurableSet E) {S : Set U} (hS : MeasurableSet S)
    {b : ℝ} (hb : 0 ≤ b) (hf : ∀ x ∈ S, b ≤ ν.real (Prod.mk x ⁻¹' E)) :
    μ.real S * b ≤ (μ.prod ν).real E := by
  have hbound : ENNReal.ofReal b * μ S ≤ (μ.prod ν) E := by
    rw [Measure.prod_apply hE,← setLIntegral_const]
    calc
      _ ≤ ∫⁻ x in S, ν (Prod.mk x ⁻¹' E) ∂μ := by
        apply setLIntegral_mono_ae' hS
        filter_upwards with x hx
        exact (ENNReal.ofReal_le_ofReal (hf x hx)).trans_eq (ofReal_measureReal (measure_ne_top _ _))
      _ ≤ _ := lintegral_mono' Measure.restrict_le_self le_rfl
  have h := ENNReal.toReal_mono (measure_ne_top _ _) hbound
  simpa [measureReal_def,ENNReal.toReal_ofReal hb,mul_comm] using h

theorem rows_preserving (m n : ℕ) :
    MeasurePreserving (fun X : (Fin m × Fin n → ℝ) => fun i t => X (i,t))
      (matrixLaw m n) (Measure.pi (fun _ : Fin m => vector n)) := by
  refine ⟨by fun_prop,?_⟩
  have hh := Measure.infinitePi_map_curry (fun (_ : Fin m) (_ : Fin n) => G)
  simp only [Measure.infinitePi_eq_pi] at hh
  exact hh

theorem cols_preserving (n k : ℕ) :
    MeasurePreserving (fun Y : (Fin n × Fin k → ℝ) => fun j t => Y (t,j))
      (matrixLaw n k) (Measure.pi (fun _ : Fin k => vector n)) := by
  let e := Equiv.prodComm (Fin n) (Fin k)
  have h := (rows_preserving k n).comp (measurePreserving_piCongrLeft
    (α := fun _ : Fin k × Fin n => ℝ) (fun _ => G) e)
  exact h

theorem split_row (n : ℕ) (A : Set ℝ) (B : Set (Fin n → ℝ))
    (hA : MeasurableSet A) (hB : MeasurableSet B) :
    (vector (n+1)).real {x | x 0 ∈ A ∧ (fun t => x t.succ) ∈ B} = G.real A * (vector n).real B := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) (0 : Fin (n+1))
  have h := measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => G) (0 : Fin (n+1))
  have he : (vector (n+1)).real (e ⁻¹' (A ×ˢ B)) = (G.prod (vector n)).real (A ×ˢ B) := by
    rw [← map_measureReal_apply e.measurable (hA.prod hB),h.map_eq]
  exact he.trans (measureReal_prod_prod A B)

theorem all_rows {m n : ℕ} {S : Set (Fin n → ℝ)} (hS : MeasurableSet S) :
    (matrixLaw m n).real {X | ∀ i : Fin m, (fun t => X (i,t)) ∈ S} = ((vector n).real S)^m := by
  let T := Set.univ.pi fun _ : Fin m => S
  have hT : MeasurableSet T := MeasurableSet.univ_pi fun _ => hS
  have h := rows_preserving m n
  calc
    _ = (matrixLaw m n).real ((fun X i t => X (i,t)) ⁻¹' T) := by
      congr 1; ext; simp [T]
    _ = _ := by
      rw [← map_measureReal_apply h.measurable hT,h.map_eq]
      simp [T,measureReal_def,Measure.pi_pi]

theorem all_cols {n k : ℕ} {S : Set (Fin n → ℝ)} (hS : MeasurableSet S) :
    (matrixLaw n k).real {Y | ∀ j : Fin k, (fun t => Y (t,j)) ∈ S} = ((vector n).real S)^k := by
  let T := Set.univ.pi fun _ : Fin k => S
  have hT : MeasurableSet T := MeasurableSet.univ_pi fun _ => hS
  have h := cols_preserving n k
  calc
    _ = (matrixLaw n k).real ((fun Y j t => Y (t,j)) ⁻¹' T) := by
      congr 1; ext; simp [T]
    _ = _ := by
      rw [← map_measureReal_apply h.measurable hT,h.map_eq]
      simp [T,measureReal_def,Measure.pi_pi]

end GaussianMatrixMeasure



open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal BigOperators NNReal

namespace GaussianPlanting

open GaussianMatrixMeasure

lemma gaussian_subG (v : ℝ≥0) : HasSubgaussianMGF id v (gaussianReal 0 v) := by
  constructor
  · intro t; exact integrable_exp_mul_gaussianReal t
  · intro t; simp [mgf_id_gaussianReal]

lemma linear_tail {n : ℕ} (a : Fin n → ℝ) (v : ℝ≥0) (hv : ∑ t, (a t)^2 ≤ (v:ℝ))
    {u : ℝ} (hu : 0 ≤ u) :
    (vector n).real {y | u ≤ ∑ t, a t * y t} ≤ Real.exp (-u^2/(2*(v:ℝ))) := by
  let c (t : Fin n) : ℝ≥0 := ⟨(a t)^2, sq_nonneg _⟩
  have hterm (t : Fin n) : HasSubgaussianMGF (fun y : Fin n → ℝ => a t * y t) (c t) (vector n) := by
    have hmap : (vector n).map (fun y => a t * y t) = gaussianReal 0 (c t) := by
      have he : HasLaw (fun y : Fin n → ℝ => y t) G (vector n) :=
        ⟨(measurable_pi_apply t).aemeasurable,(measurePreserving_eval (fun _ : Fin n => G) t).map_eq⟩
      have hh := (gaussianReal_const_mul he (a t)).map_eq
      change (vector n).map (fun y => a t*y t) = gaussianReal (a t*0) ((NNReal.mk ((a t)^2) (sq_nonneg _))*1) at hh
      rw [mul_zero,mul_one] at hh
      exact hh
    apply (HasSubgaussianMGF.id_map_iff (measurable_const.mul (measurable_pi_apply t)).aemeasurable).1
    rw [hmap]
    exact gaussian_subG _
  have hInd := iIndepFun_pi (μ := fun _ : Fin n => G) (X := fun t x => a t*x) (by intro; fun_prop)
  have h := HasSubgaussianMGF.sum_of_iIndepFun hInd (s := Finset.univ) (fun t _ => hterm t)
  have h' : HasSubgaussianMGF (fun y : Fin n → ℝ => ∑ t, a t * y t) v (vector n) := by
    refine ⟨h.integrable_exp_mul,fun s => (h.mgf_le s).trans ?_⟩
    apply Real.exp_le_exp.mpr
    have hc : ((∑ t, c t : ℝ≥0) : ℝ) ≤ (v:ℝ) := by
      rw [NNReal.coe_sum]; exact hv
    gcongr
  exact h'.measure_ge_le hu

lemma residual_energy {n : ℕ} :
    (1/2 : ℝ) ≤ (vector n).real {x | ∑ t, (x t)^2 < 2*((n:ℝ)+1)} := by
  have hG : Integrable (fun x : ℝ => x^2) G :=
    (memLp_id_gaussianReal (μ := 0) (v := 1) 2).integrable_sq
  have hv := variance_fun_id_gaussianReal (μ := 0) (v := 1)
  rw [variance_eq_integral (by fun_prop)] at hv
  have hmoment : ∫ x, x^2 ∂G = 1 := by simpa using hv
  have hI (t : Fin n) : Integrable (fun x : Fin n → ℝ => (x t)^2) (vector n) :=
    (measurePreserving_eval (fun _ : Fin n => G) t).integrable_comp_of_integrable hG
  have hE (t : Fin n) : ∫ x : Fin n → ℝ, (x t)^2 ∂vector n = 1 := by
    have he := (measurePreserving_eval (fun _ : Fin n => G) t).map_eq
    rw [← he, integral_map (measurable_pi_apply t).aemeasurable (by fun_prop : AEStronglyMeasurable (fun z : ℝ => z^2) _)] at hmoment
    exact hmoment
  let f := fun x : Fin n → ℝ => ∑ t, (x t)^2
  have hsum : ∫ x, f x ∂vector n = n := by
    unfold f
    rw [integral_finsetSum _ (fun t _ => hI t)]
    simp [hE]
  have h := mul_meas_ge_le_integral_of_nonneg (μ := vector n) (f := f)
    (ae_of_all _ fun x => Finset.sum_nonneg fun t _ => sq_nonneg (x t))
    (integrable_finsetSum _ (fun t _ => hI t)) (2*((n:ℝ)+1))
  rw [hsum] at h
  have hm : MeasurableSet {x | 2*((n:ℝ)+1) ≤ f x} := by dsimp [f]; exact measurableSet_le (by fun_prop) (by fun_prop)
  have hcompl : {x | ∑ t, (x t)^2 < 2*((n:ℝ)+1)} = ({x | 2*((n:ℝ)+1) ≤ f x})ᶜ := by ext; simp [f]
  rw [hcompl,measureReal_compl hm,probReal_univ]
  have hpos : (0:ℝ) < 2*((n:ℝ)+1) := by positivity
  by_contra! h'
  have := mul_lt_mul_of_pos_left (show (1/2:ℝ) < (vector n).real {x | 2*((n:ℝ)+1) ≤ f x} by linarith) hpos
  linarith

lemma planted_scalar {L : ℝ} (hL : 0 ≤ L) :
    (Real.sqrt (2*Real.pi))⁻¹ * Real.exp (-(L+1)^2/2) ≤ G.real (Icc L (L+1)) := by
  let c := (Real.sqrt (2*Real.pi))⁻¹ * Real.exp (-(L+1)^2/2)
  have hpos : 0 ≤ ∫ z in Icc L (L+1), gaussianPDFReal 0 1 z :=
    integral_nonneg fun x => gaussianPDFReal_nonneg 0 1 x
  rw [measureReal_def,gaussianReal_apply_eq_integral 0 (by norm_num : (1:ℝ≥0) ≠ 0),
    ENNReal.toReal_ofReal hpos]
  calc
    _ = ∫ _ in Icc L (L+1), c := by
      rw [setIntegral_const, Real.volume_real_Icc_of_le (by linarith)]
      simp [c]
    _ ≤ _ := by
      apply setIntegral_mono_on (by simp) (integrable_gaussianPDFReal 0 1).integrableOn measurableSet_Icc
      intro x hx
      dsimp [c,gaussianPDFReal]
      simp only [mul_one, sub_zero]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Real.exp_le_exp.mpr
      have hx0 := hL.trans hx.1
      have hsq := sq_le_sq' (by linarith : -(L+1) ≤ x) hx.2
      linarith

end GaussianPlanting


open MeasureTheory ProbabilityTheory Set Filter WithLp
open scoped Topology ENNReal NNReal BigOperators
open OMA.S_mo_249969


open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal

namespace GaussianBipartite

variable {U V : Type*} [MeasurableSpace U] [MeasurableSpace V]
  (μ : Measure U) (ν : Measure V) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

noncomputable abbrev sample {U : Type*} [MeasurableSpace U] (μ : Measure U) (m : ℕ) :
    Measure (Fin m → U) := Measure.pi fun _ => μ

lemma real_fiber {E : Set (U × V)} (hE : MeasurableSet E) :
    (μ.prod ν).real E = ∫ u, ν.real (Prod.mk u ⁻¹' E) ∂μ := by
  rw [measureReal_def,Measure.prod_apply hE]
  exact (integral_toReal (measurable_measure_prodMk_left hE).aemeasurable
    (ae_of_all _ fun _ => measure_lt_top _ _)).symm

lemma swap_real {E : Set (U × V)} (hE : MeasurableSet E) :
    (ν.prod μ).real (Prod.swap ⁻¹' E) = (μ.prod ν).real E := by
  rw [← map_measureReal_apply measurable_swap hE,Measure.prod_swap]

lemma power_jensen {U : Type*} [MeasurableSpace U] (μ : Measure U) [IsProbabilityMeasure μ]
    (f : U → ℝ) (hf : Measurable f) (h0 : ∀ u, 0 ≤ f u) (h1 : ∀ u, f u ≤ 1) (k : ℕ) :
    (∫ u, f u ∂μ)^k ≤ ∫ u, (f u)^k ∂μ := by
  have hi : Integrable f μ := (integrable_const (μ := μ) (1:ℝ)).mono' hf.aestronglyMeasurable
    (ae_of_all _ fun u => by simpa [Real.norm_eq_abs,abs_of_nonneg (h0 u)] using h1 u)
  have hip : Integrable (fun u => (f u)^k) μ := (integrable_const (μ := μ) (1:ℝ)).mono'
    (hf.pow_const k).aestronglyMeasurable (ae_of_all _ fun u => by
      simpa [Real.norm_eq_abs,abs_of_nonneg (h0 u)] using pow_le_one₀ (h0 u) (h1 u) (n := k))
  exact (convexOn_pow k).map_integral_le (continuousOn_pow k) isClosed_Ici (ae_of_all _ h0) hi hip

lemma one_side (k : ℕ) {E : Set (U × V)} (hE : MeasurableSet E) :
    ((μ.prod ν).real E)^k ≤ (μ.prod (sample ν k)).real {w | ∀ j, (w.1,w.2 j) ∈ E} := by
  let T := {w : U × (Fin k → V) | ∀ j, (w.1,w.2 j) ∈ E}
  have hT : MeasurableSet T := by
    simp only [T,Set.ofPred_forall]
    exact MeasurableSet.iInter fun j => hE.preimage (by fun_prop)
  have hf (u : U) : (sample ν k).real (Prod.mk u ⁻¹' T) = (ν.real (Prod.mk u ⁻¹' E))^k := by
    have heq : Prod.mk u ⁻¹' T = Set.univ.pi (fun _ : Fin k => Prod.mk u ⁻¹' E) := by
      ext v; simp [T]
    simp [heq,sample,measureReal_def,Measure.pi_pi]
  change _ ≤ (μ.prod (sample ν k)).real T
  rw [real_fiber μ ν hE,real_fiber μ _ hT]
  simp_rw [hf]
  exact power_jensen μ _ (measurable_measure_prodMk_left hE).ennreal_toReal
    (fun _ => measureReal_nonneg) (fun _ => measureReal_le_one) k

/-- The homomorphism density of a complete bipartite graph dominates the product of
its edge densities. Both sides allow an arbitrary measurable relation. -/
theorem complete (m k : ℕ) {E : Set (U × V)} (hE : MeasurableSet E) :
    ((μ.prod ν).real E)^(m*k) ≤ ((sample μ m).prod (sample ν k)).real
      {w | ∀ i j, (w.1 i,w.2 j) ∈ E} := by
  let T := {z : V × (Fin m → U) | ∀ i, (z.2 i,z.1) ∈ E}
  have hT : MeasurableSet T := by
    simp only [T,Set.ofPred_forall]
    exact MeasurableSet.iInter fun j => hE.preimage (by fun_prop)
  have hr := one_side ν μ m (E := Prod.swap ⁻¹' E) (hE.preimage measurable_swap)
  rw [swap_real μ ν hE] at hr
  change ((μ.prod ν).real E)^m ≤ (ν.prod (sample μ m)).real T at hr
  have hc := one_side (sample μ m) ν k (E := Prod.swap ⁻¹' T) (hT.preimage measurable_swap)
  rw [swap_real ν _ hT] at hc
  rw [pow_mul]
  apply (pow_le_pow_left₀ (pow_nonneg measureReal_nonneg m) hr k).trans (hc.trans_eq ?_)
  congr 1
  ext w
  exact ⟨fun h i j => h j i,fun h j i => h i j⟩

end GaussianBipartite

namespace GaussianSharpPlant

open OMA.S_mo_249969 GaussianMatrixMeasure GaussianBipartite

lemma shuffle {A B C D : Type*} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C] [MeasurableSpace D]
    (μ : Measure A) (ν : Measure B) (κ : Measure C) (ρ : Measure D)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [IsProbabilityMeasure κ] [IsProbabilityMeasure ρ] :
    MeasurePreserving (fun w : (A × B) × (C × D) => ((w.1.1,w.2.1),(w.1.2,w.2.2)))
      ((μ.prod ν).prod (κ.prod ρ)) ((μ.prod κ).prod (ν.prod ρ)) := by
  have hbc : MeasurePreserving Prod.swap (ν.prod κ) (κ.prod ν) := ⟨measurable_swap,Measure.prod_swap⟩
  have hmid := (measurePreserving_prodAssoc κ ν ρ).comp ((hbc.prod (MeasurePreserving.id ρ)).comp
    ((measurePreserving_prodAssoc ν κ ρ).symm MeasurableEquiv.prodAssoc))
  exact ((measurePreserving_prodAssoc μ κ (ν.prod ρ)).symm MeasurableEquiv.prodAssoc).comp
    (((MeasurePreserving.id μ).prod hmid).comp (measurePreserving_prodAssoc μ ν (κ.prod ρ)))

lemma transpose_sample (n m : ℕ) :
    MeasurePreserving (fun x : Fin n → Fin m → ℝ => fun i j => x j i)
      (sample (vector m) n) (sample (vector n) m) := by
  have hu : MeasurePreserving (MeasurableEquiv.curry (Fin n) (Fin m) ℝ).symm
      (sample (vector m) n) (matrixLaw n m) := by
    refine ⟨(MeasurableEquiv.curry _ _ _).symm.measurable,?_⟩
    have h := Measure.infinitePi_map_curry_symm (fun (_ : Fin n) (_ : Fin m) => G)
    simp only [Measure.infinitePi_eq_pi] at h
    exact h
  exact (cols_preserving n m).comp hu

lemma split_samples (n m : ℕ) :
    MeasurePreserving (fun x : Fin (n+1) → Fin m → ℝ => (x 0,fun i j => x j.succ i))
      (sample (vector m) (n+1)) ((vector m).prod (sample (vector n) m)) := by
  have h := ((MeasurePreserving.id (vector m)).prod (transpose_sample n m)).comp
    (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => vector m) (0:Fin (n+1)))
  exact h

noncomputable def edge (n : ℕ) (T : ℝ) := {z : (Fin n → ℝ) × (Fin n → ℝ) | -T < ∑ i, z.1 i*z.2 i}
lemma measurable_edge (n : ℕ) (T : ℝ) : MeasurableSet (edge n T) :=
  measurableSet_lt measurable_const (Finset.measurable_fun_sum _ fun i _ => by fun_prop)

lemma planted (m n k : ℕ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ((G.real (Icc a (a+1)))^m * (G.real (Icc b (b+1)))^k) *
      (((vector n).prod (vector n)).real (edge n (a*b)))^(m*k) ≤ orthantProbability m (n+1) k := by
  let R := Set.univ.pi (fun _ : Fin m => Icc a (a+1))
  let C := Set.univ.pi (fun _ : Fin k => Icc b (b+1))
  let F := {z : (Fin m → Fin n → ℝ) × (Fin k → Fin n → ℝ) |
    ∀ i j, (z.1 i,z.2 j) ∈ edge n (a*b)}
  have hF : MeasurableSet F := by
    simp only [F,Set.ofPred_forall]
    exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => (measurable_edge _ _).preimage (by fun_prop)
  have hE : MeasurableSet ((R ×ˢ C) ×ˢ F) :=
    ((MeasurableSet.univ_pi fun _ => measurableSet_Icc).prod (MeasurableSet.univ_pi fun _ => measurableSet_Icc)).prod hF
  have hp := (shuffle (vector m) (sample (vector n) m) (vector k) (sample (vector n) k)).comp
    ((((split_samples n m).comp (cols_preserving m (n+1)))).prod
      ((split_samples n k).comp (rows_preserving (n+1) k)))

  have hres := complete (vector n) (vector n) m k (measurable_edge n (a*b))
  have hmul := mul_le_mul_of_nonneg_left hres
    (show 0 ≤ (G.real (Icc a (a+1)))^m*(G.real (Icc b (b+1)))^k from
      mul_nonneg (pow_nonneg measureReal_nonneg _) (pow_nonneg measureReal_nonneg _))
  have hR : (vector m).real R = (G.real (Icc a (a+1)))^m := by
    simp only [R,vector,measureReal_def,Measure.pi_pi,Finset.prod_const,Finset.card_univ,Fintype.card_fin,ENNReal.toReal_pow]
  have hC : (vector k).real C = (G.real (Icc b (b+1)))^k := by
    simp only [C,vector,measureReal_def,Measure.pi_pi,Finset.prod_const,Finset.card_univ,Fintype.card_fin,ENNReal.toReal_pow]
  apply hmul.trans
  rw [← hR,← hC,← measureReal_prod_prod,← measureReal_prod_prod]
  rw [← hp.map_eq,map_measureReal_apply hp.measurable hE]
  apply measureReal_mono _ (measure_ne_top _ _)
  intro z hz i j
  have hx : a ≤ z.1 (i,0) := (hz.1.1 i (Set.mem_univ _)).1
  have hy : b ≤ z.2 (0,j) := (hz.1.2 j (Set.mem_univ _)).1
  have hgood : -(a*b) < ∑ t : Fin n, z.1 (i,t.succ)*z.2 (t.succ,j) := hz.2 i j
  have hxy := mul_le_mul hx hy hb (ha.trans hx)
  rw [Fin.sum_univ_succ]
  linarith

end GaussianSharpPlant

namespace GaussianSharpEdge

open GaussianMatrixMeasure GaussianSharpPlant GaussianUpperProof.GaussianMetricBounds
  GaussianUpperProof.GaussianMatrixProbe GaussianUpperProof.GaussianUpperFinite

theorem probability (n : ℕ) {η : ℝ} (hη : 0 < η) :
    let N := (n:ℝ)+1
    1 - (Real.exp (-(η*Real.sqrt N)^2/(2*GaussianUpperProof.GaussianRotationBound.K^2)) + 1/Real.sqrt N) ≤
    ((vector n).prod (vector n)).real (edge n ((1+η)*Real.sqrt N*Real.sqrt (Real.log N))) := by
  let N := (n:ℝ)+1
  let L := (1+η)*Real.sqrt N
  let T := L*Real.sqrt (Real.log N)
  let A := {x : Fin n → ℝ | ‖toLp 2 x‖ < L}
  have hN : 0 < N := by dsimp [N]; positivity
  have hN1 : 1 ≤ N := by dsimp [N]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hL : 0 < L := by dsimp [L]; positivity
  have hA : MeasurableSet A := measurableSet_lt (by fun_prop) measurable_const
  have hroot : Real.sqrt (n:ℝ) ≤ Real.sqrt N := Real.sqrt_le_sqrt (by dsimp [N]; linarith)
  have htail : (vector n).real Aᶜ ≤ Real.exp (-(η*Real.sqrt N)^2/(2*GaussianUpperProof.GaussianRotationBound.K^2)) := by
    let B := {v : V n | Real.sqrt (n:ℝ) + η*Real.sqrt N ≤ ‖v‖}
    have hB : MeasurableSet B := measurableSet_le measurable_const (by fun_prop)
    have hs : Aᶜ ⊆ (toLp 2) ⁻¹' B := by
      intro x hx
      change ¬ ‖toLp 2 x‖ < L at hx
      change _ ≤ ‖toLp 2 x‖
      apply le_trans _ (le_of_not_gt hx)
      dsimp [L]; linarith
    apply (measureReal_mono hs (measure_ne_top _ _)).trans
    rw [← map_measureReal_apply (vector_preserving n).measurable hB,(vector_preserving n).map_eq]
    have h := norm_tail (E := V n) (mul_nonneg hη.le (Real.sqrt_nonneg N))
    simpa [B,V] using h
  have hf (x : Fin n → ℝ) (hx : x ∈ A) :
      (vector n).real (Prod.mk x ⁻¹' (edge n T)ᶜ) ≤ 1/Real.sqrt N := by
    let v : ℝ≥0 := ⟨L^2,sq_nonneg _⟩
    have hn : ∑ i, (-x i)^2 ≤ (v:ℝ) := by
      simp only [neg_sq]
      change ∑ i, (x i)^2 ≤ L^2
      have hh := pow_le_pow_left₀ (norm_nonneg _) (show ‖toLp 2 x‖ ≤ L from (show ‖toLp 2 x‖ < L from hx).le) 2
      simpa only [EuclideanSpace.real_norm_sq_eq] using hh
    have h := GaussianPlanting.linear_tail (fun i => -x i) v hn (u := T) (by dsimp [T]; positivity)
    have hs : Prod.mk x ⁻¹' (edge n T)ᶜ ⊆ {y | T ≤ ∑ i, -x i*y i} := by
      intro y hy
      change ¬ (-T < ∑ i, x i*y i) at hy
      change T ≤ ∑ i, -x i*y i
      simp only [neg_mul,Finset.sum_neg_distrib]
      linarith
    apply (measureReal_mono hs (measure_ne_top _ _)).trans (h.trans_eq ?_)
    have hT : -T^2/(2*(v:ℝ)) = -(Real.log N/2) := by
      change -(L*Real.sqrt (Real.log N))^2/(2*L^2) = _
      rw [mul_pow,Real.sq_sqrt (Real.log_nonneg hN1)]; field_simp
    rw [hT,Real.exp_neg,Real.sqrt_eq_rpow,Real.rpow_def_of_pos hN]
    congr 2 <;> ring
  have h := GaussianUpperProof.GaussianMatrixMeasure.product_upper (vector n) (vector n)
    (measurable_edge n T).compl hA (by positivity) hf
  rw [probReal_compl_eq_one_sub (measurable_edge n T)] at h
  change 1 - _ ≤ ((vector n).prod (vector n)).real (edge n T)
  linarith

/-- A non-asymptotic logarithmic probability estimate. The restriction on the middle
dimension ensures that both one-edge error probabilities are at most 1/sqrt(N). -/
lemma log_edge (n : ℕ) {η : ℝ} (hη : 0 < η) :
    let N := (n:ℝ)+1
    4 ≤ Real.sqrt N →
    Real.log N ≤ η^2*N/GaussianUpperProof.GaussianRotationBound.K^2 →
    0 < ((vector n).prod (vector n)).real (edge n ((1+η)*Real.sqrt N*Real.sqrt (Real.log N))) ∧
      -(4/Real.sqrt N) ≤ Real.log (((vector n).prod (vector n)).real
      (edge n ((1+η)*Real.sqrt N*Real.sqrt (Real.log N)))) := by
  dsimp only
  let N := (n:ℝ)+1
  let T := (1+η)*Real.sqrt N*Real.sqrt (Real.log N)
  let p := ((vector n).prod (vector n)).real (edge n T)
  have hN : 0 < N := by dsimp [N]; positivity
  intro hlarge hlog
  have hroot := Real.sqrt_pos.mpr hN
  have hpi : 0 < GaussianUpperProof.GaussianRotationBound.K := by dsimp [GaussianUpperProof.GaussianRotationBound.K]; positivity
  have he : Real.exp (-(η*Real.sqrt N)^2/(2*GaussianUpperProof.GaussianRotationBound.K^2)) ≤ 1/Real.sqrt N := by
    have heq : 1/Real.sqrt N = Real.exp (-(Real.log N/2)) := by
      rw [Real.sqrt_eq_rpow,Real.rpow_def_of_pos hN,Real.exp_neg]
      congr 2 <;> ring
    rw [heq]
    apply Real.exp_le_exp.mpr
    rw [mul_pow,Real.sq_sqrt hN.le]
    change Real.log N ≤ η^2*N/GaussianUpperProof.GaussianRotationBound.K^2 at hlog
    apply (div_le_iff₀ (by positivity)).mpr
    have h := (le_div_iff₀ (by positivity)).mp hlog
    nlinarith only [h]
  have H := probability n hη
  change 1 - (Real.exp (-(η*Real.sqrt N)^2/(2*GaussianUpperProof.GaussianRotationBound.K^2)) + 1/Real.sqrt N) ≤ p at H
  have hp : 1-2/Real.sqrt N ≤ p := by simp only [div_eq_mul_inv] at H he ⊢; linarith only [H,he]
  have hsmall : 2/Real.sqrt N ≤ 1/2 := (div_le_iff₀ hroot).2 (by change 4 ≤ Real.sqrt N at hlarge; linarith)
  have hp0 : 0 < p := by linarith
  have hlogp := Real.log_le_sub_one_of_pos (inv_pos.mpr hp0)
  rw [Real.log_inv] at hlogp
  have haux : p⁻¹-1 ≤ 4/Real.sqrt N := by
    rw [← one_div]
    apply sub_le_iff_le_add.mpr
    apply (div_le_iff₀ hp0).mpr
    have hh := mul_le_mul_of_nonneg_left hp (show 0 ≤ 4/Real.sqrt N + 1 by positivity)
    have hh' := mul_nonneg (sub_nonneg.mpr hsmall) (show 0 ≤ 4/Real.sqrt N by positivity)
    simp only [div_eq_mul_inv] at hh hh' ⊢
    nlinarith only [hh,hh']
  refine ⟨hp0,?_⟩
  change _ ≤ Real.log p
  linarith

end GaussianSharpEdge

namespace GaussianSharpCost

open GaussianMatrixMeasure GaussianSharpPlant GaussianSharpEdge

noncomputable abbrev c := (Real.sqrt (2*Real.pi))⁻¹
lemma cpos : 0 < c := by dsimp [c]; positivity
lemma scalar (a : ℝ) (ha : 0 ≤ a) :
    0 < G.real (Icc a (a+1)) ∧ Real.log c-(a+1)^2/2 ≤ Real.log (G.real (Icc a (a+1))) := by
  have h := GaussianPlanting.planted_scalar ha
  have hl := Real.log_le_log (mul_pos cpos (Real.exp_pos _)) h
  rw [Real.log_mul cpos.ne' (Real.exp_pos _).ne',Real.log_exp] at hl
  exact ⟨(mul_pos cpos (Real.exp_pos _)).trans_le h,by linarith⟩

lemma finite (m n k : ℕ) {a b η : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hη : 0 < η) :
    let N := (n:ℝ)+1
    a*b=(1+η)*Real.sqrt N*Real.sqrt (Real.log N) →
    4 ≤ Real.sqrt N →
    Real.log N ≤ η^2*N/GaussianUpperProof.GaussianRotationBound.K^2 →
    -Real.log (orthantProbability m (n+1) k) ≤
      (m:ℝ)*((a+1)^2/2-Real.log c)+(k:ℝ)*((b+1)^2/2-Real.log c)+4*(m:ℝ)*k/Real.sqrt N := by
  dsimp only
  let N := (n:ℝ)+1
  intro hab hlarge hlog
  obtain ⟨hpa,hla⟩ := scalar a ha
  obtain ⟨hpb,hlb⟩ := scalar b hb
  obtain ⟨hpe,hle⟩ := log_edge n hη hlarge hlog
  rw [← hab] at hpe hle
  let p := ((vector n).prod (vector n)).real (edge n (a*b))
  change 0 < p at hpe
  change -(4/Real.sqrt N) ≤ Real.log p at hle
  have hh := planted m n k ha hb
  change _ * p^(m*k) ≤ _ at hh
  have hl := Real.log_le_log (mul_pos (mul_pos (pow_pos hpa m) (pow_pos hpb k)) (pow_pos hpe (m*k))) hh
  rw [Real.log_mul (mul_pos (pow_pos hpa m) (pow_pos hpb k)).ne' (pow_pos hpe _).ne',
    Real.log_mul (pow_pos hpa m).ne' (pow_pos hpb k).ne',Real.log_pow,Real.log_pow,Real.log_pow,Nat.cast_mul] at hl
  change _ ≤ _ + 4*(m:ℝ)*k/Real.sqrt N
  have h₁ := mul_le_mul_of_nonneg_left hla (Nat.cast_nonneg (α := ℝ) m)
  have h₂ := mul_le_mul_of_nonneg_left hlb (Nat.cast_nonneg (α := ℝ) k)
  have h₃ := mul_le_mul_of_nonneg_left hle (mul_nonneg (Nat.cast_nonneg (α := ℝ) m) (Nat.cast_nonneg (α := ℝ) k))
  simp only [div_eq_mul_inv] at h₃ ⊢
  linarith only [hl,h₁,h₂,h₃]

noncomputable abbrev W (N : ℝ) := Real.sqrt (Real.sqrt N*Real.sqrt (Real.log N))
noncomputable abbrev leading (α β A B : ℝ) := A^2/(2*α)+B^2/(2*β)
noncomputable abbrev error (α β A B N : ℝ) :=
  (A/α+B/β)/W N + ((1/α+1/β)*(1/2-Real.log c))/(W N)^2 + 4/(α*β)/Real.sqrt (Real.log N)

lemma scaled (m n k : ℕ) {α β A B η : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hA : 0 < A) (hB : 0 < B) (hη : 0 < η) (hAB : A*B=1+η) :
    let N := (n:ℝ)+1
    α*(m:ℝ)≤N → β*(k:ℝ)≤N →
    4 ≤ Real.sqrt N → 0 < Real.log N →
    Real.log N ≤ η^2*N/GaussianUpperProof.GaussianRotationBound.K^2 →
    -Real.log (orthantProbability m (n+1) k) / (N*Real.sqrt N*Real.sqrt (Real.log N)) ≤
      leading α β A B + error α β A B N := by
  dsimp only
  let N := (n:ℝ)+1
  intro hm hk hlarge hlog0 hlog
  have hN : 0 < N := by dsimp [N]; positivity
  change 0 < Real.log N at hlog0
  have hw : 0 < W N := by unfold W; positivity
  have hw2 : (W N)^2 = Real.sqrt N*Real.sqrt (Real.log N) := Real.sq_sqrt (by positivity)
  have hmul : A*W N*(B*W N) = (1+η)*Real.sqrt N*Real.sqrt (Real.log N) := by
    calc
      _ = (A*B)*(W N)^2 := by ring
      _ = _ := by rw [hAB,hw2]; ring
  have h := finite m n k (mul_nonneg hA.le hw.le) (mul_nonneg hB.le hw.le) hη hmul hlarge hlog
  change -Real.log (orthantProbability m (n+1) k)/(N*Real.sqrt N*Real.sqrt (Real.log N)) ≤ leading α β A B + error α β A B N
  apply (div_le_iff₀ (by positivity)).mpr
  have hm' : (m:ℝ)≤N/α := (le_div_iff₀ hα).2 (by linarith [show α*(m:ℝ)≤N from hm])
  have hk' : (k:ℝ)≤N/β := (le_div_iff₀ hβ).2 (by linarith [show β*(k:ℝ)≤N from hk])
  have hc : c ≤ 1 := by
    dsimp [c]
    apply (inv_le_one₀ (Real.sqrt_pos.2 (by positivity))).2
    exact Real.one_le_sqrt.2 (by linarith [Real.pi_gt_three])
  have hlogc := Real.log_nonpos cpos.le hc
  have hCa : 0 ≤ (A*W N+1)^2/2-Real.log c := by nlinarith only [sq_nonneg (A*W N+1),hlogc]
  have hCb : 0 ≤ (B*W N+1)^2/2-Real.log c := by nlinarith only [sq_nonneg (B*W N+1),hlogc]
  have hmono : (m:ℝ)*((A*W N+1)^2/2-Real.log c)+(k:ℝ)*((B*W N+1)^2/2-Real.log c)+4*↑m*↑k/Real.sqrt N ≤
      (N/α)*((A*W N+1)^2/2-Real.log c)+(N/β)*((B*W N+1)^2/2-Real.log c)+4*(N/α)*(N/β)/Real.sqrt N := by gcongr
  apply (h.trans hmono).trans_eq
  unfold leading error
  rw [show N*Real.sqrt N*Real.sqrt (Real.log N) = N*(W N)^2 by rw [hw2]; ring]
  have hroot := Real.sqrt_pos.mpr hN
  have hrootL := Real.sqrt_pos.mpr hlog0
  have hunit : N/Real.sqrt N*(Real.sqrt (Real.log N)) = (W N)^2 := by
    rw [hw2,div_eq_iff hroot.ne' |>.2 (show N=Real.sqrt N*Real.sqrt N from (Real.mul_self_sqrt hN.le).symm)]
  have hab : N * Real.sqrt (Real.log N) = (W N)^2 * Real.sqrt N := by
    rw [hw2]; nlinarith only [congrArg (fun z : ℝ => z*Real.sqrt (Real.log N)) (Real.sq_sqrt hN.le)]
  field_simp
  linear_combination 8*hab

end GaussianSharpCost

namespace GaussianSharpLimit

open GaussianSharpCost

lemma error_zero (α β A B : ℝ) : Tendsto (fun N : ℝ => error α β A B N) atTop (𝓝 0) := by
  have hL := Real.tendsto_sqrt_atTop.comp Real.tendsto_log_atTop
  have hW : Tendsto W atTop atTop := by
    apply Real.tendsto_sqrt_atTop.comp
    exact Real.tendsto_sqrt_atTop.atTop_mul_atTop₀ hL
  have hW2 := hW.atTop_mul_atTop₀ hW
  have H₁ := (tendsto_const_nhds (x := A/α+B/β)).div_atTop hW
  have H₂ := (tendsto_const_nhds (x := (1/α+1/β)*(1/2-Real.log c))).div_atTop hW2
  have H₃ := (tendsto_const_nhds (x := 4/(α*β))).div_atTop hL
  simpa only [error,sq,Function.comp_apply,Pi.mul_apply,add_zero] using (H₁.add H₂).add H₃

lemma optimized {α β η : ℝ} (hα : 0 < α) (hβ : 0 < β) (hη : 0 < η) :
    ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ A*B=1+η ∧ leading α β A B=(1+η)/Real.sqrt (α*β) := by
  let z := Real.sqrt (α*β)
  have hz : 0 < z := Real.sqrt_pos.mpr (mul_pos hα hβ)
  have hz2 : z^2=α*β := Real.sq_sqrt (mul_nonneg hα.le hβ.le)
  let A := Real.sqrt ((1+η)*α/z)
  let B := Real.sqrt ((1+η)*β/z)
  have hA : 0 < A := by dsimp [A]; positivity
  have hB : 0 < B := by dsimp [B]; positivity
  have ha : A^2 = (1+η)*α/z := Real.sq_sqrt (by positivity)
  have hb : B^2 = (1+η)*β/z := Real.sq_sqrt (by positivity)
  refine ⟨A,B,hA,hB,?_,?_⟩
  · apply (sq_eq_sq₀ (mul_nonneg hA.le hB.le) (by positivity)).mp
    rw [mul_pow,ha,hb]
    field_simp
    nlinarith only [hz2]
  · change A^2/(2*α)+B^2/(2*β) = (1+η)/z
    rw [ha,hb]; field_simp; ring

/-- A uniform upper bound for the cost when the two outer dimensions lie below the stated lines. -/
theorem upper_box (α β : ℝ) (hα : 0 < α) (hβ : 0 < β) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ m k : ℕ, α*(m:ℝ)≤n → β*(k:ℝ)≤n →
      -Real.log (orthantProbability m n k) /
        ((n:ℝ)*Real.sqrt n*Real.sqrt (Real.log n)) ≤ (1+ε)/Real.sqrt (α*β) := by
  let η := ε/2
  have hη : 0 < η := by dsimp [η]; positivity
  obtain ⟨A,B,hA,hB,hAB,hop⟩ := optimized hα hβ hη
  let p := GaussianUpperProof.GaussianRotationBound.K
  have hp : 0 < p := by dsimp [p,GaussianUpperProof.GaussianRotationBound.K]; positivity
  have hn := tendsto_natCast_atTop_atTop (R := ℝ)
  have hrel : ∀ᶠ N : ℝ in atTop, Real.log N ≤ η^2*N/p^2 := by
    filter_upwards [(isLittleO_log_rpow_rpow_atTop (1:ℝ) (by norm_num : (0:ℝ)<1)).def (show 0 < η^2/p^2 by positivity),
      eventually_ge_atTop (1:ℝ)] with N hh hN
    simp only [Real.rpow_one,Real.norm_eq_abs,abs_of_nonneg (Real.log_nonneg hN),
      abs_of_nonneg (by linarith : 0 ≤ N)] at hh
    apply hh.trans_eq
    ring
  have he := (error_zero α β A B).eventually_le_const (show 0 < η/Real.sqrt (α*β) by positivity)
  filter_upwards [hn.eventually hrel,hn.eventually he,(Real.tendsto_sqrt_atTop.comp hn).eventually_ge_atTop 4,
    (Real.tendsto_log_atTop.comp hn).eventually_gt_atTop 0,eventually_gt_atTop (0:ℕ)] with n htail herr hlarge hlog hn0
  intro m k hm hk
  cases n with
  | zero => omega
  | succ n =>
    simp only [Function.comp_apply,Nat.cast_succ] at *
    have h := scaled m n k hα hβ hA hB hη hAB hm hk hlarge hlog htail
    apply h.trans
    rw [hop]
    have hbnd := add_le_add (le_rfl : (1+η)/Real.sqrt (α*β) ≤ _) herr
    apply hbnd.trans_eq
    dsimp [η]
    ring

end GaussianSharpLimit


open MeasureTheory ProbabilityTheory Set WithLp
open scoped RealInnerProductSpace NNReal ENNReal

namespace GaussianChiSquare

lemma scalar {u : ℝ} (hu : 0 < u) :
    ∫ x : ℝ, Real.exp ((1-u)*x^2/2) ∂gaussianReal 0 1 = (Real.sqrt u)⁻¹ := by
  rw [integral_gaussianReal_eq_integral_smul (by norm_num : (1:ℝ≥0) ≠ 0)]
  have hp (x : ℝ) : gaussianPDFReal 0 1 x • Real.exp ((1-u)*x^2/2) =
      (Real.sqrt (2*Real.pi))⁻¹ * Real.exp (-(u/2)*x^2) := by
    simp only [gaussianPDFReal,smul_eq_mul,NNReal.coe_one,mul_one,sub_zero,mul_assoc,← Real.exp_add]
    congr 2; ring
  simp_rw [hp]
  rw [integral_const_mul,integral_gaussian]
  have hπ : 0 < 2*Real.pi := by positivity
  have he : Real.pi/(u/2)=(2*Real.pi)/u := by field_simp
  rw [he,Real.sqrt_div hπ.le]
  field_simp

lemma mgf {ι : Type*} [Fintype ι] {u : ℝ} (hu : 0 < u) :
    ∫ x : EuclideanSpace ℝ ι, Real.exp ((1-u)*‖x‖^2/2) ∂stdGaussian (EuclideanSpace ℝ ι) =
      ((Real.sqrt u)⁻¹)^(Fintype.card ι) := by
  rw [← map_pi_eq_stdGaussian,integral_map (by fun_prop) (by fun_prop)]
  have h (a : ι → ℝ) : Real.exp ((1-u)*‖toLp 2 a‖^2/2) = ∏ i, Real.exp ((1-u)*(a i)^2/2) := by
    rw [← Real.exp_sum,EuclideanSpace.real_norm_sq_eq,← Finset.sum_div,← Finset.mul_sum]
  simp_rw [h]
  rw [integral_fintype_prod_eq_pow (fun x : ℝ => Real.exp ((1-u)*x^2/2)),scalar hu]

theorem upper {ι : Type*} [Fintype ι] {u : ℝ} (hu : 0 < u) (hu1 : u < 1) (s : ℝ) :
    (stdGaussian (EuclideanSpace ℝ ι)).real {x | s ≤ ‖x‖^2} ≤
      Real.exp (-(1-u)*s/2-(Fintype.card ι:ℝ)*Real.log u/2) := by
  let E := EuclideanSpace ℝ ι
  let μ := stdGaussian E
  let w := fun x : E => Real.exp ((1-u)*‖x‖^2/2)
  have hi : Integrable w μ := Integrable.of_integral_ne_zero (by
    change (∫ x : EuclideanSpace ℝ ι, _ ∂stdGaussian (EuclideanSpace ℝ ι)) ≠ 0
    rw [mgf hu]; positivity)
  have h := mul_meas_ge_le_integral_of_nonneg (ae_of_all μ fun x => (Real.exp_pos ((1-u)*‖x‖^2/2)).le) hi (Real.exp ((1-u)*s/2))
  have he : {x : E | Real.exp ((1-u)*s/2) ≤ w x} = {x | s ≤ ‖x‖^2} := by
    ext x; change Real.exp _ ≤ Real.exp _ ↔ _
    rw [Real.exp_le_exp,div_le_div_iff_of_pos_right (by norm_num : (0:ℝ)<2),mul_le_mul_iff_right₀ (sub_pos.mpr hu1)]
    rfl
  change Real.exp ((1-u)*s/2) * μ.real {x | Real.exp ((1-u)*s/2) ≤ w x} ≤ _ at h
  rw [he,mgf hu] at h
  apply le_of_mul_le_mul_left (a := Real.exp ((1-u)*s/2)) _ (Real.exp_pos _)
  apply h.trans_eq
  have hr : (Real.sqrt u)⁻¹ = Real.exp (-(Real.log u/2)) := by
    rw [Real.sqrt_eq_rpow,Real.rpow_def_of_pos hu,Real.exp_neg]; congr 2; ring
  rw [hr,← Real.exp_nat_mul,← Real.exp_add]
  congr 1; ring

theorem general {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {u : ℝ} (hu : 0 < u) (hu1 : u < 1) (s : ℝ) :
    (stdGaussian E).real {x | s ≤ ‖x‖^2} ≤
      Real.exp (-(1-u)*s/2-(Module.finrank ℝ E:ℝ)*Real.log u/2) := by
  let b := stdOrthonormalBasis ℝ E
  let V := EuclideanSpace ℝ (Fin (Module.finrank ℝ E))
  let S := {x : V | s ≤ ‖x‖^2}
  have hS : MeasurableSet S := measurableSet_le measurable_const (by fun_prop)
  have hm : MeasurePreserving b.repr (stdGaussian E) (stdGaussian V) := ⟨b.repr.continuous.measurable,stdGaussian_map _⟩
  have he : b.repr ⁻¹' S = {x : E | s ≤ ‖x‖^2} := by
    ext x; change s ≤ ‖b.repr x‖^2 ↔ _; rw [b.repr.norm_map]; rfl
  rw [← he,← map_measureReal_apply hm.measurable hS,hm.map_eq]
  simpa [S,V] using upper (ι := Fin (Module.finrank ℝ E)) hu hu1 s

end GaussianChiSquare

namespace GaussianFrameLaw

open GaussianUpperProof.GaussianMatrixProbe GaussianUpperProof.GaussianRowSplit
open scoped RealInnerProductSpace

noncomputable def project {m n r : ℕ} (v : Fin r → V n) (X : Flat m n) : Flat m r :=
  toLp 2 fun p => op X (v p.2) p.1

noncomputable def liftRow {m n r : ℕ} (v : Fin r → V n) (U : Flat m r) (i : Fin m) : V n :=
  ∑ j, U (i,j) • v j
noncomputable def lift {m n r : ℕ} (v : Fin r → V n) (U : Flat m r) : Flat m n :=
  toLp 2 fun p => liftRow v U p.1 p.2

lemma inner_rows {m n : ℕ} (X Z : Flat m n) : ⟪X,Z⟫ = ∑ i, ⟪row X i,row Z i⟫ := by
  simp [row,PiLp.inner_apply,Fintype.sum_prod_type]

lemma adjoint {m n r : ℕ} (v : Fin r → V n) (X : Flat m n) (U : Flat m r) :
    ⟪project v X,U⟫ = ⟪X,lift v U⟫ := by
  rw [inner_rows,inner_rows]
  apply Finset.sum_congr rfl
  intro i _
  have hrow : row (lift v U) i = liftRow v U i := by ext j; rfl
  have hl : ⟪row (project v X) i,row U i⟫ = ∑ j, U (i,j)*(op X (v j) i) := by
    simp [row,project,PiLp.inner_apply,Real.inner_apply,mul_comm]
  rw [hl,hrow,liftRow,inner_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [real_inner_smul_right]
  congr 1
  change op X (v j) i = rowL X i (v j)
  exact (apply_row X i (v j)).symm

lemma lift_norm {m n r : ℕ} (v : Fin r → V n) (hv : Orthonormal ℝ v) (U : Flat m r) :
    ‖lift v U‖=‖U‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← real_inner_self_eq_norm_sq,inner_rows,EuclideanSpace.real_norm_sq_eq,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  have hr : row (lift v U) i = liftRow v U i := by ext j; rfl
  rw [hr,liftRow,hv.inner_sum]
  simp [sq]

lemma continuous_project {m n r : ℕ} (v : Fin r → V n) : Continuous (project (m := m) v) := by
  apply (PiLp.continuous_toLp 2 (fun _ : Fin m × Fin r => ℝ)).comp
  apply continuous_pi
  intro i
  exact (by fun_prop : Continuous (fun z : V m => z i.1)).comp (op_cont.clm_apply (continuous_const (y := v i.2)))

lemma law {m n r : ℕ} (v : Fin r → V n) (hv : Orthonormal ℝ v) :
    MeasurePreserving (project (m := m) v) (stdGaussian (Flat m n)) (stdGaussian (Flat m r)) := by
  refine ⟨(continuous_project v).measurable,?_⟩
  apply Measure.ext_of_charFun
  funext U
  have h : charFun ((stdGaussian (Flat m n)).map (project v)) U = charFun (stdGaussian (Flat m n)) (lift v U) := by
    simp only [charFun_apply]
    rw [integral_map (continuous_project v).aemeasurable (by fun_prop)]
    simp only [adjoint]
  rw [h,charFun_stdGaussian,charFun_stdGaussian,lift_norm v hv]

lemma proj_sq {m n r : ℕ} (v : Fin r → V n) (X : Flat m n) :
    ‖project v X‖^2 = ∑ j, ‖op X (v j)‖^2 := by
  simp only [EuclideanSpace.real_norm_sq_eq,project,Fintype.sum_prod_type]
  exact Finset.sum_comm

lemma energy_tail {m n r : ℕ} (v : Fin r → V n) (hv : Orthonormal ℝ v)
    {u : ℝ} (hu : 0 < u) (hu1 : u < 1) (s : ℝ) :
    (stdGaussian (Flat m n)).real {X | s ≤ ∑ j, ‖op X (v j)‖^2} ≤
      Real.exp (-(1-u)*s/2-((m:ℝ)*r)*Real.log u/2) := by
  let B := {Z : Flat m r | s ≤ ‖Z‖^2}
  have hB : MeasurableSet B := measurableSet_le measurable_const (by fun_prop)
  have he : {X : Flat m n | s ≤ ∑ j, ‖op X (v j)‖^2} = project v ⁻¹' B := by
    ext X; change s ≤ _ ↔ s ≤ ‖project v X‖^2; rw [proj_sq]
  have hp := law (m := m) v hv
  rw [he,← map_measureReal_apply hp.measurable hB,hp.map_eq]
  simpa [B,GaussianUpperProof.GaussianMatrixProbe.Flat,Fintype.card_prod] using
    GaussianChiSquare.upper (ι := Fin m × Fin r) hu hu1 s

end GaussianFrameLaw

namespace GaussianFrameNet

open GaussianUpperProof.GaussianMatrixProbe
open scoped RealInnerProductSpace

abbrev Frame (n r : ℕ) := {v : Fin r → V n // Orthonormal ℝ v}
abbrev Grid (n r L : ℕ) := Fin r × Fin n → Fin (2*L+1)

lemma coord_abs {n r : ℕ} (v : Frame n r) (j : Fin r) (i : Fin n) : |v.1 j i| ≤ 1 := by
  have h := PiLp.norm_apply_le (v.1 j) i
  simpa [Real.norm_eq_abs,v.2.1 j] using h

noncomputable def code {n r : ℕ} (L : ℕ) (v : Frame n r) : Grid n r L := fun p =>
  ⟨⌊(v.1 p.1 p.2+1)*(L:ℝ)⌋₊,by
    have hmax := (abs_le.mp (coord_abs v p.1 p.2)).2
    have h : (v.1 p.1 p.2+1)*(L:ℝ) ≤ ((2*L:ℕ):ℝ) := by
      push_cast
      nlinarith only [mul_le_mul_of_nonneg_right hmax (Nat.cast_nonneg (α := ℝ) L)]
    exact Nat.lt_succ_of_le (Nat.floor_le_of_le h)⟩

lemma distance {n r L : ℕ} (hL : 0 < L) (v w : Frame n r) (hc : code L v = code L w) :
    ∑ j, ‖v.1 j-w.1 j‖^2 ≤ ((r:ℝ)*n)/(L:ℝ)^2 := by
  have hL' : 0 < (L:ℝ) := by exact_mod_cast hL
  have point (j : Fin r) (i : Fin n) : |v.1 j i-w.1 j i| ≤ 1/(L:ℝ) := by
    have eq := congrArg Fin.val (congrFun hc (j,i))
    change ⌊(v.1 j i+1)*(L:ℝ)⌋₊ = ⌊(w.1 j i+1)*(L:ℝ)⌋₊ at eq
    have comp (u : Frame n r) : 0 ≤ (u.1 j i+1)*(L:ℝ) := mul_nonneg
      (by linarith [(abs_le.mp (coord_abs u j i)).1]) hL'.le
    have v₁ := Nat.floor_le (comp v)
    have v₂ := Nat.lt_floor_add_one ((v.1 j i+1)*(L:ℝ))
    have w₁ := Nat.floor_le (comp w)
    have w₂ := Nat.lt_floor_add_one ((w.1 j i+1)*(L:ℝ))
    rw [eq] at v₁ v₂
    rw [le_div_iff₀ hL',← abs_of_pos hL',← abs_mul,abs_le]
    constructor <;> nlinarith only [v₁,v₂,w₁,w₂]
  simp only [EuclideanSpace.real_norm_sq_eq]
  calc
    _ ≤ ∑ j : Fin r, ∑ i : Fin n, (1/(L:ℝ))^2 := by
      apply Finset.sum_le_sum
      intro j _
      apply Finset.sum_le_sum
      intro i _
      simpa using pow_le_pow_left₀ (abs_nonneg _) (point j i) 2
    _ = _ := by simp; ring

lemma net (n r L : ℕ) (hL : 0 < L) :
    ∃ T : Finset (Fin r → V n), T.card ≤ (2*L+1)^(r*n) ∧
      (∀ w ∈ T, Orthonormal ℝ w) ∧ ∀ v : Fin r → V n, Orthonormal ℝ v →
      ∃ w ∈ T, ∑ j, ‖v j-w j‖^2 ≤ ((r:ℝ)*n)/(L:ℝ)^2 := by
  classical
  let C := Set.range (code (n := n) (r := r) L)
  let pick (c : C) : Frame n r := c.2.choose
  have hc (c : C) : code L (pick c) = c.1 := c.2.choose_spec
  let T := Finset.univ.image (fun c : C => (pick c).1)
  refine ⟨T,?_,?_,?_⟩
  · apply Finset.card_image_le.trans
    rw [Finset.card_univ]
    have h := Fintype.card_le_of_injective (Subtype.val : C → Grid n r L) Subtype.val_injective
    simpa [Grid,Fintype.card_fun,Fintype.card_prod] using h
  · intro w hw
    obtain ⟨c,_,rfl⟩ := Finset.mem_image.mp hw
    exact (pick c).2
  · intro v hv
    let u : Frame n r := ⟨v,hv⟩
    let c : C := ⟨code L u,⟨u,rfl⟩⟩
    exact ⟨(pick c).1,Finset.mem_image.mpr ⟨c,Finset.mem_univ _,rfl⟩,distance hL u (pick c) (hc c).symm⟩

end GaussianFrameNet

open scoped RealInnerProductSpace
namespace GaussianSharpGreedy

open GaussianUpperProof.GaussianMatrixProbe GaussianUpperProof.GaussianRowSplit

lemma high_frame {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (X : E →L[ℝ] F) (τ : ℝ) :
    ∃ (r : ℕ) (v : Fin r → E), Orthonormal ℝ v ∧ (∀ j, τ < ‖X (v j)‖) ∧
      ∀ x : E, (∀ j, ⟪v j,x⟫=0) → ‖X x‖ ≤ τ*‖x‖ := by
  classical
  let P := fun r : ℕ => ∃ v : Fin r → E, Orthonormal ℝ v ∧ ∀ j, τ < ‖X (v j)‖
  let T := (Finset.range (Module.finrank ℝ E + 1)).filter P
  have hsize {r : ℕ} (h : P r) : r ≤ Module.finrank ℝ E := by
    obtain ⟨v,hv,_⟩ := h
    simpa using hv.linearIndependent.fintype_card_le_finrank
  have hmem {r : ℕ} (h : P r) : r ∈ T :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have := hsize h; omega),h⟩
  have h0 : 0 ∈ T := hmem ⟨Fin.elim0,by constructor <;> intro i <;> exact Fin.elim0 i,fun j => Fin.elim0 j⟩
  let r := T.max' ⟨0,h0⟩
  have hrT : r ∈ T := T.max'_mem _
  obtain ⟨v,hv,hbig⟩ := (Finset.mem_filter.mp hrT).2
  refine ⟨r,v,hv,hbig,?_⟩
  intro x horth
  by_contra! hx
  have hx0 : x ≠ 0 := by intro hz; simp [hz] at hx
  have hn := norm_pos_iff.mpr hx0
  let u := ‖x‖⁻¹ • x
  have hu : ‖u‖ = 1 := by simp [u,norm_smul,Real.norm_eq_abs,abs_of_pos hn,hn.ne']
  have hvu : Orthonormal ℝ (Fin.cons u v) := GaussianUpperProof.GaussianGreedySubspace.extend hv hu (fun j => by simp [u,inner_smul_right,horth j])
  have hXu : τ < ‖X u‖ := by
    rw [show X u = ‖x‖⁻¹ • X x by simp [u],norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos hn,← div_eq_inv_mul]
    exact (lt_div_iff₀ hn).mpr hx
  have hnext : P (r+1) := ⟨Fin.cons u v,hvu,fun j => Fin.cases (by simpa using hXu) (fun i => by simpa using hbig i) j⟩
  have hle : r+1 ≤ r := T.le_max' (r+1) (hmem hnext)
  omega

lemma frame_space {m n r : ℕ} (X : Flat m n) (v : Fin r → V n) (hv : Orthonormal ℝ v) {τ : ℝ}
    (hl : ∀ x : V n, (∀ j, ⟪v j,x⟫=0) → ‖op X x‖ ≤ τ*‖x‖) :
    ∃ H : Submodule ℝ (V n), Module.finrank ℝ H = r ∧
      (∑ i, ‖(rowL X i).comp H.subtypeL‖^2) = (∑ j, ‖op X (v j)‖^2) ∧
      ∀ x : Hᗮ, ‖op X (x : V n)‖ ≤ τ*‖x‖ := by
  classical
  let H := Submodule.span ℝ ((Finset.univ.image v : Finset (V n)) : Set (V n))
  let b : OrthonormalBasis (↥(Finset.univ : Finset (Fin r))) ℝ H := OrthonormalBasis.span hv Finset.univ
  have hdim : Module.finrank ℝ H = r := by simpa using Module.finrank_eq_card_basis b.toBasis
  refine ⟨H,hdim,?_,?_⟩
  · have hrow (i : Fin m) : ‖(rowL X i).comp H.subtypeL‖^2 = ∑ j, (op X (v j) i)^2 := by
      rw [b.norm_dual]
      have hc (j : ↥(Finset.univ : Finset (Fin r))) : ((b j : H) : V n) = v j :=
        OrthonormalBasis.span_apply hv Finset.univ j
      simp only [ContinuousLinearMap.comp_apply,Submodule.subtypeL_apply,hc,apply_row]
      simp
    simp_rw [hrow]
    rw [Finset.sum_comm]
    simp only [EuclideanSpace.real_norm_sq_eq]
  · intro x
    apply hl
    intro j
    apply (H.mem_orthogonal _).mp x.2
    exact Submodule.subset_span (by simp)

end GaussianSharpGreedy

namespace GaussianSpectralEvent

open GaussianUpperProof.GaussianMatrixProbe GaussianUpperProof.GaussianRowSplit
  GaussianFrameNet GaussianFrameLaw GaussianSharpGreedy
open scoped RealInnerProductSpace

noncomputable def nets (n r L : ℕ) (hL : 0 < L) := (net n r L hL).choose
lemma nets_spec (n r L : ℕ) (hL : 0 < L) :
    (nets n r L hL).card ≤ (2*L+1)^(r*n) ∧
    (∀ w ∈ nets n r L hL, Orthonormal ℝ w) ∧ ∀ v : Fin r → V n, Orthonormal ℝ v →
    ∃ w ∈ nets n r L hL, ∑ j, ‖v j-w j‖^2 ≤ ((r:ℝ)*n)/(L:ℝ)^2 :=
  (net n r L hL).choose_spec

noncomputable def bad (m n L : ℕ) (hL : 0 < L) (τ z : ℝ) : Set (Flat m n) :=
  ⋃ r : Fin (n+1), ⋃ w : ↥(nets n r L hL),
    {X | max z ((r:ℝ)*τ^2/2) ≤ ‖project w.1 X‖^2}

lemma measurable_bad (m n L : ℕ) (hL : 0 < L) (τ z : ℝ) : MeasurableSet (bad m n L hL τ z) :=
  MeasurableSet.iUnion fun r => MeasurableSet.iUnion fun w =>
    measurableSet_le measurable_const ((continuous_project w.1).norm.pow 2).measurable

lemma monotone_bad (m n L : ℕ) (hL : 0 < L) (τ : ℝ) {a b : ℝ} (h : a ≤ b) :
    bad m n L hL τ b ⊆ bad m n L hL τ a := by
  intro X hX
  simp only [bad,Set.mem_iUnion,Set.mem_setOf_eq] at hX ⊢
  obtain ⟨r,w,hw⟩ := hX
  exact ⟨r,w,(max_le_max h le_rfl).trans hw⟩

lemma project_error {m n r : ℕ} (X : Flat m n) (v w : Fin r → V n) :
    ‖project v X-project w X‖^2 ≤ ‖op X‖^2 * ∑ j, ‖v j-w j‖^2 := by
  have he : project v X-project w X = project (fun j => v j-w j) X := by
    ext i
    simp [project]
  rw [he,proj_sq,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  simpa [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) ((op X).le_opNorm (v j-w j)) 2

lemma op_bound {m n : ℕ} (X : Flat m n) (H : Submodule ℝ (V n)) {A τ : ℝ} (hτ : 0 ≤ τ)
    (hh : (∑ i, ‖(rowL X i).comp H.subtypeL‖^2)=A)
    (hl : ∀ x : Hᗮ, ‖op X (x:V n)‖ ≤ τ*‖x‖) : ‖op X‖ ≤ Real.sqrt A + τ := by
  have hA : 0 ≤ A := hh ▸ Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hhigh (z : H) : ‖op X (z:V n)‖ ≤ Real.sqrt A*‖z‖ := by
    apply le_of_sq_le_sq _ (by positivity)
    have h := energy_bound (fun i => (rowL X i).comp H.subtypeL) z
    rw [hh] at h
    simpa only [mul_pow,Real.sq_sqrt hA,EuclideanSpace.real_norm_sq_eq,
      ContinuousLinearMap.comp_apply,Submodule.subtypeL_apply,apply_row] using h
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro z
  let u := H.orthogonalProjectionOnto z
  let y := Hᗮ.orthogonalProjectionOnto z
  have he : (u:V n)+(y:V n)=z := H.starProjection_add_starProjection_orthogonal z
  calc
    ‖op X z‖ = ‖op X (u:V n)+op X (y:V n)‖ := by rw [← map_add,he]
    _ ≤ _ := norm_add_le _ _
    _ ≤ Real.sqrt A*‖u‖+τ*‖y‖ := add_le_add (hhigh u) (hl y)
    _ ≤ Real.sqrt A*‖z‖+τ*‖z‖ := add_le_add
      (mul_le_mul_of_nonneg_left (H.norm_orthogonalProjectionOnto_apply_le z) (Real.sqrt_nonneg _))
      (mul_le_mul_of_nonneg_left (Hᗮ.norm_orthogonalProjectionOnto_apply_le z) hτ)
    _ = _ := by ring

/-- A finite union of Gaussian frame energy events controls both the dimension and
the exact high-subspace Frobenius energy. The complement has small operator norm. -/
lemma good_space {m n L : ℕ} (hL : 0 < L) {τ z e : ℝ} (hτ : 0 < τ) (hz : 0 ≤ z)
    (he : 0 ≤ e) (he' : e ≤ 1/4) (hmesh : 2*(n:ℝ)/(L:ℝ) ≤ e)
    (X : Flat m n) (hX : X ∉ bad m n L hL τ z) :
    ∃ H : Submodule ℝ (V n), (∑ i, ‖(rowL X i).comp H.subtypeL‖^2) ≤ z/(1-e)^2 ∧
      (Module.finrank ℝ H:ℝ)*τ^2 ≤ z/(1-e)^2 ∧ ∀ x : Hᗮ, ‖op X (x:V n)‖ ≤ τ*‖x‖ := by
  classical
  have hL' : 0 < (L:ℝ) := by exact_mod_cast hL
  have he0 : 0 < 1-e := by linarith
  obtain ⟨r,v,hv,hbig,hlo⟩ := high_frame (op X) τ
  obtain ⟨H,hd,henergy,hlow⟩ := frame_space X v hv hlo
  let A := ‖project v X‖^2
  have hh : (∑ i, ‖(rowL X i).comp H.subtypeL‖^2) = A := henergy.trans (proj_sq v X).symm
  have hrA : (r:ℝ)*τ^2 ≤ A := by
    have h := Finset.sum_le_sum (s := Finset.univ) fun (j : Fin r) _ => pow_le_pow_left₀ hτ.le (hbig j).le 2
    simpa [A,proj_sq] using h
  suffices hb : A ≤ z/(1-e)^2 by exact ⟨H,hh.le.trans hb,hd ▸ hrA.trans hb,hlow⟩
  by_cases hr : r=0
  · haveI : IsEmpty (Fin r) := by rw [hr]; infer_instance
    simpa [A,proj_sq] using div_nonneg hz (sq_nonneg (1-e))
  have hr1 : (1:ℝ) ≤ r := by exact_mod_cast (show 1 ≤ r by omega)
  have hτA : τ ≤ ‖project v X‖ := by
    apply le_of_sq_le_sq _ (norm_nonneg _)
    exact (le_mul_of_one_le_left (sq_nonneg τ) hr1).trans hrA
  have hop : ‖op X‖ ≤ 2*‖project v X‖ := by
    have h := op_bound X H hτ.le hh hlow
    rw [show Real.sqrt A=‖project v X‖ from Real.sqrt_sq (norm_nonneg _)] at h; linarith
  obtain ⟨w,hw,hm⟩ := (nets_spec n r L hL).2.2 v hv
  have hrn : r ≤ n := by simpa [V] using hv.linearIndependent.fintype_card_le_finrank
  have hm' : ∑ j, ‖v j-w j‖^2 ≤ ((n:ℝ)/L)^2 := by
    apply hm.trans
    rw [div_pow,sq (n:ℝ)]
    gcongr
  have herr : ‖project v X-project w X‖ ≤ ‖op X‖*((n:ℝ)/L) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow]
    exact (project_error X v w).trans (mul_le_mul_of_nonneg_left hm' (sq_nonneg _))
  have herr' : ‖project v X-project w X‖ ≤ ‖project v X‖*e := by
    apply herr.trans
    calc
      _ ≤ (2*‖project v X‖)*((n:ℝ)/L) := by gcongr
      _ = ‖project v X‖*(2*(n:ℝ)/L) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hmesh (norm_nonneg _)
  have hnear : (1-e)*‖project v X‖ ≤ ‖project w X‖ := by linarith [norm_sub_norm_le (project v X) (project w X)]
  have hnear' : (1-e)^2*A ≤ ‖project w X‖^2 := by
    simpa [A,mul_pow] using pow_le_pow_left₀ (mul_nonneg he0.le (norm_nonneg _)) hnear 2
  have hhalf : (r:ℝ)*τ^2/2 ≤ ‖project w X‖^2 := by
    have hside : (1/2:ℝ) ≤ (1-e)^2 := by nlinarith [sq_nonneg e]
    have h1 := mul_le_mul_of_nonneg_right hside (show 0 ≤ A from sq_nonneg _)
    linarith
  apply (le_div_iff₀ (by positivity)).mpr
  by_contra! h
  apply hX
  simp only [bad,Set.mem_iUnion,Set.mem_setOf_eq]
  refine ⟨⟨r,by omega⟩,⟨w,hw⟩,max_le ?_ hhalf⟩
  linarith

end GaussianSpectralEvent

namespace GaussianSpectralEvent

open GaussianUpperProof.GaussianMatrixProbe GaussianFrameNet GaussianFrameLaw

/-- The size of the grid for rank r is exponential in nr log L. The rank component
of the threshold pays this entropy cost simultaneously for every possible rank. -/
lemma tail {m n L : ℕ} (hL : 0 < L) {τ z u gain : ℝ}
    (hu : 0 < u) (hu1 : u < 1) (hl0 : 0 ≤ gain) (hl : gain ≤ 1-u)
    (hbudget : (n:ℝ)*Real.log (2*(L:ℝ)+1) - (m:ℝ)*Real.log u/2 ≤ (1-u-gain)*τ^2/4) :
    (stdGaussian (Flat m n)).real (bad m n L hL τ z) ≤ ((n:ℝ)+1)*Real.exp (-gain*z/2) := by
  classical
  let μ := stdGaussian (Flat m n)
  let E := fun (r : Fin (n+1)) (w : ↥(nets n r L hL)) =>
    {X : Flat m n | max z ((r:ℝ)*τ^2/2) ≤ ‖project w.1 X‖^2}
  have hR (r : Fin (n+1)) : μ.real (⋃ w, E r w) ≤ Real.exp (-gain*z/2) := by
    let Q := max z ((r:ℝ)*τ^2/2)
    let e := -(1-u)*Q/2-((m:ℝ)*r)*Real.log u/2
    have he (w : ↥(nets n r L hL)) : μ.real (E r w) ≤ Real.exp e := by
      have h := energy_tail (m := m) w.1 ((nets_spec n r L hL).2.1 _ w.2) hu hu1 Q
      simpa [E,μ,e,Q,proj_sq] using h
    have hsum := Finset.sum_le_sum (s := Finset.univ) fun w _ => he w
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_coe,nsmul_eq_mul] at hsum
    apply (measureReal_iUnion_fintype_le (μ := μ) (E r)).trans (hsum.trans ?_)
    have hcard : ((nets n r L hL).card:ℝ) ≤ (2*(L:ℝ)+1)^((r:ℕ)*n) := by exact_mod_cast (nets_spec n r L hL).1
    apply (mul_le_mul_of_nonneg_right hcard (Real.exp_pos e).le).trans
    rw [← Real.exp_log (show 0 < 2*(L:ℝ)+1 by positivity),← Real.exp_nat_mul,← Real.exp_add]
    apply Real.exp_le_exp.mpr
    push_cast
    have hb := mul_le_mul_of_nonneg_left hbudget (Nat.cast_nonneg (α := ℝ) (r:ℕ))
    have ha := mul_le_mul_of_nonneg_left (le_max_left z ((r:ℝ)*τ^2/2)) hl0
    have hc := mul_le_mul_of_nonneg_left (le_max_right z ((r:ℝ)*τ^2/2)) (sub_nonneg.mpr hl)
    change gain*z ≤ gain*Q at ha
    change (1-u-gain)*((r:ℝ)*τ^2/2) ≤ (1-u-gain)*Q at hc
    dsimp only [e]
    linarith only [hb,ha,hc]
  have ha := Finset.sum_le_sum (s := Finset.univ) fun r _ => hR r
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,Nat.cast_add_one,nsmul_eq_mul] at ha
  exact (measureReal_iUnion_fintype_le (μ := μ) (fun r => ⋃ w, E r w)).trans ha

end GaussianSpectralEvent

namespace GaussianChiSquare

lemma lower {ι : Type*} [Fintype ι] {u : ℝ} (hu : 1 < u) (s : ℝ) :
    (stdGaussian (EuclideanSpace ℝ ι)).real {x | ‖x‖^2 ≤ s} ≤
      Real.exp (-(1-u)*s/2-(Fintype.card ι:ℝ)*Real.log u/2) := by
  let E := EuclideanSpace ℝ ι
  let μ := stdGaussian E
  let w := fun x : E => Real.exp ((1-u)*‖x‖^2/2)
  have hu0 : 0 < u := by linarith
  have hi : Integrable w μ := Integrable.of_integral_ne_zero (by
    change (∫ x : EuclideanSpace ℝ ι, _ ∂stdGaussian (EuclideanSpace ℝ ι)) ≠ 0
    rw [mgf hu0]; positivity)
  have h := mul_meas_ge_le_integral_of_nonneg (ae_of_all μ fun x => (Real.exp_pos ((1-u)*‖x‖^2/2)).le) hi (Real.exp ((1-u)*s/2))
  have he : {x : E | Real.exp ((1-u)*s/2) ≤ w x} = {x | ‖x‖^2 ≤ s} := by
    ext x; change Real.exp _ ≤ Real.exp _ ↔ _
    rw [Real.exp_le_exp,div_le_div_iff_of_pos_right (by norm_num : (0:ℝ)<2),
      show 1-u = -(u-1) by ring,neg_mul,neg_mul,neg_le_neg_iff,mul_le_mul_iff_right₀ (sub_pos.mpr hu)]
    rfl
  change Real.exp ((1-u)*s/2) * μ.real {x | Real.exp ((1-u)*s/2) ≤ w x} ≤ _ at h
  rw [he,mgf hu0] at h
  apply le_of_mul_le_mul_left (a := Real.exp ((1-u)*s/2)) _ (Real.exp_pos _)
  apply h.trans_eq
  have hr : (Real.sqrt u)⁻¹ = Real.exp (-(Real.log u/2)) := by
    rw [Real.sqrt_eq_rpow,Real.rpow_def_of_pos hu0,Real.exp_neg]; congr 2; ring
  rw [hr,← Real.exp_nat_mul,← Real.exp_add]
  congr 1; ring

end GaussianChiSquare

namespace GaussianShortRows

open GaussianUpperProof.GaussianMatrixProbe GaussianUpperProof.GaussianRowSplit
  GaussianUpperProof.GaussianUpperFinite GaussianMatrixMeasure GaussianBipartite

lemma row_law (m n : ℕ) : MeasurePreserving (fun X : Flat m n => row X)
    (stdGaussian (Flat m n)) (sample (stdGaussian (V n)) m) := by
  have h := (measurePreserving_pi (fun _ : Fin m => vector n) (fun _ => stdGaussian (V n))
    (fun _ => vector_preserving n)).comp (rows_preserving m n)
  have hm : Measurable (fun X : Flat m n => row X) := by
    apply measurable_pi_iff.mpr
    intro i; unfold row; fun_prop
  refine ⟨hm,?_⟩
  rw [← (preserving m n).map_eq,Measure.map_map hm (preserving m n).measurable]
  exact h.map_eq

noncomputable def short (m n : ℕ) (θ q : ℝ) : Set (Flat m n) :=
  ⋃ I : Finset (Fin m), {X | θ*(m:ℝ) ≤ I.card ∧ ∀ i ∈ I, ‖row X i‖^2 ≤ q}

lemma measurable_short (m n : ℕ) (θ q : ℝ) : MeasurableSet (short m n θ q) := by
  apply MeasurableSet.iUnion
  intro I
  by_cases h : θ*(m:ℝ) ≤ I.card
  · simp only [h,true_and,Set.ofPred_forall]
    exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ => measurableSet_le (by unfold row; fun_prop) measurable_const
  · simp [h]

lemma bound {m n : ℕ} {θ q d : ℝ} (hd : 0 ≤ d)
    (hp : (stdGaussian (V n)).real {x | ‖x‖^2 ≤ q} ≤ Real.exp (-d)) :
    (stdGaussian (Flat m n)).real (short m n θ q) ≤ (2:ℝ)^m * Real.exp (-d*(θ*m)) := by
  classical
  let B := {x : V n | ‖x‖^2 ≤ q}
  have hB : MeasurableSet B := measurableSet_le (by fun_prop) measurable_const
  let E := fun I : Finset (Fin m) => {X : Flat m n | θ*(m:ℝ) ≤ I.card ∧ ∀ i ∈ I, row X i ∈ B}
  have hI (I : Finset (Fin m)) : (stdGaussian (Flat m n)).real (E I) ≤ Real.exp (-d*(θ*m)) := by
    by_cases hi : θ*(m:ℝ) ≤ I.card
    · let T := Set.univ.pi (fun i => if i ∈ I then B else Set.univ)
      have hT : MeasurableSet T := MeasurableSet.univ_pi fun i => by split <;> simp_all only [MeasurableSet.univ]
      have he : E I = (fun X : Flat m n => row X) ⁻¹' T := by
        ext X; simp [E,T,hi]
      rw [he,← map_measureReal_apply (row_law m n).measurable hT,(row_law m n).map_eq]
      have hprod : (sample (stdGaussian (V n)) m).real T = ((stdGaussian (V n)).real B)^I.card := by
        simp only [T,sample,measureReal_def,Measure.pi_pi]
        simp [apply_ite,Finset.prod_ite]
      rw [hprod]
      apply (pow_le_pow_left₀ measureReal_nonneg hp _).trans
      rw [← Real.exp_nat_mul]
      exact Real.exp_le_exp.mpr (by nlinarith only [mul_le_mul_of_nonneg_left hi hd])
    · have he : E I = ∅ := by ext X; simp [E,hi]
      simp [he,(Real.exp_pos _).le]
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun I _ => hI I
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_finset,Fintype.card_fin,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat] at hsum
  exact (measureReal_iUnion_fintype_le (fun I => E I)).trans hsum

noncomputable abbrev cost (θ : ℝ) := -(θ+Real.log (1-θ))/2
lemma cost_pos {θ : ℝ} (h0 : 0 < θ) (h1 : θ < 1) : 0 < cost θ := by
  have h := Real.log_lt_sub_one_of_pos (sub_pos.mpr h1) (by linarith : 1-θ ≠ 1)
  dsimp [cost]; linarith

theorem short_tail (m n : ℕ) {θ γ : ℝ} (h0 : 0 < θ) (h1 : θ < 1) :
    (stdGaussian (Flat m n)).real (short m n γ ((1-θ)*n)) ≤
      (2:ℝ)^m * Real.exp (-(cost θ*(n:ℝ))*(γ*m)) := by
  apply bound (mul_nonneg (cost_pos h0 h1).le (Nat.cast_nonneg n))
  have h := GaussianChiSquare.lower (ι := Fin n) (one_lt_inv₀ (sub_pos.mpr h1) |>.2 (by linarith : 1-θ < 1)) ((1-θ)*n)
  simp only [Fintype.card_fin,Real.log_inv] at h
  apply h.trans_eq
  congr 1
  dsimp [cost]
  field_simp [(sub_pos.mpr h1).ne']
  ring

end GaussianShortRows

namespace GaussianSharpRows

open GaussianUpperProof.GaussianMatrixProbe GaussianUpperProof.GaussianRowSplit GaussianShortRows

lemma count {m : ℕ} (I : Finset (Fin m)) (f : Fin m → ℝ) {s M : ℝ} (hs : 0 < s)
    (hn : ∀ i, 0 ≤ f i) (hI : ∀ i ∈ I, s ≤ f i) (ht : ∑ i, f i ≤ M*s) : (I.card:ℝ) ≤ M := by
  apply le_of_mul_le_mul_right (a := s) _ hs
  have h := Finset.sum_le_sum (s := I) fun i hi => hI i hi
  simp only [Finset.sum_const,nsmul_eq_mul] at h
  exact h.trans ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => hn i)).trans ht)

lemma remaining {m n : ℕ} (X : Flat m n) (H : Submodule ℝ (V n)) (b : Fin m → ℝ)
    {q θ σ T : ℝ} (hθ : 0 ≤ θ) (hσ : 0 < σ) (hT : 0 < T) (hgap : σ^2 < q)
    (hshort : X ∉ short m n θ q)
    (hh : ∑ i, ‖(rowL X i).comp H.subtypeL‖^2 ≤ (θ*m)*(q-σ^2))
    (hb : ∑ i, (b i)^2 ≤ ((1-4*θ)*m)*T^2) :
    ∃ I : Finset (Fin m), θ*m ≤ I.card ∧ (∀ i ∈ I, σ ≤ ‖(rowL X i).comp Hᗮ.subtypeL‖) ∧
      (∀ i ∈ I, b i ≤ T) := by
  classical
  let F := Finset.univ.filter fun i => ‖row X i‖^2 ≤ q
  let J := Finset.univ.filter fun i => q-σ^2 < ‖(rowL X i).comp H.subtypeL‖^2
  let B := Finset.univ.filter fun i => T < b i
  let I := Finset.univ \ (F ∪ J ∪ B)
  have hF : (F.card:ℝ) < θ*m := by
    by_contra! h
    apply hshort
    simp only [short,Set.mem_iUnion,Set.mem_ofPred_eq]
    exact ⟨F,h,fun i hi => (Finset.mem_filter.mp hi).2⟩
  have hJ : (J.card:ℝ) ≤ θ*m := count J _ (sub_pos.mpr hgap) (fun _ => sq_nonneg _)
    (fun i hi => ((Finset.mem_filter.mp hi).2).le) hh
  have hB : (B.card:ℝ) ≤ (1-4*θ)*m := count B (fun i => (b i)^2) (sq_pos_of_pos hT) (fun _ => sq_nonneg _)
    (fun i hi => pow_le_pow_left₀ hT.le (show T < b i from (Finset.mem_filter.mp hi).2).le 2) hb
  have hcard : m ≤ I.card+F.card+J.card+B.card := by
    have h := Finset.card_le_card (s := Finset.univ) (t := I ∪ (F ∪ J ∪ B)) (by intro i _; simp [I])
    simp only [Finset.card_univ,Fintype.card_fin] at h
    have h1 := Finset.card_union_le I (F ∪ J ∪ B)
    have h2 := Finset.card_union_le (F ∪ J) B
    have h3 := Finset.card_union_le F J
    omega
  have hm' : (m:ℝ) ≤ I.card+F.card+J.card+B.card := by exact_mod_cast hcard
  refine ⟨I,by nlinarith only [hm',hF,hJ,hB,mul_nonneg hθ (Nat.cast_nonneg (α := ℝ) m)],?_,?_⟩
  · intro i hi
    have hz := (Finset.mem_sdiff.mp hi).2
    have hf : i ∉ F := fun h => hz (Finset.mem_union_left _ (Finset.mem_union_left _ h))
    have hj : i ∉ J := fun h => hz (Finset.mem_union_left _ (Finset.mem_union_right _ h))
    have hf' : q < ‖row X i‖^2 := by simpa [F] using hf
    have hj' : ‖(rowL X i).comp H.subtypeL‖^2 ≤ q-σ^2 := by simpa [J] using hj
    have hsplit := GaussianUpperProof.GaussianOrthogonal.split_dual_energy H (rowL X i)
    rw [rowL,innerSL_apply_norm] at hsplit
    apply le_of_sq_le_sq _ (norm_nonneg ((rowL X i).comp Hᗮ.subtypeL))
    change σ^2 ≤ ‖(innerSL ℝ (row X i)).comp Hᗮ.subtypeL‖^2
    change ‖(innerSL ℝ (row X i)).comp H.subtypeL‖^2 ≤ q-σ^2 at hj'
    linarith
  · intro i hi
    have hz := (Finset.mem_sdiff.mp hi).2
    have hb' : i ∉ B := fun h => hz (Finset.mem_union_right _ h)
    simpa [B] using hb'

end GaussianSharpRows

namespace GaussianSharpLoss

open GaussianUpperProof.GaussianConcentration GaussianUpperProof.GaussianRotationBound
  GaussianUpperProof.GaussianMatrixProbe GaussianUpperProof.GaussianColumn

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E]

noncomputable def parts {m : ℕ} (a : Fin m → E →L[ℝ] ℝ) (b : Fin m → ℝ) (x : E) : V m :=
  toLp 2 fun i => max 0 (-b i-a i x)
noncomputable def loss {m : ℕ} (a : Fin m → E →L[ℝ] ℝ) (b : Fin m → ℝ) (x : E) := ‖parts a b x‖

lemma lipschitz {m : ℕ} (a : Fin m → E →L[ℝ] ℝ) (b : Fin m → ℝ) {s : ℝ≥0}
    (hs : ∀ x, ∑ i, (a i x)^2 ≤ (s:ℝ)^2*‖x‖^2) : LipschitzWith s (loss a b) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have hpoint (i : Fin m) : |max 0 (-b i-a i x)-max 0 (-b i-a i y)| ≤ |a i (x-y)| := by
    rw [map_sub]
    rcases le_total 0 (-b i-a i x) with hx | hx <;> rcases le_total 0 (-b i-a i y) with hy | hy
    all_goals simp only [max_eq_left,max_eq_right,hx,hy,abs_le] <;> constructor <;>
      linarith [le_abs_self (a i x-a i y),neg_le_abs (a i x-a i y)]
  apply (dist_norm_norm_le (parts a b x) (parts a b y)).trans
  simp only [dist_eq_norm]
  apply le_of_sq_le_sq _ (by positivity)
  rw [EuclideanSpace.real_norm_sq_eq,mul_pow]
  apply le_trans _ (hs (x-y))
  apply Finset.sum_le_sum
  intro i _
  simpa [parts] using pow_le_pow_left₀ (abs_nonneg _) (hpoint i) 2

lemma scalar_sq (a : E →L[ℝ] ℝ) (b : ℝ) :
    Integrable (fun x => (max 0 (-b-a x))^2) (stdGaussian E) := by
  have ha := (IsGaussian.memLp_dual (stdGaussian E) a 2 (by simp)).integrable_sq
  have hdom : Integrable (fun x => 2*b^2 + 2*(a x)^2) (stdGaussian E) :=
    (integrable_const _).add (ha.const_mul 2)
  apply hdom.mono' (by fun_prop)
  apply ae_of_all
  intro x
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  rcases le_total 0 (-b-a x) with h|h
  · rw [max_eq_right h]; nlinarith only [sq_nonneg (b-a x)]
  · rw [max_eq_left h]; nlinarith only [sq_nonneg b,sq_nonneg (a x)]

lemma scalar_lower (a : E →L[ℝ] ℝ) {b σ D : ℝ} (hσ : 0 < σ)
    (ha : σ ≤ ‖a‖) (hD : 0 ≤ D) (hb : b ≤ D*σ) :
    σ^2*(gaussianReal 0 1).real (Icc (D+1) (D+2)) ≤
      ∫ x, (max 0 (-b-a x))^2 ∂stdGaussian E := by
  let g := fun t : ℝ => (max 0 (-b-t))^2
  have hg : Continuous g := by dsimp [g]; fun_prop
  have hmap := IsGaussian.map_eq_gaussianReal (μ := stdGaussian E) a
  rw [integral_strongDual_stdGaussian,variance_dual_stdGaussian] at hmap
  have hscale := gaussianReal_map_const_mul (μ := 0) (v := 1) (-‖a‖)
  have heq : (gaussianReal 0 1).map (fun x : ℝ => -‖a‖*x) = (stdGaussian E).map a := by
    rw [hmap,hscale,mul_zero,mul_one]
    congr 1; apply NNReal.eq; simp
  have hchange : (∫ x, g (a x) ∂stdGaussian E) = ∫ z, g (-‖a‖*z) ∂gaussianReal 0 1 := by
    rw [← integral_map a.continuous.aemeasurable hg.aestronglyMeasurable,← heq]
    exact integral_map (by fun_prop) hg.aestronglyMeasurable
  have hi : Integrable (fun z : ℝ => g (-‖a‖*z)) (gaussianReal 0 1) := by
    apply (integrable_map_measure hg.aestronglyMeasurable (by fun_prop :
      AEMeasurable (fun z : ℝ => -‖a‖*z) (gaussianReal 0 1))).mp
    rw [heq,integrable_map_measure hg.aestronglyMeasurable a.continuous.aemeasurable]
    exact scalar_sq a b
  change _ ≤ ∫ x, g (a x) ∂stdGaussian E
  rw [hchange]
  let I := Icc (D+1) (D+2)
  calc
    _ = ∫ _ in I, σ^2 ∂gaussianReal 0 1 := by rw [setIntegral_const,smul_eq_mul,mul_comm]
    _ ≤ ∫ z in I, g (-‖a‖*z) ∂gaussianReal 0 1 := by
      apply setIntegral_mono_on (integrable_const _) hi.integrableOn measurableSet_Icc
      intro z hz
      apply pow_le_pow_left₀ hσ.le _ 2
      apply le_trans _ (le_max_right _ _)
      have hz1 : D+1 ≤ z := hz.1
      nlinarith [mul_nonneg (sub_nonneg.mpr ha) (by linarith : 0 ≤ z),mul_nonneg hσ.le (sub_nonneg.mpr hz1)]
    _ ≤ _ := setIntegral_le_integral hi (ae_of_all _ fun _ => sq_nonneg _)

lemma second_moment {m : ℕ} (a : Fin m → E →L[ℝ] ℝ) (b : Fin m → ℝ)
    (I : Finset (Fin m)) {σ D : ℝ} (hσ : 0 < σ) (hD : 0 ≤ D)
    (ha : ∀ i ∈ I, σ ≤ ‖a i‖) (hb : ∀ i ∈ I, b i ≤ D*σ) :
    (I.card:ℝ)*σ^2*(gaussianReal 0 1).real (Icc (D+1) (D+2)) ≤
      ∫ x, (loss a b x)^2 ∂stdGaussian E := by
  simp only [loss,EuclideanSpace.real_norm_sq_eq,parts]
  rw [integral_finsetSum _ (fun i _ => scalar_sq (a i) (b i))]
  have h := Finset.sum_le_sum (s := I) fun i hi => scalar_lower (a i) hσ (ha i hi) hD (hb i hi)
  simp only [Finset.sum_const,nsmul_eq_mul] at h
  rw [mul_assoc]
  apply h.trans
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => integral_nonneg fun _ => sq_nonneg _)

/-- The centered sub-Gaussian MGF bounds the second moment at the single tilt 1/v. -/
lemma second_centered {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {f : Ω → ℝ} {c : ℝ≥0} (hf : HasSubgaussianMGF f c μ) {v : ℝ} (hv : 0 < v) (hc : (c:ℝ)=v^2) :
    (∫ x, (f x)^2 ∂μ) ≤ 4*Real.exp (1/2)*v^2 := by
  let t := v⁻¹
  have hp (x : Ω) : (f x)^2 ≤ 2*v^2*(Real.exp (t*f x)+Real.exp ((-t)*f x)) := by
    have he : ∀ z : ℝ, z^2 ≤ 2*(Real.exp z+Real.exp (-z)) := by
      intro z
      rcases le_total 0 z with hz|hz
      · nlinarith only [Real.quadratic_le_exp_of_nonneg hz,Real.exp_pos (-z),hz]
      · nlinarith only [Real.quadratic_le_exp_of_nonneg (neg_nonneg.mpr hz),Real.exp_pos z,hz]
    have h := mul_le_mul_of_nonneg_left (he (t*f x)) (sq_nonneg v)
    rw [show -(t*f x) = (-t)*f x by ring] at h
    change v^2*(v⁻¹*f x)^2 ≤ _ at h
    rw [mul_pow,← mul_assoc,← mul_pow,mul_inv_cancel₀ hv.ne',one_pow,one_mul] at h
    linarith
  have hi : Integrable (fun x => 2*v^2*(Real.exp (t*f x)+Real.exp ((-t)*f x))) μ :=
    ((hf.integrable_exp_mul t).add (hf.integrable_exp_mul (-t))).const_mul (2*v^2)
  have hif : Integrable (fun x => (f x)^2) μ := hi.mono' (hf.aestronglyMeasurable.pow 2)
    (ae_of_all _ fun x => by rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg (f x))]; exact hp x)
  have h := integral_mono hif hi hp
  rw [integral_const_mul,integral_add (hf.integrable_exp_mul t) (hf.integrable_exp_mul (-t))] at h
  have hplus := hf.mgf_le t
  have hminus := hf.mgf_le (-t)
  have hscale : (c:ℝ)*t^2/2=1/2 := by rw [hc]; dsimp [t]; field_simp
  rw [hscale] at hplus
  rw [neg_sq,hscale] at hminus
  apply h.trans
  change 2*v^2*(mgf f μ t + mgf f μ (-t)) ≤ _
  nlinarith only [mul_le_mul_of_nonneg_left (add_le_add hplus hminus) (show 0 ≤ 2*v^2 by positivity)]

end GaussianSharpLoss

namespace GaussianSharpLoss

open GaussianUpperProof.GaussianConcentration GaussianUpperProof.GaussianRotationBound
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E]

/-- The lower tail of a Lipschitz nonnegative function in terms of its second raw moment.
Here the additive constant is universal, even for very small zero-set probabilities. -/
lemma zero_probability {f : E → ℝ} {L : ℝ≥0} (hL : 0 < (L:ℝ)) (hf : LipschitzWith L f)
    (hn : ∀ x, 0 ≤ f x) (hi : Integrable (fun x => (f x)^2) (stdGaussian E))
    {Q : ℝ} (hQ : Q ≤ ∫ x, (f x)^2 ∂stdGaussian E) :
    (stdGaussian E).real {x | f x=0} ≤ Real.exp (2*Real.exp (1/2) - Q/(2*((L:ℝ)*K)^2)) := by
  let μ := stdGaussian E
  let M := ∫ x, f x ∂μ
  let v := (L:ℝ)*K
  have hK : 0 < K := by dsimp [K]; positivity
  have hv : 0 < v := mul_pos hL hK
  have hM : 0 ≤ M := integral_nonneg hn
  have hmgf := centered_bound hf
  have hproxy : ((L^2*(Real.toNNReal K)^2 : ℝ≥0):ℝ)=v^2 := by
    push_cast
    rw [Real.coe_toNNReal K hK.le]; dsimp [v]; ring
  have hvar := second_centered hmgf hv hproxy
  have hmem := (memLp_two_iff_integrable_sq hf.continuous.aestronglyMeasurable).2 hi
  have hident := variance_eq_sub hmem
  rw [variance_eq_integral hf.continuous.aemeasurable] at hident
  change (∫ x, (f x-M)^2 ∂μ) = (∫ x, (f x)^2 ∂μ)-M^2 at hident
  change (∫ x, (f x-M)^2 ∂μ) ≤ _ at hvar
  have htail := hmgf.neg.measure_ge_le hM
  rw [hproxy] at htail
  have hsub : {x | f x=0} ⊆ {x | M ≤ -(f x-M)} := by
    intro x hx; change M ≤ -(f x-M); rw [show f x=0 from hx]; linarith
  apply (measureReal_mono hsub (measure_ne_top _ _)).trans (htail.trans ?_)
  apply Real.exp_le_exp.mpr
  change -M^2/(2*v^2) ≤ 2*Real.exp (1/2)-Q/(2*v^2)
  rw [le_sub_iff_add_le,← add_div]
  apply (div_le_iff₀ (by positivity)).mpr
  change Q ≤ ∫ x, (f x)^2 ∂μ at hQ
  linarith only [hQ,hident,hvar]

theorem column {m : ℕ} (a : Fin m → E →L[ℝ] ℝ) (b : Fin m → ℝ) (I : Finset (Fin m))
    {s : ℝ≥0} (hs0 : 0 < (s:ℝ)) (hs : ∀ x, ∑ i, (a i x)^2 ≤ (s:ℝ)^2*‖x‖^2)
    {σ D : ℝ} (hσ : 0 < σ) (hD : 0 ≤ D)
    (ha : ∀ i ∈ I, σ ≤ ‖a i‖) (hb : ∀ i ∈ I, b i ≤ D*σ) :
    (stdGaussian E).real {x | ∀ i, 0 < b i+a i x} ≤
      Real.exp (2*Real.exp (1/2) - (I.card:ℝ)*σ^2*(gaussianReal 0 1).real (Icc (D+1) (D+2))/(2*((s:ℝ)*K)^2)) := by
  have hi : Integrable (fun x => (loss a b x)^2) (stdGaussian E) := by
    simp only [loss,EuclideanSpace.real_norm_sq_eq,parts]
    exact integrable_finsetSum _ fun i _ => scalar_sq (a i) (b i)
  have h := zero_probability hs0 (lipschitz a b hs) (fun _ => norm_nonneg _) hi (second_moment a b I hσ hD ha hb)
  apply le_trans (measureReal_mono ?_ (measure_ne_top _ _)) h
  intro x hx
  change ‖parts a b x‖=0
  apply norm_eq_zero.mpr
  ext i
  exact max_eq_left (by linarith [hx i])

end GaussianSharpLoss

namespace GaussianSharpConditional

open GaussianUpperProof.GaussianMatrixProbe GaussianUpperProof.GaussianRowSplit
  GaussianUpperProof.GaussianRotationBound GaussianUpperProof.GaussianUpperColumn
  GaussianSpectralEvent GaussianShortRows GaussianSharpRows

theorem balanced_column {m n : ℕ} (X : Flat m n) (H : Submodule ℝ (V n))
    {τ A q θ σ D t u : ℝ} (hτ : 0 < τ) (hA : 0 ≤ A) (hθ : 0 ≤ θ)
    (hσ : 0 < σ) (hD : 0 < D) (ht : 0 ≤ t) (hu : 0 < u) (hu1 : u < 1)
    (hspace : (∑ i, ‖(rowL X i).comp H.subtypeL‖^2) ≤ A)
    (hr : (Module.finrank ℝ H:ℝ)*τ^2 ≤ A)
    (hlow : ∀ x : Hᗮ, ‖op X (x:V n)‖ ≤ τ*‖x‖)
    (hshort : X ∉ short m n θ q) (hgap : σ^2 < q)
    (hrows : A ≤ (θ*m)*(q-σ^2)) (hshift : A*t ≤ ((1-4*θ)*m)*(D*σ)^2) :
    (stdGaussian (V n)).real {x | ∀ i, 0 < op X x i} ≤
      Real.exp (-(1-u)*t/2 - (A/τ^2)*Real.log u/2) +
      Real.exp (2*Real.exp (1/2) - (θ*m)*σ^2*mass D/(2*(τ*K)^2)) := by
  classical
  let a := fun i => (rowL X i).comp Hᗮ.subtypeL
  let b := fun (z : H) i => (rowL X i).comp H.subtypeL z
  let F := {x : V n | ∀ i, 0 < op X x i}
  have hF : MeasurableSet F := by
    simp only [F,Set.ofPred_forall]
    exact MeasurableSet.iInter fun i => measurableSet_lt measurable_const (by fun_prop)
  have hp := GaussianUpperProof.GaussianOrthogonal.add_law H
  let E := (fun z : H × Hᗮ => (z.1:V n)+(z.2:V n)) ⁻¹' F
  have hE : MeasurableSet E := hF.preimage hp.measurable
  let U := {z : H | ‖z‖^2 < t}
  have hU : MeasurableSet U := measurableSet_lt (by fun_prop) measurable_const
  have htail : (stdGaussian H).real Uᶜ ≤ Real.exp (-(1-u)*t/2-(A/τ^2)*Real.log u/2) := by
    have heq : Uᶜ={z : H | t ≤ ‖z‖^2} := by ext z; simp [U]
    rw [heq]
    apply (GaussianChiSquare.general hu hu1 t).trans
    apply Real.exp_le_exp.mpr
    have hL := Real.log_nonpos hu.le hu1.le
    have hh := mul_le_mul_of_nonpos_right ((le_div_iff₀ (by positivity)).2 hr) hL
    linarith
  have hsum (x : Hᗮ) : ∑ i, (a i x)^2 ≤ τ^2 * ‖x‖^2 := by
    simp only [a,ContinuousLinearMap.comp_apply,Submodule.subtypeL_apply,apply_row]
    rw [← EuclideanSpace.real_norm_sq_eq,← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hlow x) 2
  have hf (z : H) (hz : z ∈ U) : (stdGaussian Hᗮ).real (Prod.mk z ⁻¹' E) ≤
      Real.exp (2*Real.exp (1/2) - (θ*m)*σ^2*mass D/(2*(τ*K)^2)) := by
    have hb : ∑ i, (b z i)^2 ≤ ((1-4*θ)*m)*(D*σ)^2 :=
      (energy_bound (fun i => (rowL X i).comp H.subtypeL) z).trans
        ((mul_le_mul hspace (show ‖z‖^2 < t from hz).le (sq_nonneg _) hA).trans hshift)
    obtain ⟨I,hI,hvar,hbnd⟩ := remaining X H (b z) hθ hσ (mul_pos hD hσ) hgap hshort (hspace.trans hrows) hb
    let s : ℝ≥0 := ⟨τ,hτ.le⟩
    have h := GaussianSharpLoss.column a (b z) I (s := s) hτ hsum hσ hD.le hvar hbnd
    have hsub : Prod.mk z ⁻¹' E ⊆ {y | ∀ i, 0 < b z i+a i y} := by
      intro y hy i
      have h : 0 < op X ((z:V n)+(y:V n)) i := hy i
      simpa [a,b,apply_row] using h
    apply (measureReal_mono hsub (measure_ne_top _ _)).trans (h.trans ?_)
    apply Real.exp_le_exp.mpr
    change _ - (I.card:ℝ)*σ^2*mass D/(2*(τ*K)^2) ≤ _
    have hmass : 0 ≤ mass D := measureReal_nonneg
    gcongr
  have h := GaussianUpperProof.GaussianMatrixMeasure.product_upper (stdGaussian H) (stdGaussian Hᗮ)
    hE hU (Real.exp_pos _).le hf
  rw [← map_measureReal_apply hp.measurable hF,hp.map_eq] at h
  exact h.trans (add_le_add htail le_rfl)

end GaussianSharpConditional

namespace GaussianSharpIntegral

open GaussianBipartite GaussianMatrixMeasure GaussianUpperProof.GaussianMatrixProbe
  GaussianUpperProof.GaussianUpperFinite

noncomputable def col {m n : ℕ} (X : Flat m n) :=
  (stdGaussian (V n)).real {z | ∀ i, 0 < op X z i}

lemma measurable_col (m n : ℕ) : Measurable (col : Flat m n → ℝ) := by
  let E := {w : Flat m n × V n | ∀ i, 0 < op w.1 w.2 i}
  have h : MeasurableSet E := by
    simp only [E,Set.ofPred_forall]
    apply MeasurableSet.iInter; intro i
    apply measurableSet_lt measurable_const
    exact ((by fun_prop : Continuous (fun z : V m => z i)).comp
      ((op_cont.comp continuous_fst).clm_apply continuous_snd)).measurable
  exact (measurable_measure_prodMk_left (ν := stdGaussian (V n)) h).ennreal_toReal

lemma ortho_integral (m n k : ℕ) :
    orthantProbability m n k = ∫ X : Flat m n, (col X)^k ∂stdGaussian (Flat m n) := by
  let E := {Z : ((Fin m × Fin n → ℝ) × (Fin n × Fin k → ℝ)) |
    ∀ (i : Fin m) (j : Fin k), 0 < ∑ t : Fin n, Z.1 (i,t)*Z.2 (t,j)}
  have hE : MeasurableSet E := by
    simp only [E,Set.ofPred_forall]
    exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => measurableSet_lt
      measurable_const (Finset.measurable_fun_sum _ (fun t _ => by fun_prop))
  have hf (X : Fin m × Fin n → ℝ) : (matrixLaw n k).real (Prod.mk X ⁻¹' E) = (col (toLp 2 X))^k := by
    let B := {z : V n | ∀ i, 0 < op (toLp 2 X) z i}
    have hB : MeasurableSet B := by
      simp only [B,Set.ofPred_forall]
      exact MeasurableSet.iInter fun i => measurableSet_lt measurable_const (by fun_prop)
    let T := (toLp 2) ⁻¹' B
    have hT : MeasurableSet T := hB.preimage (vector_preserving n).measurable
    have heq : Prod.mk X ⁻¹' E = {Y | ∀ j : Fin k, (fun t => Y (t,j)) ∈ T} := by
      ext Y; exact ⟨fun h j i => h i j,fun h i j => h j i⟩
    rw [heq,all_cols hT]
    congr 1
    change (vector n).real ((toLp 2) ⁻¹' B) = _
    rw [← map_measureReal_apply (vector_preserving n).measurable hB,(vector_preserving n).map_eq]
    rfl
  change ((matrixLaw m n).prod (matrixLaw n k)).real E = _
  rw [real_fiber _ _ hE]
  simp_rw [hf]
  rw [← (preserving m n).map_eq,integral_map (preserving m n).measurable.aemeasurable ((measurable_col m n).pow_const k).aestronglyMeasurable]

/-- Charge the first available good band when the bad-matrix event has failed. -/
lemma layer_sum {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (f : Ω → ℝ) (hf : Measurable f) (hf0 : ∀ x, 0 ≤ f x) (hf1 : ∀ x, f x ≤ 1)
    (S : Set Ω) (hs : MeasurableSet S) (T : ℕ → Set Ω) (hT : ∀ j, MeasurableSet (T j))
    (q : ℕ → ℝ) (hq : ∀ j, 0 ≤ q j) (M : ℕ) (hMpos : 0 < M)
    (hbin : ∀ j < M, ∀ x, x ∉ S → x ∉ T (j+1) → f x ≤ q j) :
    (∫ x, f x ∂μ) ≤ μ.real S + μ.real (T M) +
      ∑ j ∈ Finset.range M, q j*(if j=0 then 1 else μ.real (T j)) := by
  classical
  let B := fun j => if j=0 then (Set.univ : Set Ω) else T j
  have hB (j : ℕ) : MeasurableSet (B j) := by dsimp [B]; split <;> simp [hT]
  let G := fun x : Ω => S.indicator (fun _ => (1:ℝ)) x + (T M).indicator (fun _ => (1:ℝ)) x +
    ∑ j ∈ Finset.range M, (B j).indicator (fun _ => q j) x
  have pos (x : Ω) (j : ℕ) : 0 ≤ (B j).indicator (fun _ => q j) x := Set.indicator_nonneg (fun _ _ => hq j) x
  have hs0 (x : Ω) : 0 ≤ S.indicator (fun _ => (1:ℝ)) x := Set.indicator_nonneg (fun _ _ => zero_le_one) x
  have ht0 (x : Ω) : 0 ≤ (T M).indicator (fun _ => (1:ℝ)) x := Set.indicator_nonneg (fun _ _ => zero_le_one) x
  have hg (x : Ω) : f x ≤ G x := by
    dsimp only [G]
    have hp := Finset.sum_nonneg (s := Finset.range M) fun j _ => pos x j
    by_cases hxS : x ∈ S
    · rw [Set.indicator_of_mem hxS]; linarith [hf1 x,ht0 x]
    by_cases hxT : x ∈ T M
    · rw [Set.indicator_of_mem hxT]; linarith [hf1 x,hs0 x]
    have hM : M ≠ 0 := hMpos.ne'
    have hsome : ∃ j, x ∉ T (j+1) := ⟨M-1,by simpa [Nat.sub_add_cancel (by omega : 1 ≤ M)] using hxT⟩
    let j := Nat.find hsome
    have hle : j ≤ M-1 := Nat.find_min' hsome (by simpa [Nat.sub_add_cancel (by omega : 1 ≤ M)] using hxT)
    have hjM : j < M := by omega
    have hxj : x ∈ B j := by
      by_cases hj : j=0
      · simp [B,hj]
      · have hlt : j-1 < j := by omega
        have h := Nat.find_min hsome hlt
        change ¬x ∉ T ((j-1)+1) at h
        simpa [B,hj,Nat.sub_add_cancel (by omega : 1 ≤ j)] using h
    have hl := Finset.single_le_sum (f := fun j => (B j).indicator (fun _ => q j) x)
      (fun j _ => pos x j) (Finset.mem_range.mpr hjM)
    rw [Set.indicator_of_mem hxj] at hl
    linarith [hbin j hjM x hxS (Nat.find_spec hsome),hs0 x,ht0 x]
  have hfi : Integrable f μ := (integrable_const (μ := μ) (1:ℝ)).mono' hf.aestronglyMeasurable
    (ae_of_all _ fun x => by simpa [Real.norm_eq_abs,abs_of_nonneg (hf0 x)] using hf1 x)
  have hgi (j : ℕ) : Integrable ((B j).indicator (fun _ => q j)) μ := (integrable_const _).indicator (hB j)
  have h₁ : Integrable (S.indicator (fun _ => (1:ℝ))) μ := (integrable_const _).indicator hs
  have h₂ : Integrable ((T M).indicator (fun _ => (1:ℝ))) μ := (integrable_const _).indicator (hT M)
  have h₃ := integrable_finsetSum (Finset.range M) (fun j _ => hgi j)
  have hG : Integrable G μ := (h₁.add h₂).add h₃
  apply (integral_mono hfi hG hg).trans_eq
  change (∫ x, _+_+_ ∂μ) = _
  have h₁₂ : Integrable (fun x => S.indicator (fun _ => (1:ℝ)) x + (T M).indicator (fun _ => (1:ℝ)) x) μ := h₁.add h₂
  rw [integral_add h₁₂ h₃,integral_add h₁ h₂,integral_finsetSum _ (fun j _ => hgi j)]
  simp only [integral_indicator hs,integral_indicator (hT M),integral_indicator (hB _),setIntegral_const,smul_eq_mul,mul_one]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  by_cases hj : j=0 <;> simp [B,hj,mul_comm]

end GaussianSharpIntegral

namespace GaussianSharpGrowth

open GaussianUpperProof.GaussianUpperColumn
noncomputable abbrev W (N : ℝ) := Real.sqrt N*Real.sqrt (Real.log N)
noncomputable abbrev τ (N : ℝ) := Real.sqrt N*Real.log N
noncomputable abbrev S (g N : ℝ) := N*W N/g

lemma growW : Tendsto W atTop atTop :=
  Real.tendsto_sqrt_atTop.atTop_mul_atTop₀ (Real.tendsto_sqrt_atTop.comp Real.tendsto_log_atTop)
lemma growS {g : ℝ} (hg : 0 < g) : Tendsto (S g) atTop atTop := by
  have h : Tendsto (fun N : ℝ => N*W N) atTop atTop := tendsto_id.atTop_mul_atTop₀ growW
  apply ((tendsto_const_mul_atTop_of_pos (inv_pos.mpr hg)).2 h).congr
  intro N; dsimp [S]; ring
lemma smallW : Tendsto (fun N : ℝ => W N/N) atTop (𝓝 0) := by
  apply ((isLittleO_log_rpow_rpow_atTop (1/2:ℝ) (by norm_num : (0:ℝ)<1/2)).tendsto_div_nhds_zero).congr'
  filter_upwards [eventually_gt_atTop (1:ℝ)] with N hN
  have h0 : 0 < N := by linarith
  rw [← Real.sqrt_eq_rpow,← Real.sqrt_eq_rpow]
  dsimp [W]
  field_simp
  nlinarith only [congrArg (fun z : ℝ => z*Real.sqrt (Real.log N)) (Real.sq_sqrt h0.le)]

lemma Wsq {N : ℝ} (hN : 1 ≤ N) : (W N)^2 = N*Real.log N := by
  rw [W,mul_pow,Real.sq_sqrt (by linarith),Real.sq_sqrt (Real.log_nonneg hN)]
lemma τsq {N : ℝ} (hN : 0 ≤ N) : (τ N)^2 = N*(Real.log N)^2 := by rw [τ,mul_pow,Real.sq_sqrt hN]

lemma small_ratio {t : ℝ} (ht : 0 < t) :
    ∀ᶠ N : ℝ in atTop, W N ≤ t*N := by
  filter_upwards [smallW.eventually_le_const ht,eventually_gt_atTop (0:ℝ)] with N h hN
  exact (div_le_iff₀ hN).mp h

lemma interval_mass {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) {A : ℝ} (hA : 0 < A) :
    ∀ᶠ N : ℝ in atTop, A*W N*(Real.log N)^2 ≤ N*mass (ρ*Real.sqrt (Real.log N)) := by
  let ρ' := (1+ρ)/2
  let p := ρ'^2/2
  let c := (Real.sqrt (2*Real.pi))⁻¹
  have hc : 0 < c := by dsimp [c]; positivity
  have hρ' : 0 < ρ' := by dsimp [ρ']; positivity
  have hδ : 0 < ρ'-ρ := by dsimp [ρ']; linarith
  have hp : p < 1/2 := by
    have hl : ρ' < 1 := by dsimp [ρ']; linarith
    have hprod := mul_pos (sub_pos.mpr hl) (show 0 < 1+ρ' by positivity)
    dsimp [p]; nlinarith
  have hg := (isLittleO_log_rpow_rpow_atTop (5/2:ℝ) (sub_pos.mpr hp)).def (div_pos hc hA)
  filter_upwards [hg,(Real.tendsto_sqrt_atTop.comp Real.tendsto_log_atTop).eventually_ge_atTop (2/(ρ'-ρ)),
    eventually_gt_atTop (1:ℝ)] with N hg hgap hN
  have h0 : 0 < N := by linarith
  have hl : 0 < Real.log N := Real.log_pos hN
  change 2/(ρ'-ρ) ≤ Real.sqrt (Real.log N) at hgap
  have hL := (div_le_iff₀ hδ).mp hgap
  let D := ρ*Real.sqrt (Real.log N)
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hsize : D+2 ≤ ρ'*Real.sqrt (Real.log N) := by dsimp [D]; linarith
  have hmass : c*N^(-p) ≤ mass D := by
    have hh := GaussianUpperProof.GaussianScalarMass.planted_scalar (by linarith : 0 ≤ D+1)
    change _ ≤ (gaussianReal 0 1).real (Icc (D+1) (D+2))
    rw [show D+2=(D+1)+1 by ring]
    apply le_trans _ hh
    apply mul_le_mul_of_nonneg_left _ hc.le
    rw [Real.rpow_def_of_pos h0]
    apply Real.exp_le_exp.mpr
    have hsq := pow_le_pow_left₀ (by linarith : 0 ≤ D+2) hsize 2
    rw [mul_pow,Real.sq_sqrt hl.le] at hsq
    dsimp [p]; linarith
  change ‖(Real.log N)^(5/2:ℝ)‖ ≤ c/A*‖N^(1/2-p)‖ at hg
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg hl.le _),
    abs_of_nonneg (Real.rpow_nonneg h0.le _)] at hg
  have hpow : (Real.log N)^(5/2:ℝ) = Real.sqrt (Real.log N)*(Real.log N)^2 := by
    rw [show (5/2:ℝ) = 1/2+(2:ℝ) by norm_num,Real.rpow_add hl,← Real.sqrt_eq_rpow,Real.rpow_two]
  have hpow' : N^(1/2-p)*Real.sqrt N = N*N^(-p) := by
    rw [Real.sqrt_eq_rpow,← Real.rpow_add h0,show (1/2:ℝ)-p+1/2=1+(-p) by ring,Real.rpow_add h0,Real.rpow_one]
  rw [hpow] at hg
  apply le_trans _ (mul_le_mul_of_nonneg_left hmass h0.le)
  have hb := mul_le_mul_of_nonneg_right hg (show 0 ≤ A*Real.sqrt N by positivity)
  have hkey : c/A*N^(1/2-p)*(A*Real.sqrt N) = N*(c*N^(-p)) := by
    calc
      _ = c*(N^(1/2-p)*Real.sqrt N) := by field_simp
      _ = _ := by rw [hpow']; ring
  rw [hkey] at hb
  dsimp [W]
  linarith only [hb]

lemma log_norm {A B t : ℝ} (ht : 0 < t) :
    ∀ᶠ N : ℝ in atTop, A + B*Real.log N ≤ t*(Real.log N)^2 := by
  have h := (isLittleO_log_rpow_rpow_atTop (1:ℝ) (by norm_num : (0:ℝ)<1)).tendsto_div_nhds_zero
  filter_upwards [Real.tendsto_log_atTop.eventually_ge_atTop (max 1 ((|A|+|B|)/t))] with N hh
  have h1 : 1 ≤ Real.log N := (le_max_left _ _).trans hh
  have ht' := (div_le_iff₀ ht).mp ((le_max_right _ _).trans hh)
  nlinarith only [mul_le_mul_of_nonneg_right ht' (by linarith : 0 ≤ Real.log N),
    mul_le_mul_of_nonneg_left h1 (abs_nonneg A),le_abs_self A,
    mul_le_mul_of_nonneg_right (le_abs_self B) (by linarith : 0 ≤ Real.log N)]

end GaussianSharpGrowth

namespace GaussianSharpBin

open GaussianSharpGrowth GaussianUpperProof.GaussianRotationBound GaussianUpperProof.GaussianUpperColumn

noncomputable abbrev d (θ : ℝ) := (1-4*θ)*(1-2*θ)^2
noncomputable abbrev J (g θ b : ℝ) := b/(g*(1-θ)^2)
noncomputable abbrev H (α g θ b : ℝ) := d θ/(α*J g θ b)
noncomputable abbrev rho (θ : ℝ) := (1-2*θ)/(1-θ)

lemma exp_sum {θ H W : ℝ} (hgap : Real.log 2 ≤ θ*H*W/2) :
    Real.exp (-(1-2*θ)*H*W/2)+Real.exp (-(1-2*θ)*H*W/2) ≤ Real.exp (-(1-3*θ)*H*W/2) := by
  have h := Real.exp_le_exp.mpr hgap
  rw [Real.exp_log (by norm_num : (0:ℝ)<2)] at h
  have hmul := mul_le_mul_of_nonneg_right h (Real.exp_pos (-(1-2*θ)*H*W/2)).le
  rw [← Real.exp_add,show θ*H*W/2+ -(1-2*θ)*H*W/2= -(1-3*θ)*H*W/2 by ring] at hmul
  linarith

/-- The numerical constraints needed for the two independent Gaussian components of one
column hold eventually. The probability of the low-subspace event decays faster than
exp(-c sqrt(n log n)) for every fixed c. -/
theorem estimates {α θ j h : ℝ} (hα : 0 < α) (hθ : 0 < θ) (hθ' : θ < 1/12)
    (hj : 0 < j) (hh : 0 < h) :
    ∀ᶠ N : ℝ in atTop,
      (j*N*W N ≤ (θ*(N/α))*((1-θ/2)*N - ((1-θ)*Real.sqrt N)^2)) ∧
      (-(1-θ)*(h*W N)/2-(j*N*W N/(τ N)^2)*Real.log θ/2 ≤ -(1-2*θ)*h*W N/2) ∧
      (2*Real.exp (1/2)-(θ*(N/α))*((1-θ)*Real.sqrt N)^2*mass (rho θ*Real.sqrt (Real.log N))/(2*(τ N*K)^2)
        ≤ -(1-2*θ)*h*W N/2) ∧
      Real.log 2 ≤ θ*h*W N/2 := by
  have hθ1 : 0 < 1-θ := by linarith
  have hθ2 : 0 < 1-2*θ := by linarith
  have hp : 0 < K := by dsimp [K]; positivity
  have hr0 : 0 < rho θ := div_pos hθ2 hθ1
  have hr1 : rho θ < 1 := by dsimp [rho]; exact (div_lt_one hθ1).2 (by linarith)
  let C := θ*(1-θ)^2/(2*α*K^2)
  have hC : 0 < C := by dsimp [C]; positivity
  have hconst : 0 < θ^2/(α*j) := by positivity
  have hmass := interval_mass hr0 hr1 (div_pos (show 0 < h+1 by positivity) hC)
  have hbig := log_norm (A := - j*Real.log θ) (B := 0) (mul_pos hθ hh)
  filter_upwards [eventually_gt_atTop (1:ℝ),small_ratio hconst,hmass,hbig,
    growW.eventually_ge_atTop (2*Real.exp (1/2)),growW.eventually_ge_atTop (2*Real.log 2/(θ*h))] with N hN hrow hmass hlogs hW hWG
  have h0 : 0 < N := by linarith
  have hl : 0 < Real.log N := Real.log_pos hN
  have hw : 0 ≤ W N := by dsimp [W]; positivity
  have hrw : ((1-θ)*Real.sqrt N)^2 = (1-θ)^2*N := by rw [mul_pow,Real.sq_sqrt h0.le]
  rw [hrw,τsq h0.le]
  refine ⟨?_,?_,?_,?_⟩
  · have ha := mul_le_mul_of_nonneg_left hrow (mul_nonneg hj.le h0.le)
    apply ha.trans
    have htmp : θ^2 ≤ θ*((1-θ/2)-(1-θ)^2) := by
      have h1 := mul_nonneg (sq_nonneg θ) (by linarith : 0 ≤ 1/2-θ)
      nlinarith only [h1]
    field_simp
    nlinarith only [mul_nonneg hθ.le (by linarith : 0 ≤ 1/2-θ)]
  · have hlog : -j*Real.log θ ≤ θ*h*(Real.log N)^2 := by simpa using hlogs
    have hrw' : j*N*W N/(N*(Real.log N)^2) = j*W N/(Real.log N)^2 := by field_simp
    rw [hrw']
    have h := mul_le_mul_of_nonneg_right hlog hw
    field_simp
    nlinarith only [hlog]
  · have hrew : (θ*(N/α))*((1-θ)^2*N)*mass (rho θ*Real.sqrt (Real.log N)) /
        (2*((τ N)*K)^2) = C*(N*mass (rho θ*Real.sqrt (Real.log N))/(Real.log N)^2) := by
      rw [mul_pow (τ N),τsq h0.le]
      dsimp [C]; field_simp
    rw [hrew]
    have hstrong : (h+1)*W N ≤ C*(N*mass (rho θ*Real.sqrt (Real.log N))/(Real.log N)^2) := by
      rw [← mul_div_assoc]
      apply (le_div_iff₀ (sq_pos_of_pos hl)).2
      have hu := mul_le_mul_of_nonneg_left hmass hC.le
      calc
        _ = C*((h+1)/C*W N*(Real.log N)^2) := by field_simp
        _ ≤ _ := hu
    nlinarith only [hstrong,hW,mul_nonneg (mul_nonneg hθ.le hh.le) hw,mul_nonneg hh.le hw]
  · have hp := (div_le_iff₀ (mul_pos hθ hh)).mp hWG
    linarith

end GaussianSharpBin

namespace GaussianSharpBin

open GaussianSharpGrowth GaussianUpperProof.GaussianMatrixProbe GaussianUpperProof.GaussianRowSplit
  GaussianSpectralEvent GaussianShortRows GaussianSharpConditional GaussianSharpIntegral
  GaussianUpperProof.GaussianRotationBound GaussianUpperProof.GaussianUpperColumn

abbrev level (n : ℕ) := n^2+1
noncomputable def mask (m n : ℕ) (g b : ℝ) := bad m n (level n) (by dsimp [level]; omega)
  (τ n) (b*S g n)
noncomputable def smallrows (m n : ℕ) (θ : ℝ) := short m n θ ((1-θ/2)*n)

lemma mesh {θ : ℝ} (hθ : 0 < θ) : ∀ᶠ n : ℕ in atTop, 2*(n:ℝ)/(level n:ℝ) ≤ θ := by
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (2/θ)] with n hn
  have h := (div_le_iff₀ hθ).mp hn
  apply (div_le_iff₀ (by dsimp [level]; positivity)).mpr
  dsimp [level]; push_cast
  nlinarith only [mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (α := ℝ) n),hθ]

lemma bin_column {α g θ b : ℝ} (hα : 0 < α) (hg : 0 < g) (hθ : 0 < θ) (hθ' : θ < 1/12)
    (hb : 0 < b) :
    ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, (n:ℝ) ≤ α*m → ∀ X : Flat m n,
      X ∉ smallrows m n θ → X ∉ mask m n g b →
      col X ≤ Real.exp (-(1-3*θ)*(H α g θ b)*W n/2) := by
  have hθ1 : 0 < 1-θ := by linarith
  have hθ2 : 0 < 1-2*θ := by linarith
  have hθ4 : 0 < 1-4*θ := by linarith
  let j := J g θ b
  let h := H α g θ b
  have hj : 0 < j := by dsimp [j,J]; positivity
  have hh : 0 < h := by change 0 < (1-4*θ)*(1-2*θ)^2/(α*j); positivity
  have ht := tendsto_natCast_atTop_atTop (R := ℝ)
  filter_upwards [ht.eventually (estimates hα hθ hθ' hj hh),ht.eventually_gt_atTop 1,mesh hθ] with n hest hn hmesh
  intro m hm X hshort hspec
  let N := (n:ℝ)
  have hN1 : 1 < N := hn
  have hN : 0 < N := by linarith
  have hl : 0 < Real.log N := Real.log_pos hN1
  have hw : 0 < W N := by dsimp [W]; positivity
  have hτ : 0 < τ N := by dsimp [τ]; positivity
  have hs : 0 < S g N := by dsimp [S]; positivity
  let A := j*N*W N
  let σ := (1-θ)*Real.sqrt N
  let D := rho θ*Real.sqrt (Real.log N)
  have hσ : 0 < σ := by dsimp [σ]; positivity
  have hD : 0 < D := by dsimp [D,rho]; positivity
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hAJ : b*S g N/(1-θ)^2=A := by dsimp [A,j,J,S]; field_simp
  obtain ⟨U,hU,hr,hL⟩ := good_space (L := level n) (by dsimp [level]; omega)
    hτ (mul_nonneg hb.le hs.le) hθ.le (by linarith) hmesh X hspec
  rw [hAJ] at hU hr
  have hm' : N/α ≤ (m:ℝ) := (div_le_iff₀ hα).2 (by change N ≤ α*m at hm; linarith)
  have hgap : σ^2 < (1-θ/2)*N := by
    dsimp [σ]; rw [mul_pow,Real.sq_sqrt hN.le]
    apply mul_lt_mul_of_pos_right _ hN
    nlinarith only [mul_pos hθ (by linarith : 0 < 3/2-θ)]
  have hds : D*σ = (1-2*θ)*W N := by dsimp [D,σ,rho,W]; field_simp
  have hshift : A*(h*W N) ≤ ((1-4*θ)*m)*(D*σ)^2 := by
    rw [hds,mul_pow,Wsq hN1.le]
    change j*N*W N*(d θ/(α*j)*W N) ≤ _
    rw [show j*N*W N*(d θ/(α*j)*W N) = (N/α)*d θ*(W N)^2 by field_simp]
    rw [Wsq hN1.le,d]
    have hc : 0 ≤ (1-4*θ)*(1-2*θ)^2*(N*Real.log N) := by positivity
    linear_combination (norm := ring_nf) mul_le_mul_of_nonneg_right hm' hc
    exact le_rfl
  change (j*N*W N ≤ (θ*(N/α))*((1-θ/2)*N-σ^2)) ∧
    (-(1-θ)*(h*W N)/2-(A/(τ N)^2)*Real.log θ/2 ≤ -(1-2*θ)*h*W N/2) ∧
    (2*Real.exp (1/2)-(θ*(N/α))*σ^2*mass D/(2*(τ N*K)^2) ≤ -(1-2*θ)*h*W N/2) ∧ _ at hest
  have hpos : 0 ≤ mass D := measureReal_nonneg
  have hroom : (θ*(N/α))*((1-θ/2)*N-σ^2) ≤ (θ*m)*((1-θ/2)*N-σ^2) := by gcongr
  have hmore : (θ*(N/α))*σ^2*mass D/(2*(τ N*K)^2) ≤ (θ*m)*σ^2*mass D/(2*(τ N*K)^2) := by gcongr
  have hh' := balanced_column X U hτ hA hθ.le hσ hD (mul_nonneg hh.le hw.le) hθ (by linarith)
    hU hr hL hshort hgap (hest.1.trans hroom) hshift
  apply hh'.trans
  exact (add_le_add (Real.exp_le_exp.mpr hest.2.1) (Real.exp_le_exp.mpr ((sub_le_sub_left hmore _).trans hest.2.2.1))).trans (exp_sum hest.2.2.2)

end GaussianSharpBin

namespace GaussianSharpBin

open GaussianSharpGrowth GaussianUpperProof.GaussianMatrixProbe GaussianSpectralEvent GaussianShortRows

lemma mask_bound {α θ : ℝ} (hα : 0 < α) (hθ : 0 < θ) (hθ' : θ < 1/12) :
    ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, α*(m:ℝ)≤n → ∀ g b : ℝ,
      (stdGaussian (Flat m n)).real (mask m n g b) ≤
        ((n:ℝ)+1)*Real.exp (-(1-2*θ)*(b*S g n)/2) := by
  have ht := tendsto_natCast_atTop_atTop (R := ℝ)
  have hg := log_norm (A := Real.log 5-Real.log θ/(2*α)) (B := 2) (show 0 < θ/4 by positivity)
  filter_upwards [ht.eventually hg,ht.eventually_ge_atTop 1] with n hg hn
  intro m hm g b
  let N := (n:ℝ)
  have hN : 1 ≤ N := hn
  have hN0 : 0 < N := by linarith
  have hm' : (m:ℝ) ≤ N/α := (le_div_iff₀ hα).2 (by change α*m ≤ N at hm; linarith)
  apply tail _ hθ (by linarith) (by linarith) (by linarith)
  rw [τsq hN0.le]
  have hml := mul_le_mul_of_nonpos_right hm' (Real.log_nonpos hθ.le (by linarith))
  apply le_trans (b := N*Real.log (2*(level n:ℝ)+1) - N/α*Real.log θ/2) (by linarith only [hml])
  have hcard : 2*(level n:ℝ)+1 ≤ 5*N^2 := by
    dsimp [level,N]; push_cast
    have h := pow_le_pow_left₀ (by norm_num : 0 ≤ (1:ℝ)) hn 2
    nlinarith only [h]
  have hlog := Real.log_le_log (by dsimp [level]; positivity) hcard
  rw [Real.log_mul (by norm_num) (pow_pos hN0 _).ne',Real.log_pow] at hlog
  change Real.log 5 - Real.log θ/(2*α) + 2*Real.log N ≤ θ/4*(Real.log N)^2 at hg
  have H := mul_le_mul_of_nonneg_left hg hN0.le
  have G := mul_le_mul_of_nonneg_left hlog hN0.le
  change N*Real.log (2*(level n:ℝ)+1) - N/α*Real.log θ/2 ≤ (1-θ-(1-2*θ))*(N*(Real.log N)^2)/4
  rw [show N/α*Real.log θ/2 = N*(Real.log θ/(2*α)) by ring]
  norm_num only [Nat.cast_ofNat] at G
  linear_combination (norm := ring_nf) H + G
  exact le_rfl

lemma small_bound {α g θ : ℝ} (hα : 0 < α) (hg : 0 < g) (hθ : 0 < θ) (hθ' : θ < 1/12) :
    ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, (n:ℝ) ≤ α*m →
      (stdGaussian (Flat m n)).real (smallrows m n θ) ≤ Real.exp (-(2*S g n)) := by
  have hθ2 : 0 < θ/2 := by positivity
  have hθ2' : θ/2 < 1 := by linarith
  let c := cost (θ/2)
  have hc : 0 < c := cost_pos hθ2 hθ2'
  have ht := tendsto_natCast_atTop_atTop (R := ℝ)
  filter_upwards [ht.eventually (small_ratio (show 0 < c*θ*g/(4*α) by positivity)),
    ht.eventually_ge_atTop (2*Real.log 2/(c*θ)),ht.eventually_gt_atTop 0] with n hW hn hN
  intro m hm
  let N := (n:ℝ)
  have hN' : 0 < N := hN
  have h := short_tail m n (γ := θ) hθ2 hθ2'
  apply h.trans
  have hp : (2:ℝ)^m = Real.exp ((m:ℝ)*Real.log 2) := by rw [Real.exp_nat_mul,Real.exp_log (by norm_num)]
  rw [hp,← Real.exp_add]
  apply Real.exp_le_exp.mpr
  change (m:ℝ)*Real.log 2 + -(c*N)*(θ*m) ≤ -(2*(N*W N/g))
  have h₁ := (div_le_iff₀ (mul_pos hc hθ)).mp hn
  have h₂ : 2*W N*α/g ≤ c*θ*N/2 := by
    apply (div_le_iff₀ hg).2
    have H := mul_le_mul_of_nonneg_right hW (show 0 ≤ 2*α by positivity)
    calc
      _ ≤ (c*θ*g/(4*α)*N)*(2*α) := by linarith only [H]
      _ = _ := by field_simp <;> norm_num
  have h₃ : Real.log 2 + 2*W N*α/g ≤ c*θ*N := by
    change 2*Real.log 2 ≤ N*(c*θ) at h₁
    linarith
  have hf := mul_le_mul_of_nonneg_right h₃ (Nat.cast_nonneg (α := ℝ) m)
  change N ≤ α*(m:ℝ) at hm
  have hwpos : 0 ≤ 2*W N/g := by dsimp [W]; positivity
  have hboost := mul_le_mul_of_nonneg_right hm hwpos
  linear_combination (norm := ring_nf) hf + hboost
  exact le_rfl

end GaussianSharpBin

namespace GaussianSharpBin

open GaussianSharpGrowth

noncomputable abbrev gain (θ : ℝ) := (1-3*θ)*d θ*(1-θ)^2
noncomputable abbrev grid (R j : ℕ) := (j:ℝ)/(R:ℝ)

lemma gain_ge {θ : ℝ} (hθ : 0 < θ) (ht : θ < 1/100) : 1-24*θ ≤ gain θ := by
  have hx : 0 ≤ 1-4*θ := by linarith
  have h : ∀ j : ℕ, 1-(j:ℝ)*(4*θ) ≤ (1-4*θ)^j := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ,Nat.cast_succ]
      have hi := mul_le_mul_of_nonneg_right ih hx
      have hj := mul_nonneg (Nat.cast_nonneg (α := ℝ) j) (sq_nonneg (4*θ))
      nlinarith only [hi,hj]
  have h₁ := mul_le_mul_of_nonneg_right (show 1-4*θ ≤ 1-3*θ by linarith) hx
  have h₂ := pow_le_pow_left₀ hx (show 1-4*θ ≤ 1-2*θ by linarith) 2
  have h₃ := pow_le_pow_left₀ hx (show 1-4*θ ≤ 1-θ by linarith) 2
  have h₄ := mul_le_mul h₁ h₂ (sq_nonneg _) (mul_nonneg (by linarith) hx)
  have h₅ := mul_le_mul h₄ h₃ (sq_nonneg _) (mul_nonneg (mul_nonneg (by linarith) hx) (sq_nonneg _))
  calc
    _ ≤ (1-4*θ)^6 := by convert h 6 using 1 <;> norm_num <;> ring
    _ = _ := by ring
    _ ≤ _ := h₅
    _ = _ := by unfold gain d; ring

lemma grid_pos {R : ℕ} (hR : 0 < R) (j : ℕ) : 0 < grid R (j+1) := by unfold grid; positivity

lemma grid_cost {θ : ℝ} (hθ : 0 < θ) (ht : θ < 1/100) {R : ℕ}
    (hR : 0 < R) (hmesh : 1/(R:ℝ) ≤ θ) (j : ℕ) :
    1-25*θ ≤ ((1-2*θ)*grid R j + gain θ/grid R (j+1))/2 := by
  let a := grid R j
  let b := grid R (j+1)
  have ha : 0 ≤ a := by dsimp [a,grid]; positivity
  have hb : 0 < b := grid_pos hR j
  have hgap : b = a+1/(R:ℝ) := by dsimp [a,b,grid]; push_cast; ring
  have ham : 2 ≤ b+1/b := by
    have h : 2 ≤ (b^2+1)/b := (le_div_iff₀ hb).2 (by nlinarith only [sq_nonneg (b-1)])
    apply h.trans_eq
    field_simp
  have hl : 2-θ ≤ a+1/b := by linarith only [hgap,ham,hmesh]
  have h₁ := mul_le_mul_of_nonneg_left hl (show 0 ≤ 1-24*θ by linarith)
  have h₂ := mul_le_mul_of_nonneg_right (show 1-24*θ ≤ 1-2*θ by linarith) ha
  have h₃ := div_le_div_of_nonneg_right (gain_ge hθ ht) hb.le
  change 1-25*θ ≤ ((1-2*θ)*a+gain θ/b)/2
  linear_combination (norm := ring_nf) h₁ / 2 + h₂ / 2 + h₃ / 2
  nlinarith only [hθ,sq_nonneg θ]

lemma power_cost {α β g θ b N : ℝ} (hα : 0 < α) (hβ : 0 < β) (hg : 0 < g)
    (hg2 : g^2=α*β) (ht : θ < 1/100) (hb : 0 < b) (k : ℕ) (hk : N ≤ β*(k:ℝ)) (hW : 0 ≤ W N) :
    (k:ℝ)*(-(1-3*θ)*H α g θ b*W N/2) ≤ -(gain θ/b)*S g N/2 := by
  have hθ1 : 0 < 1-θ := by linarith
  have hk' : N/β ≤ (k:ℝ) := (div_le_iff₀ hβ).2 (by linarith)
  have hθ4 : 0 ≤ 1-4*θ := by linarith
  have hh : 0 ≤ H α g θ b := by unfold H J d; positivity
  have he : -(1-3*θ)*H α g θ b*W N/2 ≤ 0 := by have := mul_nonneg (mul_nonneg (show 0 ≤ 1-3*θ by linarith) hh) hW; linarith
  apply (mul_le_mul_of_nonpos_right hk' he).trans_eq
  have hβ' : β = g^2/α := (eq_div_iff hα.ne').2 (by linarith only [hg2])
  rw [hβ']
  unfold H J gain S
  field_simp
  <;> ring

end GaussianSharpBin

namespace GaussianSharpBin

open GaussianSharpGrowth GaussianSharpIntegral GaussianUpperProof.GaussianMatrixProbe
  GaussianSpectralEvent GaussianShortRows

lemma combine_layer {N s θ a b : ℝ} (hN : 0 ≤ N+1) (hs : 0 ≤ s)
    (hcost : 1-25*θ ≤ ((1-2*θ)*a + gain θ/b)/2) :
    Real.exp (-(gain θ/b)*s/2)*((N+1)*Real.exp (-(1-2*θ)*(a*s)/2)) ≤
    (N+1)*Real.exp (-(1-25*θ)*s) := by
  rw [show Real.exp (-(gain θ/b)*s/2)*((N+1)*Real.exp (-(1-2*θ)*(a*s)/2)) =
    (N+1)*(Real.exp (-(gain θ/b)*s/2)*Real.exp (-(1-2*θ)*(a*s)/2)) by ring,← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ hN
  apply Real.exp_le_exp.2
  linarith only [mul_le_mul_of_nonneg_right hcost hs]

lemma finite_layers {α β g θ l : ℝ} (hl : 0 < l) (hα : 0 < α) (hβ : 0 < β) (hg : 0 < g)
    (hg2 : g^2=α*β) (hθ : 0 < θ) (ht : θ < 1/100) {R : ℕ} (hR : 0 < R)
    (hmesh : 1/(R:ℝ) ≤ θ) :
    ∀ᶠ n : ℕ in atTop, ∀ m k : ℕ, l*(m:ℝ)≤n → (n:ℝ)≤α*m → (n:ℝ)≤β*k →
      orthantProbability m n k ≤ ((4*R:ℕ)+2:ℝ)*((n:ℝ)+1)*Real.exp (-(1-25*θ)*S g n) := by
  classical
  let M := 4*R
  have hM : 0 < M := by dsimp [M]; omega
  have ht' : θ < 1/12 := by linarith
  have hev := Filter.eventually_all.mpr (fun j : Fin M =>
    bin_column hα hg hθ ht' (grid_pos hR (j:ℕ)))
  filter_upwards [hev, mask_bound hl hθ ht',small_bound hα hg hθ ht'] with n hcols hmask hshort
  intro m k hml hm hk
  let N := (n:ℝ)
  let s := S g N
  have hN : 0 ≤ N := Nat.cast_nonneg _
  have hs : 0 ≤ s := by dsimp [s,S,W]; positivity
  let μ := stdGaussian (Flat m n)
  let T := fun j => mask m n g (grid R j)
  let q := fun j => Real.exp (-(gain θ/grid R (j+1))*s/2)
  have hpow (j : ℕ) (hj : j < M) (x : Flat m n) (hxs : x ∉ smallrows m n θ)
      (hx : x ∉ T (j+1)) : (col x)^k ≤ q j := by
    have h := hcols (⟨j,hj⟩ : Fin M) m hm x hxs hx
    have hp := pow_le_pow_left₀ (measureReal_nonneg : 0 ≤ col x) h k
    rw [← Real.exp_nat_mul] at hp
    have hW : 0 ≤ W N := by dsimp [W]; positivity
    exact hp.trans (Real.exp_le_exp.2 (power_cost hα hβ hg hg2 ht (grid_pos hR j) k hk hW))
  have hsum := layer_sum μ (fun x : Flat m n => (col x)^k) ((measurable_col m n).pow_const k)
    (fun x => pow_nonneg measureReal_nonneg k) (fun x => pow_le_one₀ measureReal_nonneg (measureReal_le_one) )
    (smallrows m n θ) (measurable_short ..) T (fun j => measurable_bad ..)
    q (fun j => (Real.exp_pos _).le) M hM hpow
  let e := Real.exp (-(1-25*θ)*s)
  have he : 0 < e := Real.exp_pos _
  have hterm (j : ℕ) : q j*(if j=0 then 1 else μ.real (T j)) ≤ (N+1)*e := by
    have hmj : (if j=0 then 1 else μ.real (T j)) ≤ (N+1)*Real.exp (-(1-2*θ)*(grid R j*s)/2) := by
      by_cases hj : j=0
      · simp [hj,grid]; linarith
      · simpa only [if_neg hj] using hmask m hml g (grid R j)
    exact (mul_le_mul_of_nonneg_left hmj (Real.exp_pos _).le).trans
      (combine_layer (by positivity) hs (grid_cost hθ ht hR hmesh j))
  have htotal := Finset.sum_le_sum (s := Finset.range M) (fun j _ => hterm j)
  simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul] at htotal
  have hMgrid : grid R M = 4 := by dsimp [grid,M]; push_cast; field_simp
  have hbad := hmask m hml g (grid R M)
  rw [hMgrid] at hbad
  have hbend : μ.real (T M) ≤ (N+1)*e := by
    change μ.real (mask m n g (grid R M)) ≤ _
    rw [hMgrid]
    apply hbad.trans
    apply mul_le_mul_of_nonneg_left _ (by positivity : 0 ≤ N+1)
    apply Real.exp_le_exp.2
    change -(1-2*θ)*(4*s)/2 ≤ -(1-25*θ)*s
    nlinarith only [mul_nonneg hθ.le hs,hs]
  have hsend : μ.real (smallrows m n θ) ≤ (N+1)*e := by
    apply (hshort m hm).trans
    calc
      Real.exp (-(2*s)) ≤ e := by
        apply Real.exp_le_exp.2
        change -(2*s) ≤ -(1-25*θ)*s
        nlinarith only [mul_nonneg hθ.le hs,hs]
      _ ≤ (N+1)*e := by nlinarith only [mul_nonneg hN he.le]
  rw [ortho_integral]
  apply hsum.trans
  change _ ≤ ((M:ℝ)+2)*(N+1)*e
  linarith only [htotal,hbend,hsend]

end GaussianSharpBin

namespace GaussianSharpBin

open GaussianSharpGrowth

lemma absorb {g θ C : ℝ} (hg : 0 < g) (hθ : 0 < θ) (hC : 0 ≤ C) :
    ∀ᶠ N : ℝ in atTop, C*(N+1) ≤ Real.exp (θ*S g N) := by
  filter_upwards [growW.eventually_ge_atTop (2*C*g/θ), eventually_ge_atTop (1:ℝ)] with N hW hN
  have h := (div_le_iff₀ hθ).mp hW
  have hi := mul_le_mul_of_nonneg_right h (show 0 ≤ N by linarith)
  have hCN := mul_nonneg hC (show 0 ≤ N-1 by linarith)
  have hbase : C*(N+1) ≤ 2*C*N := by nlinarith
  have htwo : 2*C*N ≤ θ*S g N := by
    change 2*C*N ≤ θ*(N*W N/g)
    rw [← mul_div_assoc]
    apply (le_div_iff₀ hg).2
    linarith only [hi]
  have hE := Real.add_one_le_exp (θ*S g N)
  linarith only [hbase,htwo,hE]

/-- A uniform lower bound for the cost when the outer dimensions lie above the stated lines. -/
theorem lower_box (α β l : ℝ) (hα : 0 < α) (hβ : 0 < β) (hl : 0 < l) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ m k : ℕ, l*(m:ℝ)≤n → (n:ℝ)≤α*m → (n:ℝ)≤β*k →
      (1-ε)/Real.sqrt (α*β) ≤ -Real.log (orthantProbability m n k) /
        ((n:ℝ)*Real.sqrt n*Real.sqrt (Real.log n)) := by
  let g := Real.sqrt (α*β)
  have hg : 0 < g := Real.sqrt_pos.2 (mul_pos hα hβ)
  have hg2 : g^2=α*β := Real.sq_sqrt (mul_nonneg hα.le hβ.le)
  let θ := min (1/200:ℝ) (ε/52)
  have hθ : 0 < θ := lt_min (by norm_num) (by positivity)
  have ht : θ < 1/100 := lt_of_le_of_lt (min_le_left ..) (by norm_num)
  have hslack : 26*θ ≤ ε := by have h : θ ≤ ε/52 := min_le_right ..; linarith
  obtain ⟨R,hR⟩ := exists_nat_gt (1/θ)
  have hRr : 0 < (R:ℝ) := lt_trans (by positivity) hR
  have hR' : 0 < R := by exact_mod_cast hRr
  have hmesh : 1/(R:ℝ) ≤ θ := (div_le_iff₀ hRr).2 (by linarith only [(div_lt_iff₀ hθ).mp hR])
  have hnr := tendsto_natCast_atTop_atTop (R := ℝ)
  let C := ((4*R:ℕ):ℝ)+2
  have hC : 0 ≤ C := by dsimp [C]; positivity
  filter_upwards [finite_layers hl hα hβ hg hg2 hθ ht hR' hmesh,
    hnr.eventually (absorb hg hθ hC),hnr.eventually_gt_atTop 1,eventually_gt_atTop (0:ℕ)] with n hp hA hN hn0
  intro m k hml hm hk
  let N := (n:ℝ)
  have hN1 : 1 < N := hN
  have hN0 : 0 < N := by linarith
  have hW : 0 < W N := mul_pos (Real.sqrt_pos.2 hN0) (Real.sqrt_pos.2 (Real.log_pos hN1))
  have hS : 0 ≤ S g N := by dsimp [S]; positivity
  have hh := hp m k hml hm hk
  have hcomb : orthantProbability m n k ≤ Real.exp (-(1-ε)*S g N) := by
    apply hh.trans
    apply (mul_le_mul_of_nonneg_right hA (Real.exp_pos _).le).trans
    rw [← Real.exp_add]
    apply Real.exp_le_exp.2
    change θ*(S g N) + -(1-25*θ)*S g N ≤ -(1-ε)*S g N
    linarith only [mul_le_mul_of_nonneg_right hslack hS]
  have hlog := Real.log_le_log (GaussianUpperProof.GaussianUpperFinite.orthant_pos m n k hn0) hcomb
  rw [Real.log_exp] at hlog
  change (1-ε)/g ≤ -Real.log (orthantProbability m n k)/(N*Real.sqrt N*Real.sqrt (Real.log N))
  rw [mul_assoc]
  apply (le_div_iff₀ (mul_pos hN0 hW)).2
  change (1-ε)/g*(N*W N) ≤ _
  change _ ≤ -(1-ε)*(N*W N/g) at hlog
  linear_combination (norm := ring_nf) hlog
  exact le_rfl

end GaussianSharpBin

namespace GaussianSharpAspect

lemma root_inverse {u v c : ℝ} (hu : 0 < u) (hv : 0 < v) (hc : 0 < c) :
    Real.sqrt ((1/(c*u))*(1/(c*v))) = 1/(c*Real.sqrt (u*v)) := by
  rw [show (1/(c*u))*(1/(c*v)) = 1/(c^2*(u*v)) by ring,Real.sqrt_div (by norm_num),
    Real.sqrt_one,Real.sqrt_mul (sq_nonneg c),Real.sqrt_sq hc.le]

lemma lines {N M t : ℝ} (hN : 0 < N) (ht : 0 < t) :
    ((1/t)*M ≤ N ↔ M/N ≤ t) ∧ (N ≤ (1/t)*M ↔ t ≤ M/N) := by
  rw [show 1/t*M=M/t by ring]
  rw [div_le_iff₀ ht,div_le_iff₀ hN,le_div_iff₀ ht,le_div_iff₀ hN]
  constructor <;> constructor <;> intro h <;> linarith only [h]

/-- The two dimension ratios can converge through arbitrary real values. The
outer and inner dimensions can be indexed by any common filter. -/
theorem moving_ratios {ι : Type*} {f : Filter ι} {m n k : ι → ℕ} {u v : ℝ}
    (hu : 0 < u) (hv : 0 < v) (hn : Tendsto n f atTop)
    (hm : Tendsto (fun i => (m i:ℝ)/(n i:ℝ)) f (𝓝 u))
    (hk : Tendsto (fun i => (k i:ℝ)/(n i:ℝ)) f (𝓝 v)) :
    Tendsto (fun i => -Real.log (orthantProbability (m i) (n i) (k i)) /
      ((n i:ℝ)*Real.sqrt (n i)*Real.sqrt (Real.log (n i)))) f (𝓝 (Real.sqrt (u*v))) := by
  apply Metric.tendsto_nhds.2
  intro ε hε
  let z := Real.sqrt (u*v)
  have hz : 0 < z := Real.sqrt_pos.2 (mul_pos hu hv)
  let δ := min (1/4:ℝ) (ε/(8*z))
  have hδ : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ1 : δ ≤ 1/4 := min_le_left ..
  have hδz : δ*(8*z) ≤ ε := (le_div_iff₀ (by positivity)).mp (min_le_right ..)
  let a := 1-δ
  let b := 1+δ
  have ha : 0 < a := by dsimp [a]; linarith
  have hb : 0 < b := by dsimp [b]; positivity
  have hau : a*u < u := by dsimp [a]; nlinarith only [mul_pos hδ hu]
  have hbu : u < b*u := by dsimp [b]; nlinarith only [mul_pos hδ hu]
  have hav : a*v < v := by dsimp [a]; nlinarith only [mul_pos hδ hv]
  have hbv : v < b*v := by dsimp [b]; nlinarith only [mul_pos hδ hv]
  have hlo := GaussianSharpBin.lower_box (1/(a*u)) (1/(a*v)) (1/(b*u))
    (by positivity) (by positivity) (by positivity) hδ
  have hhi := GaussianSharpLimit.upper_box (1/(b*u)) (1/(b*v))
    (by positivity) (by positivity) hδ
  filter_upwards [hn.eventually hlo,hn.eventually hhi,hn.eventually_gt_atTop 0,
    hm.eventually_const_le hau,hm.eventually_le_const hbu,
    hk.eventually_const_le hav,hk.eventually_le_const hbv] with i hl hh hn0 hml hmh hkl hkh
  have hN : 0 < (n i:ℝ) := by exact_mod_cast hn0
  have hmupper := (lines (M := (m i:ℝ)) hN (mul_pos hb hu)).1.2 hmh
  have hklower := (lines (M := (k i:ℝ)) hN (mul_pos ha hv)).2.2 hkl
  have hlower := hl (m i) (k i) hmupper ((lines hN (mul_pos ha hu)).2.2 hml) hklower
  have hupper := hh (m i) (k i) hmupper ((lines hN (mul_pos hb hv)).1.2 hkh)
  rw [root_inverse hu hv ha,div_div_eq_mul_div,div_one] at hlower
  rw [root_inverse hu hv hb,div_div_eq_mul_div,div_one] at hupper
  let cost := -Real.log (orthantProbability (m i) (n i) (k i)) /
      ((n i:ℝ)*Real.sqrt (n i)*Real.sqrt (Real.log (n i)))
  change (1-δ)*(a*z) ≤ cost at hlower
  change cost ≤ (1+δ)*(b*z) at hupper
  rw [Real.dist_eq,abs_lt]
  change -ε < cost-z ∧ cost-z < ε
  dsimp [a] at hlower
  dsimp [b] at hupper
  have hpos := mul_nonneg (sq_nonneg δ) hz.le
  have hsmall := mul_nonneg (mul_nonneg hδ.le (show 0 ≤ 1-δ by linarith)) hz.le
  constructor <;> nlinarith only [hlower,hupper,hδz,hpos,hsmall,hε]

end GaussianSharpAspect

namespace GaussianSharpAspect

lemma scale_identity {m n k : ℝ} (hm : 0 ≤ m) (hn : 1 < n) (hk : 0 ≤ k) :
    (n*Real.sqrt n*Real.sqrt (Real.log n))*Real.sqrt ((m/n)*(k/n))
      = Real.sqrt (m*n*k*Real.log n) := by
  have hn0 : 0 < n := by linarith
  have hl : 0 ≤ Real.log n := Real.log_nonneg hn.le
  have hsc : 0 ≤ (m/n)*(k/n) := by positivity
  apply (sq_eq_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp
  simp only [mul_pow,Real.sq_sqrt hn0.le,Real.sq_sqrt hl,Real.sq_sqrt hsc,
    Real.sq_sqrt (show 0 ≤ m*n*k*Real.log n by positivity)]
  field_simp

theorem normalized {ι : Type*} {f : Filter ι} {m n k : ι → ℕ} {u v : ℝ}
    (hu : 0 < u) (hv : 0 < v) (hn : Tendsto n f atTop)
    (hm : Tendsto (fun i => (m i:ℝ)/(n i:ℝ)) f (𝓝 u))
    (hk : Tendsto (fun i => (k i:ℝ)/(n i:ℝ)) f (𝓝 v)) :
    Tendsto (fun i => -Real.log (orthantProbability (m i) (n i) (k i)) /
      Real.sqrt ((m i:ℝ)*(n i:ℝ)*(k i:ℝ)*Real.log (n i))) f (𝓝 1) := by
  have h := (moving_ratios hu hv hn hm hk).div (hm.mul hk).sqrt (Real.sqrt_pos.2 (mul_pos hu hv)).ne'
  rw [div_self (Real.sqrt_pos.2 (mul_pos hu hv)).ne'] at h
  apply h.congr'
  filter_upwards [hn.eventually_gt_atTop 1] with i hi
  have hi' : (1:ℝ) < n i := by exact_mod_cast hi
  change -Real.log (orthantProbability (m i) (n i) (k i)) /
    ((n i:ℝ)*Real.sqrt (n i)*Real.sqrt (Real.log (n i))) / Real.sqrt (((m i:ℝ)/(n i:ℝ))*((k i:ℝ)/(n i:ℝ))) = _
  rw [div_div,scale_identity (Nat.cast_nonneg (m i)) hi' (Nat.cast_nonneg (k i))]

/-- Uniform relative error for every triple with both aspect ratios in a positive compact
interval. The side lengths may vary independently at each inner dimension. -/
theorem uniform {l u : ℝ} (hl : 0 < l) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ m k : ℕ,
      ((m:ℝ)/n,(k:ℝ)/n) ∈ Icc l u ×ˢ Icc l u →
      dist (-Real.log (orthantProbability m n k)/Real.sqrt ((m:ℝ)*n*k*Real.log n)) 1 < ε := by
  by_contra! hc
  choose n hN m k hbox hbad using hc
  let X := fun i => ((m i:ℝ)/(n i:ℝ),(k i:ℝ)/(n i:ℝ))
  have hcompact : IsCompact (Icc l u ×ˢ Icc l u) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨z,hz,φ,hφ,hlim⟩ := hcompact.tendsto_subseq (x := X) hbox
  have hn : Tendsto n atTop atTop := tendsto_atTop_mono hN tendsto_id
  have h := normalized (m := m ∘ φ) (n := n ∘ φ) (k := k ∘ φ)
    (hl.trans_le hz.1.1) (hl.trans_le hz.2.1) (hn.comp hφ.tendsto_atTop)
    ((continuous_fst.tendsto z).comp hlim) ((continuous_snd.tendsto z).comp hlim)
  obtain ⟨i,hi⟩ := (Metric.tendsto_nhds.1 h ε hε).exists
  exact (not_lt_of_ge (hbad (φ i))) hi

end GaussianSharpAspect

namespace GaussianSharpLimit

/-- Sharp natural-log rate on the original exact aspect-ratio filter. -/
theorem leading_constant (α β : ℝ) (hα : 0 < α) (hβ : 0 < β) :
    Tendsto (fun d : ℕ × ℕ × ℕ => -Real.log (orthantProbability d.1 d.2.1 d.2.2) /
      ((d.2.1:ℝ)*Real.sqrt d.2.1*Real.sqrt (Real.log d.2.1)))
      (dimensionFilter α β) (𝓝 (1/Real.sqrt (α*β))) := by
  let f := dimensionFilter α β
  have hn : Tendsto (fun d : ℕ × ℕ × ℕ => d.2.1) f atTop := tendsto_comap.mono_left inf_le_left
  have hmem : ∀ᶠ d in f, 0 < d.1 ∧ 0 < d.2.1 ∧ 0 < d.2.2 ∧
      α*(d.1:ℝ)=d.2.1 ∧ β*(d.2.2:ℝ)=d.2.1 :=
    Filter.mem_of_superset ((show f ≤ 𝓟 _ from inf_le_right) (Filter.mem_principal_self _)) (by rfl)
  have hr {m n : ℕ} {t : ℝ} (ht : 0 < t) (hn : 0 < n) (h : t*(m:ℝ)=n) :
      (m:ℝ)/(n:ℝ) = 1/t := by
    have hn' : (0:ℝ) < n := by exact_mod_cast hn
    field_simp
    linarith only [h]
  have hm : Tendsto (fun d : ℕ × ℕ × ℕ => (d.1:ℝ)/(d.2.1:ℝ)) f (𝓝 (1/α)) :=
    tendsto_const_nhds.congr' (hmem.mono fun _ h => (hr hα h.2.1 h.2.2.2.1).symm)
  have hk : Tendsto (fun d : ℕ × ℕ × ℕ => (d.2.2:ℝ)/(d.2.1:ℝ)) f (𝓝 (1/β)) :=
    tendsto_const_nhds.congr' (hmem.mono fun _ h => (hr hβ h.2.1 h.2.2.2.2).symm)
  have H := GaussianSharpAspect.moving_ratios (by positivity : 0 < 1/α) (by positivity : 0 < 1/β) hn hm hk
  have heq : Real.sqrt ((1/α)*(1/β)) = 1/Real.sqrt (α*β) := by
    simpa only [one_mul] using GaussianSharpAspect.root_inverse hα hβ (show (0:ℝ)<1 by norm_num)
  rw [heq] at H
  exact H

end GaussianSharpLimit

namespace GaussianSharpAspect

/-- The leading coefficient for the original base-two logarithm. -/
theorem base_two {ι : Type*} {f : Filter ι} {m n k : ι → ℕ} {u v : ℝ}
    (hu : 0 < u) (hv : 0 < v) (hn : Tendsto n f atTop)
    (hm : Tendsto (fun i => (m i:ℝ)/(n i:ℝ)) f (𝓝 u))
    (hk : Tendsto (fun i => (k i:ℝ)/(n i:ℝ)) f (𝓝 v)) :
    Tendsto (fun i => -Real.logb 2 (orthantProbability (m i) (n i) (k i)) /
      Real.sqrt ((m i:ℝ)*(n i:ℝ)*(k i:ℝ)*Real.log (n i))) f (𝓝 (1/Real.log 2)) := by
  have h := (normalized hu hv hn hm hk).div_const (Real.log 2)
  apply h.congr
  intro i
  dsimp [Real.logb]
  ring

end GaussianSharpAspect

/-- The upper probability bound asked for by the project's first step follows
directly from the sharp natural-log asymptotic. -/
theorem GaussianSharpUpper : OMA.R_mo_249969_R1.H1 := by
  intro α β hα hβ _
  let g := Real.sqrt (α*β)
  have hg : 0 < g := Real.sqrt_pos.2 (mul_pos hα hβ)
  have h₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨(1/(2*g))/Real.log 2, by positivity, ?_⟩
  have hlim := GaussianSharpLimit.leading_constant α β hα hβ
  have hhalf : 1/(2*g) < 1/Real.sqrt (α*β) := by
    change 1/(2*g) < 1/g
    exact one_div_lt_one_div_of_lt hg (by linarith)
  have hn : Tendsto (fun d : ℕ × ℕ × ℕ => (d.2.1:ℝ)) (dimensionFilter α β) atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_comap.mono_left inf_le_left)
  filter_upwards [hlim.eventually_const_le hhalf,hn.eventually_gt_atTop 1] with d h hh
  let N := (d.2.1:ℝ)
  have hN1 : 1 < N := hh
  have hN : 0 < N := by linarith
  have hw : 0 < N*Real.sqrt N*Real.sqrt (Real.log N) :=
    mul_pos (mul_pos hN (Real.sqrt_pos.2 hN)) (Real.sqrt_pos.2 (Real.log_pos hN1))
  have hpow : N^(3/2:ℝ) = N*Real.sqrt N := by
    rw [show (3/2:ℝ)=1+(1/2:ℝ) by norm_num, Real.rpow_add hN, Real.rpow_one, ← Real.sqrt_eq_rpow]
  have hc := (le_div_iff₀ hw).1 h
  change (1/(2*g))/Real.log 2*N^(3/2:ℝ)*Real.sqrt (Real.log N) ≤ _
  rw [hpow,Real.logb,← neg_div]
  apply (le_div_iff₀ h₂).2
  apply le_trans _ hc
  exact le_of_eq (by field_simp)

namespace GaussianFiniteBound

open OMA.S_mo_249969 GaussianMatrixMeasure

lemma residual_column {m n : ℕ} (X : Fin m → Fin n → ℝ) (L : ℝ)
    (hX : ∀ i, ∑ t, X i t ^ 2 < 2*((n:ℝ)+1))
    (hbudget : (m:ℝ) * Real.exp (-(L^2)^2/(4*((n:ℝ)+1))) ≤ 1/2) :
    (1/2:ℝ) ≤ (vector n).real {y | ∀ i, -(L^2) < ∑ t, X i t * y t} := by
  let bad := fun i : Fin m => {y : Fin n → ℝ | L^2 ≤ ∑ t, (-X i t)*y t}
  have hm : MeasurableSet (⋃ i, bad i) := MeasurableSet.iUnion fun i =>
    measurableSet_le measurable_const (Finset.measurable_fun_sum _ (fun _ _ => measurable_const.mul (measurable_pi_apply _)))
  have hb (i : Fin m) : (vector n).real (bad i) ≤ Real.exp (-(L^2)^2/(4*((n:ℝ)+1))) := by
    let v : ℝ≥0 := ⟨2*((n:ℝ)+1),by positivity⟩
    have h := GaussianPlanting.linear_tail (fun t => -X i t) v
      (by change ∑ t, (-X i t)^2 ≤ 2*((n:ℝ)+1); simpa only [neg_sq] using (hX i).le) (sq_nonneg L)
    change _ ≤ Real.exp (-(L^2)^2/(2*(2*((n:ℝ)+1)))) at h
    convert h using 3; ring
  have hu := measureReal_iUnion_fintype_le (μ := vector n) bad
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin m))) (fun i _ => hb i)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hsum
  have hgood : {y : Fin n → ℝ | ∀ i, -(L^2) < ∑ t, X i t * y t} = (⋃ i, bad i)ᶜ := by
    ext y
    simp only [mem_ofPred_eq, mem_compl_iff, mem_iUnion, not_exists, not_le, bad, neg_mul, Finset.sum_neg_distrib]
    exact forall_congr' fun i => by constructor <;> intro h <;> linarith
  rw [hgood,measureReal_compl hm,probReal_univ]
  linarith

lemma finite_lower (m n k : ℕ) {L : ℝ} (hL : 0 ≤ L)
    (hbudget : (m:ℝ)*Real.exp (-(L^2)^2/(4*((n:ℝ)+1))) ≤ 1/2) :
    ((G.real (Icc L (L+1)))/2)^(m+k) ≤ orthantProbability m (n+1) k := by
  let A := Icc L (L+1)
  let B := {x : Fin n → ℝ | ∑ t, (x t)^2 < 2*((n:ℝ)+1)}
  have hB : MeasurableSet B := measurableSet_lt (Finset.measurable_fun_sum _ (fun t _ => (measurable_pi_apply t).pow_const 2)) measurable_const
  let R := {x : Fin (n+1) → ℝ | x 0 ∈ A ∧ (fun t => x t.succ) ∈ B}
  have hR : MeasurableSet R := (measurableSet_Icc.preimage (measurable_pi_apply 0)).inter
    (hB.preimage (by fun_prop : Measurable (fun x : Fin (n+1) → ℝ => fun t : Fin n => x t.succ)))
  let S := {X : (Fin m × Fin (n+1) → ℝ) | ∀ i, (fun t => X (i,t)) ∈ R}
  have hS : MeasurableSet S := by
    simp only [S, Set.ofPred_forall]
    exact MeasurableSet.iInter fun _ => hR.preimage (by fun_prop)
  let E := {Z : ((Fin m × Fin (n+1) → ℝ) × (Fin (n+1) × Fin k → ℝ)) |
    ∀ (i : Fin m) (j : Fin k), 0 < ∑ t : Fin (n+1), Z.1 (i,t) * Z.2 (t,j)}
  have hE : MeasurableSet E := by
    simp only [E,Set.ofPred_forall]
    exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => measurableSet_lt
      measurable_const (Finset.measurable_fun_sum _ (fun t _ => by fun_prop))
  -- Each row can be planted independently at cost at most one scalar interval and a factor two.
  let q := G.real A / 2
  have hq : 0 ≤ q := div_nonneg measureReal_nonneg (by positivity)
  have hrow : q ≤ (vector (n+1)).real R := by
    change _ ≤ (vector (n+1)).real {x | x 0 ∈ A ∧ (fun t => x t.succ) ∈ B}
    rw [split_row n A B measurableSet_Icc hB]
    calc
      _ = G.real A * (1/2) := by dsimp [q]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left GaussianPlanting.residual_energy measureReal_nonneg
  have hrows : q^m ≤ (matrixLaw m (n+1)).real S := by
    change _ ≤ (matrixLaw m (n+1)).real {X | ∀ i, (fun t => X (i,t)) ∈ R}
    rw [all_rows hR]; gcongr
  -- Once the rows are fixed, the column events are independent.
  have hcols (X) (hX : X ∈ S) : q^k ≤ (matrixLaw (n+1) k).real (Prod.mk X ⁻¹' E) := by
    let F := {y : Fin n → ℝ | ∀ i : Fin m, -(L^2) < ∑ t, X (i,t.succ)*y t}
    have hF : MeasurableSet F := by
      simp only [F,Set.ofPred_forall]
      exact MeasurableSet.iInter fun i => measurableSet_lt measurable_const
        (Finset.measurable_fun_sum _ fun t _ => measurable_const.mul (measurable_pi_apply t))
    let C := {y : Fin (n+1) → ℝ | y 0 ∈ A ∧ (fun t => y t.succ) ∈ F}
    have hC : MeasurableSet C := (measurableSet_Icc.preimage (measurable_pi_apply 0)).inter
      (hF.preimage (by fun_prop : Measurable (fun y : Fin (n+1) → ℝ => fun t : Fin n => y t.succ)))
    have hc : q ≤ (vector (n+1)).real C := by
      rw [show C = _ by rfl,split_row n A F measurableSet_Icc hF]
      change G.real A / 2 ≤ G.real A * (vector n).real F
      rw [div_eq_mul_inv]
      apply mul_le_mul_of_nonneg_left _ measureReal_nonneg
      simpa only [one_div, F] using residual_column (fun i t => X (i,t.succ)) L (fun i => (hX i).2) hbudget
    calc
      _ ≤ ((vector (n+1)).real C)^k := by gcongr
      _ = (matrixLaw (n+1) k).real {Y | ∀ j : Fin k, (fun t => Y (t,j)) ∈ C} := (all_cols hC).symm
      _ ≤ _ := by
        refine measureReal_mono ?_ (measure_ne_top _ _)
        intro Y hY i j
        rw [Fin.sum_univ_succ]
        have hx : L ≤ X (i,0) := (hX i).1.1
        have hy : L ≤ Y (0,j) := (hY j).1.1
        have ht : -(L^2) < ∑ t : Fin n, X (i,t.succ)*Y (t.succ,j) := (hY j).2 i
        have hxy : L^2 ≤ X (i,0)*Y (0,j) := by rw [sq]; exact mul_le_mul hx hy hL (hL.trans hx)
        linarith
  rw [pow_add]
  exact (mul_le_mul_of_nonneg_right hrows (pow_nonneg hq k)).trans
    (product_lower (matrixLaw m (n+1)) (matrixLaw (n+1) k) hE hS (pow_nonneg hq k) hcols)

end GaussianFiniteBound

namespace GaussianAsymptotic

open OMA.S_mo_249969 GaussianMatrixMeasure GaussianFiniteBound

noncomputable abbrev D : ℝ := (Real.sqrt (2*Real.pi))⁻¹ / 2

lemma D_pos : 0 < D := by unfold D; positivity

lemma finite_log_cost (m n k : ℕ) {L : ℝ} (hL : 0 ≤ L)
    (hbudget : (m:ℝ)*Real.exp (-(L^2)^2/(4*((n:ℝ)+1))) ≤ 1/2) :
    -Real.logb 2 (orthantProbability m (n+1) k) ≤
      ((m:ℝ)+k) * ((L+1)^2/2 - Real.log D) / Real.log 2 := by
  let p := orthantProbability m (n+1) k
  have hscalar : D * Real.exp (-(L+1)^2/2) ≤ G.real (Icc L (L+1)) / 2 := by
    calc
      _ = ((Real.sqrt (2*Real.pi))⁻¹ * Real.exp (-(L+1)^2/2))/2 := by unfold D; ring
      _ ≤ _ := by gcongr; exact GaussianPlanting.planted_scalar hL
  have hb : (D * Real.exp (-(L+1)^2/2))^(m+k) ≤ p :=
    (pow_le_pow_left₀ (mul_nonneg D_pos.le (Real.exp_pos _).le) hscalar _).trans (finite_lower m n k hL hbudget)
  have h := Real.log_le_log (pow_pos (mul_pos D_pos (Real.exp_pos _)) _) hb
  rw [Real.log_pow,Real.log_mul D_pos.ne' (Real.exp_pos _).ne',Real.log_exp,Nat.cast_add] at h
  change -Real.logb 2 p ≤ _
  rw [Real.logb,← neg_div]
  apply div_le_div_of_nonneg_right _ (Real.log_nonneg (by norm_num))
  linarith

lemma dimension_bound (m n k : ℕ) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hm : α*(m:ℝ) = (n:ℝ)+1) (hk : β*(k:ℝ) = (n:ℝ)+1)
    (hlarge : 2/α ≤ (n:ℝ)+1) (hlog : 1 ≤ Real.log ((n:ℝ)+1)) :
    -Real.logb 2 (orthantProbability m (n+1) k) ≤
      ((1/α + 1/β)*(Real.sqrt 8 + 1 + |Real.log D|)/Real.log 2) *
      ((n:ℝ)+1)^(3/2:ℝ) * Real.sqrt (Real.log ((n:ℝ)+1)) := by
  let N := (n:ℝ)+1
  let L := Real.sqrt (Real.sqrt (8*N*Real.log N))
  have hN : 0 < N := by dsimp [N]; positivity
  have hlog' : 1 ≤ Real.log N := hlog
  have hNN : 1 ≤ N := by dsimp [N]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hL : 0 ≤ L := Real.sqrt_nonneg _
  have hL2 : L^2 = Real.sqrt (8*N*Real.log N) := Real.sq_sqrt (Real.sqrt_nonneg _)
  -- This makes the one-row tail bound exactly N⁻².
  have hL4 : (L^2)^2 = 8*N*Real.log N := by rw [hL2,Real.sq_sqrt (by positivity)]
  have hm' : (m:ℝ) = N/α := (eq_div_iff hα.ne').2 (by linarith)
  have hk' : (k:ℝ) = N/β := (eq_div_iff hβ.ne').2 (by linarith)
  have hbudget : (m:ℝ)*Real.exp (-(L^2)^2/(4*N)) ≤ 1/2 := by
    rw [hL4, show -(8*N*Real.log N)/(4*N) = -(Real.log N + Real.log N) by field_simp; ring,
      Real.exp_neg,Real.exp_add,Real.exp_log hN, hm']
    have hlarge' : 2 ≤ N*α := (div_le_iff₀ hα).mp hlarge
    field_simp [hα,hN]
    nlinarith [mul_nonneg hN.le (sub_nonneg.mpr hlarge')]
  have hcost := finite_log_cost m n k hL hbudget
  let W := Real.sqrt N * Real.sqrt (Real.log N)
  have hW : 1 ≤ W := by
    have h1 : 1 ≤ Real.sqrt N := (Real.one_le_sqrt).2 hNN
    have h2 : 1 ≤ Real.sqrt (Real.log N) := Real.one_le_sqrt.2 hlog'
    exact one_le_mul_of_one_le_of_one_le h1 h2
  have hL2' : L^2 = Real.sqrt 8 * W := by
    rw [hL2, Real.sqrt_mul (by positivity),Real.sqrt_mul (by norm_num)]
    dsimp [W]; ring
  have hfactor : (L+1)^2/2 - Real.log D ≤ (Real.sqrt 8 + 1 + |Real.log D|)*W := by
    have hAbs := neg_le_abs (Real.log D)
    nlinarith [sq_nonneg (L-1),hL2',mul_nonneg (abs_nonneg (Real.log D)) (sub_nonneg.mpr hW)]
  have hpow : N^(3/2:ℝ) = N * Real.sqrt N := by
    rw [show (3/2:ℝ) = 1 + (1/2:ℝ) by norm_num,Real.rpow_add hN,Real.rpow_one,← Real.sqrt_eq_rpow]
  apply hcost.trans
  calc
    _ ≤ ((m:ℝ)+k) * ((Real.sqrt 8 + 1 + |Real.log D|)*W) / Real.log 2 := by gcongr
    _ = _ := by
      change _ = _ * N^(3/2:ℝ) * Real.sqrt (Real.log N)
      rw [hpow,hm',hk']
      dsimp [W]
      ring

theorem full_lower : OMA.R_mo_249969_R1.H2 := by
  intro α β hα hβ _
  let C := (1/α + 1/β)*(Real.sqrt 8 + 1 + |Real.log D|)/Real.log 2
  refine ⟨C,by dsimp [C]; positivity,?_⟩
  have hn : Tendsto (fun d : ℕ × ℕ × ℕ => (d.2.1 : ℝ)) (dimensionFilter α β) atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_comap.mono_left inf_le_left)
  have hmem : ∀ᶠ d in dimensionFilter α β, 0 < d.1 ∧ 0 < d.2.1 ∧ 0 < d.2.2 ∧
      α*(d.1:ℝ) = (d.2.1:ℝ) ∧ β*(d.2.2:ℝ) = (d.2.1:ℝ) :=
    Filter.mem_of_superset ((show dimensionFilter α β ≤ 𝓟 _ from inf_le_right) (Filter.mem_principal_self _)) (by rfl)
  filter_upwards [hmem,hn.eventually_ge_atTop (2/α),(Real.tendsto_log_atTop.comp hn).eventually_ge_atTop 1] with d hd hbig hlog
  rcases d with ⟨m,n,k⟩
  rcases n with _ | n
  · exact (Nat.not_lt_zero _ hd.2.1).elim
  · simp only [Function.comp_apply, Nat.cast_succ] at *
    exact dimension_bound m n k hα hβ hd.2.2.2.1 hd.2.2.2.2 hbig hlog

end GaussianAsymptotic

theorem OMA.solution : type_of% @OMA.S_mo_249969.main :=
  OMA.R_mo_249969_R1.main GaussianSharpUpper GaussianAsymptotic.full_lower
