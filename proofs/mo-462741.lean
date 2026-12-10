import OMAStatements.S_mo_462741

namespace Mo462741Proof

open MeasureTheory Filter Set Complex ContinuousLinearMap
open scoped ENNReal NNReal Topology FourierTransform SchwartzMap RealInnerProductSpace Convolution

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private theorem qz {μ ν : Measure E} [SigmaFinite μ] [SigmaFinite ν]
    {f g : E → ℂ} (hf : Integrable f μ) (hg : Integrable g ν) :
    (∫ y, VectorFourier.fourierIntegral Real.fourierChar μ (innerₗ E) f y * g y ∂ν) =
    ∫ x, f x * VectorFourier.fourierIntegral Real.fourierChar ν (innerₗ E) g x ∂μ := by
  have hs : (innerₗ E).flip = innerₗ E := by
    ext x y
    exact real_inner_comm _ _
  simpa only [ContinuousLinearMap.mul_apply', hs]
    using VectorFourier.integral_bilin_fourierIntegral_eq_flip (mul ℂ ℂ)
      (L := innerₗ E) Real.continuous_fourierChar continuous_inner hf hg

private noncomputable def q6 (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (k : ℕ) : ℝ :=
  (Real.pi / (↑k + 1)) ^ (Module.finrank ℝ E / 2 : ℝ)

private noncomputable def q1 (k : ℕ) (x : E) : ℂ :=
  ↑((q6 E k)⁻¹ * Real.exp (-(↑k + 1) * ‖x‖ ^ 2))

omit [MeasurableSpace E] [BorelSpace E] in
private theorem qk (k : ℕ) : 0 < q6 E k := by
  unfold q6
  positivity

private theorem qe (k : ℕ) :
    Integrable (q1 (E := E) k) := by
  have hb : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have h := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
    (show 0 < ((↑k + 1 : ℝ) : ℂ).re from hb) 0 (0 : E)
  refine (h.const_mul ((q6 E k)⁻¹ : ℝ)).congr ?_
  filter_upwards with x
  rw [q1, Complex.ofReal_mul, Complex.ofReal_exp]
  simp only [zero_mul, add_zero]
  push_cast
  rfl

private theorem qo (k : ℕ) :
    (∫ x : E, ‖q1 k x‖) = 1 := by
  calc
    (∫ x : E, ‖q1 k x‖) =
        ∫ x : E, (q6 E k)⁻¹ * Real.exp (-(↑k + 1) * ‖x‖ ^ 2) := by
      apply integral_congr_ae
      filter_upwards with x
      rw [q1, Complex.norm_real, Real.norm_of_nonneg]
      exact mul_nonneg (inv_nonneg.mpr (qk (E := E) k).le) (Real.exp_nonneg _)
    _ = 1 := by
      rw [integral_const_mul, GaussianFourier.integral_rexp_neg_mul_sq_norm (by positivity)]
      exact inv_mul_cancel₀ (qk (E := E) k).ne'

private theorem qi (k : ℕ) (y : E) :
    𝓕 (q1 (E := E) k) y =
      (Real.exp (-(Real.pi ^ 2 * ‖y‖ ^ 2) / (↑k + 1)) : ℂ) := by
  have hb : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have h := fourier_gaussian_innerProductSpace
    (show 0 < ((↑k + 1 : ℝ) : ℂ).re from hb) y
  have hfac : ((Real.pi : ℂ) / ((↑k + 1 : ℝ) : ℂ)) ^
      (Module.finrank ℝ E / 2 : ℂ) = (q6 E k : ℂ) := by
    rw [q6, Complex.ofReal_cpow (by positivity)]
    push_cast
    rfl
  have hraw : (fun x : E => Complex.exp (-((↑k + 1 : ℝ) : ℂ) * (‖x‖ : ℂ)^2)) =
      fun x => (Real.exp (-(↑k + 1) * ‖x‖ ^ 2) : ℂ) := by
    funext x
    rw [Complex.ofReal_exp]
    push_cast
    rfl
  rw [hfac] at h
  have hsmul : q1 (E := E) k = ((q6 E k : ℂ)⁻¹) •
      (fun x : E => Complex.exp (-((↑k + 1 : ℝ) : ℂ) * (‖x‖ : ℂ)^2)) := by
    rw [hraw]
    funext x
    simp [q1, smul_eq_mul]
  rw [hsmul]
  have hscale (a : ℂ) (f : E → ℂ) :
      𝓕 (a • f) y = a * 𝓕 f y :=
    congrFun (VectorFourier.fourierIntegral_const_smul Real.fourierChar volume (innerₗ E) f a) y
  rw [hscale, h]
  have hne : (q6 E k : ℂ) ≠ 0 := by exact_mod_cast
    (qk (E := E) k).ne'
  rw [← mul_assoc, inv_mul_cancel₀ hne, one_mul, Complex.ofReal_exp]
  congr 1
  push_cast
  ring

private theorem qj (y : E) :
    Tendsto (fun k => 𝓕 (q1 (E := E) k) y) atTop (𝓝 1) := by
  have hnat : Tendsto (fun k : ℕ => (k : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have h := tendsto_const_nhds.div_atTop (a := -(Real.pi ^ 2 * ‖y‖ ^ 2)) hnat
  simp only [qi]
  have hexp : Continuous (fun t : ℝ => (Real.exp t : ℂ)) :=
    Complex.continuous_ofReal.comp Real.continuous_exp
  simpa only [Function.comp_def, Real.exp_zero, Complex.ofReal_one] using (hexp.tendsto 0).comp h

open OMA.S_mo_462741

private noncomputable def qf (p q r s : FiniteMeasure E) (f : E → ℂ) : ℂ :=
  ((∫ x, f x ∂(p : Measure E)) - ∫ x, f x ∂(q : Measure E)) +
    Complex.I * ((∫ x, f x ∂(r : Measure E)) - ∫ x, f x ∂(s : Measure E))

private def qm (m : E → ℂ) : Prop :=
  ∃ p q r s : FiniteMeasure E, ∀ φ : 𝓢(E, ℂ),
    (∫ ξ, m ξ * (𝓕 φ) ξ) = qf p q r s φ

private theorem q9 (u : Ultrafilter ℕ) (a : ℕ → E → ℝ)
    (ha : ∀ k, Integrable (a k)) (hn : ∀ k x, 0 ≤ a k x) {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ k, (∫ x, a k x) ≤ C) :
    ∃ p : FiniteMeasure E, ∀ φ : 𝓢(E, ℂ),
      Tendsto (fun k => ∫ x, a k x • φ x) (u : Filter ℕ)
        (𝓝 (∫ x, φ x ∂(p : Measure E))) := by
  let : MeasurableSpace (OnePoint E) := borel _
  let : BorelSpace (OnePoint E) := ⟨rfl⟩
  let j : E → OnePoint E := OnePoint.some
  have hj : MeasurableEmbedding j := OnePoint.isOpenEmbedding_coe.measurableEmbedding
  let D (k : ℕ) : FiniteMeasure E :=
    ⟨volume.withDensity (fun x => ENNReal.ofReal (a k x)), ⟨by
      rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
        ← ofReal_integral_eq_lintegral_ofReal (ha k) (ae_of_all _ (hn k))]
      exact ENNReal.ofReal_lt_top⟩⟩
  let M (k : ℕ) := (D k).map j
  have hm (k) : (M k).mass ≤ (⟨C, hC⟩ : ℝ≥0) := by
    refine (FiniteMeasure.mass_map_le _ _).trans ?_
    change (volume.withDensity (fun x => ENNReal.ofReal (a k x)) Set.univ).toNNReal ≤ _
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
      ← ofReal_integral_eq_lintegral_ofReal (ha k) (ae_of_all _ (hn k))]
    exact_mod_cast (show (ENNReal.ofReal (∫ x, a k x)).toReal ≤ C by
      simpa only [ENNReal.toReal_ofReal (integral_nonneg (hn k))] using hb k)
  obtain ⟨ν, -, hν⟩ :=
    IsCompact.ultrafilter_le_nhds'
      (isCompact_setOfPred_finiteMeasure_le_of_compactSpace (OnePoint E) ⟨C, hC⟩)
      (u.map M) (by
        rw [Ultrafilter.mem_map]
        exact Eventually.of_forall hm)
  have hν' : Tendsto M (u : Filter ℕ) (𝓝 ν) := hν
  let p := ν.comap j
  refine ⟨p, fun φ => ?_⟩
  let F : C(OnePoint E, ℂ) :=
    OnePoint.continuousMapMk φ.toContinuousMap 0
      (by rw [coclosedCompact_eq_cocompact]; exact φ.tendsto_cocompact)
  let F' : BoundedContinuousFunction (OnePoint E) ℂ := BoundedContinuousFunction.mkOfCompact F
  have htt := (FiniteMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).mp hν' F'
  have hleft (k : ℕ) : (∫ t, F' t ∂(M k : Measure (OnePoint E))) =
      ∫ x, a k x • φ x := by
    rw [FiniteMeasure.toMeasure_map, hj.integral_map]
    change (∫ x, φ x ∂(D k : Measure E)) = _
    change (∫ x, φ x ∂(volume.withDensity (fun x => ENNReal.ofReal (a k x)))) = _
    rw [integral_withDensity_eq_integral_toReal_smul₀
      (ha k).aestronglyMeasurable.aemeasurable.ennreal_ofReal
      (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))]
    exact integral_congr_ae (ae_of_all _ (fun x => by simp only [ENNReal.toReal_ofReal (hn k x)]))
  have hright : (∫ t, F' t ∂(ν : Measure (OnePoint E))) =
      ∫ x, φ x ∂(p : Measure E) := by
    change _ = ∫ x, F' (j x) ∂((ν : Measure (OnePoint E)).comap j)
    rw [← hj.integral_map, hj.map_comap]
    symm
    exact setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun t ht => by rw [OnePoint.notMem_range_coe_iff.mp ht]; rfl)
  simpa only [hleft, hright] using htt

private theorem qt (x : ℝ) : max x 0 - max (-x) 0 = x := by
  by_cases h : 0 ≤ x
  · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), sub_zero]
  · rw [max_eq_right (le_of_not_ge h), max_eq_left (by linarith), zero_sub, neg_neg]

private theorem qr (u : Ultrafilter ℕ) (g : ℕ → E → ℂ)
    (hg : ∀ k, Integrable (g k)) {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ k, (∫ x, ‖g k x‖) ≤ C) :
    ∃ p q r s : FiniteMeasure E, ∀ φ : 𝓢(E, ℂ),
      Tendsto (fun k => ∫ x, g k x * φ x) (u : Filter ℕ)
        (𝓝 (qf p q r s φ)) := by
  let a (k : ℕ) (x : E) := max (g k x).re 0
  let b (k : ℕ) (x : E) := max (-(g k x).re) 0
  let c (k : ℕ) (x : E) := max (g k x).im 0
  let d (k : ℕ) (x : E) := max (-(g k x).im) 0
  have an k x : 0 ≤ a k x := le_max_right _ _
  have bn k x : 0 ≤ b k x := le_max_right _ _
  have cn k x : 0 ≤ c k x := le_max_right _ _
  have dn k x : 0 ≤ d k x := le_max_right _ _
  have ab k x : a k x ≤ ‖g k x‖ :=
    max_le ((le_abs_self _).trans (Complex.abs_re_le_norm _)) (norm_nonneg _)
  have bb k x : b k x ≤ ‖g k x‖ :=
    max_le ((neg_le_abs _).trans (Complex.abs_re_le_norm _)) (norm_nonneg _)
  have cb k x : c k x ≤ ‖g k x‖ :=
    max_le ((le_abs_self _).trans (Complex.abs_im_le_norm _)) (norm_nonneg _)
  have db k x : d k x ≤ ‖g k x‖ :=
    max_le ((neg_le_abs _).trans (Complex.abs_im_le_norm _)) (norm_nonneg _)
  have ha k : Integrable (a k) := (hg k).norm.mono'
    ((continuous_id.max continuous_const).comp_aestronglyMeasurable
      ((hg k).aestronglyMeasurable.re))
    (ae_of_all _ (fun x => by simpa only [Real.norm_of_nonneg (an k x)] using ab k x))
  have hb k : Integrable (b k) := (hg k).norm.mono'
    ((continuous_id.max continuous_const).comp_aestronglyMeasurable
      ((hg k).aestronglyMeasurable.re.neg))
    (ae_of_all _ (fun x => by simpa only [Real.norm_of_nonneg (bn k x)] using bb k x))
  have hc k : Integrable (c k) := (hg k).norm.mono'
    ((continuous_id.max continuous_const).comp_aestronglyMeasurable
      ((hg k).aestronglyMeasurable.im))
    (ae_of_all _ (fun x => by simpa only [Real.norm_of_nonneg (cn k x)] using cb k x))
  have hd k : Integrable (d k) := (hg k).norm.mono'
    ((continuous_id.max continuous_const).comp_aestronglyMeasurable
      ((hg k).aestronglyMeasurable.im.neg))
    (ae_of_all _ (fun x => by simpa only [Real.norm_of_nonneg (dn k x)] using db k x))
  obtain ⟨p, hp⟩ := q9 u a ha an hC
    (fun k => (integral_mono (ha k) (hg k).norm (ab k)).trans (hbound k))
  obtain ⟨q, hq⟩ := q9 u b hb bn hC
    (fun k => (integral_mono (hb k) (hg k).norm (bb k)).trans (hbound k))
  obtain ⟨r, hr⟩ := q9 u c hc cn hC
    (fun k => (integral_mono (hc k) (hg k).norm (cb k)).trans (hbound k))
  obtain ⟨s, hs⟩ := q9 u d hd dn hC
    (fun k => (integral_mono (hd k) (hg k).norm (db k)).trans (hbound k))
  refine ⟨p, q, r, s, fun φ => ?_⟩
  refine ((hp φ).sub (hq φ) |>.add (((hr φ).sub (hs φ)).const_mul Complex.I)).congr ?_
  intro k
  have hib {v : E → ℝ} (hv : Integrable v) : Integrable (fun x => v x • φ x) :=
    hv.smul_bdd (SchwartzMap.seminorm ℝ 0 0 φ) φ.continuous.aestronglyMeasurable
      (ae_of_all _ (SchwartzMap.norm_le_seminorm ℝ φ))
  have h₁ : Integrable (fun x => a k x • φ x - b k x • φ x) := (hib (ha k)).sub (hib (hb k))
  have h₂ : Integrable (fun x => c k x • φ x - d k x • φ x) := (hib (hc k)).sub (hib (hd k))
  have h₃ : Integrable (fun x => Complex.I * (c k x • φ x - d k x • φ x)) :=
    h₂.const_mul Complex.I
  rw [← integral_sub (hib (ha k)) (hib (hb k)), ← integral_sub (hib (hc k)) (hib (hd k)),
    ← integral_const_mul, ← integral_add h₁ h₃]
  apply integral_congr_ae
  filter_upwards with x
  change a k x • φ x - b k x • φ x + Complex.I * (c k x • φ x - d k x • φ x) = _
  rw [← sub_smul, ← sub_smul]
  change (max (g k x).re 0 - max (-(g k x).re) 0) • φ x +
    Complex.I * ((max (g k x).im 0 - max (-(g k x).im) 0) • φ x) = _
  rw [qt, qt]
  simp only [Complex.real_smul]
  rw [← mul_assoc, ← add_mul]
  congr 1
  rw [mul_comm Complex.I]
  exact Complex.re_add_im _

set_option maxHeartbeats 1000000 in
private theorem qq {m : E → ℂ} (hm : MemLp m ∞ volume)
    (h : BoundedOnL1 m) : qm m := by
  obtain ⟨C, hC, h⟩ := h
  choose g hg hC' hfg using
    (fun k => h (q1 k) (qe k))
  let u := Ultrafilter.of (atTop : Filter ℕ)
  let g' (k : ℕ) (x : E) := g k (-x)
  have hg' (k) : Integrable (g' k) := (hg k).comp_neg
  have hC'' (k) : (∫ x, ‖g' k x‖) ≤ C := by
    change (∫ x, ‖g k (-x)‖) ≤ C
    rw [integral_neg_eq_self (fun x => ‖g k x‖)]
    simpa only [qo, mul_one] using hC' k
  obtain ⟨p, q, r, s, hlim⟩ := qr u g' hg' hC hC''
  refine ⟨p, q, r, s, fun φ => ?_⟩
  have hf : Integrable (fun ξ => m ξ * (𝓕 φ) ξ) := (𝓕 φ).integrable.mul_of_top_right hm
  have hdom :
      Tendsto (fun k : ℕ => ∫ ξ : E, (𝓕 (q1 (E := E) k) ξ) * (m ξ * (𝓕 φ) ξ))
        atTop (𝓝 (∫ ξ, m ξ * (𝓕 φ) ξ)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun ξ => ‖m ξ * (𝓕 φ) ξ‖)
    · refine Eventually.of_forall (fun k => ?_)
      have hcont : Continuous (fun ξ : E => 𝓕 (q1 (E := E) k) ξ) :=
        VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar continuous_inner
          (qe k)
      exact hcont.aestronglyMeasurable.mul hf.aestronglyMeasurable
    · refine Eventually.of_forall (fun k => ae_of_all _ (fun ξ => ?_))
      rw [norm_mul, qi, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _)]
      apply mul_le_of_le_one_left (norm_nonneg _)
      exact Real.exp_le_one_iff.mpr
        (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (by positivity))
    · exact hf.norm
    · refine ae_of_all _ (fun ξ => ?_)
      have ht := (qj ξ).mul_const (m ξ * (𝓕 φ) ξ)
      rwa [one_mul] at ht
  have heq (k : ℕ) :
      (∫ ξ : E, 𝓕 (q1 (E := E) k) ξ * (m ξ * (𝓕 φ) ξ)) =
        ∫ x, g' k x * φ x := by
    calc
      _ = ∫ ξ, 𝓕 (g k) ξ * (𝓕 φ) ξ := by
        apply integral_congr_ae
        filter_upwards [hfg k] with ξ hx
        rw [hx]
        ring
      _ = ∫ x, g k x * 𝓕 ((𝓕 φ : 𝓢(E, ℂ)) : E → ℂ) x :=
        qz (hg k) (𝓕 φ).integrable
      _ = ∫ x, g k x * φ (-x) := by
        apply integral_congr_ae
        filter_upwards with x
        congr 1
        calc
          _ = (𝓕⁻ ((𝓕 φ : 𝓢(E, ℂ)) : E → ℂ)) (-x) := by
            rw [Real.fourierInv_eq_fourier_neg, neg_neg]
          _ = φ (-x) := by
            rw [← SchwartzMap.fourierInv_coe, FourierTransform.fourierInv_fourier_eq]
      _ = ∫ x, g' k x * φ x := by
        rw [← integral_neg_eq_self (fun x => g k x * φ (-x))]
        simp [g']
  exact tendsto_nhds_unique ((hdom.mono_left (Ultrafilter.of_le _)).congr heq) (hlim φ)

private noncomputable def q0 (p : FiniteMeasure E) : E → ℂ :=
  VectorFourier.fourierIntegral Real.fourierChar (p : Measure E) (innerₗ E) (fun _ => 1)

private noncomputable def q3 (p : FiniteMeasure E) : FiniteMeasure E :=
  p.map (fun x : E => -x)

omit [FiniteDimensional ℝ E] in
private theorem qy (p : FiniteMeasure E) :
    q0 (q3 p) =
      VectorFourier.fourierIntegral Real.fourierChar (p : Measure E) (-innerₗ E)
        (fun _ => 1) := by
  funext y
  have he : MeasurableEmbedding (fun x : E => -x) := (MeasurableEquiv.neg E).measurableEmbedding
  simp only [q0, q3, FiniteMeasure.toMeasure_map,
    VectorFourier.fourierIntegral, he.integral_map, LinearMap.neg_apply, neg_neg,
    innerₗ_apply_apply, inner_neg_left]

private theorem qc (p : FiniteMeasure E) (φ : 𝓢(E, ℂ)) :
    (∫ ξ, q0 (q3 p) ξ * (𝓕 φ) ξ) =
      ∫ x, φ x ∂(p : Measure E) := by
  rw [qy]
  have hs : (-innerₗ E).flip = -innerₗ E := by
    ext x y
    simp [real_inner_comm]
  have ht : Continuous (fun z : E × E => (-innerₗ E) z.1 z.2) := continuous_inner.neg
  have h := VectorFourier.integral_bilin_fourierIntegral_eq_flip (mul ℂ ℂ)
    (L := -innerₗ E) (ν := (volume : Measure E)) Real.continuous_fourierChar ht
    (integrable_const (1 : ℂ) (μ := (p : Measure E))) (𝓕 φ).integrable
  calc
    _ = ∫ x, (𝓕⁻ ((𝓕 φ : 𝓢(E, ℂ)) : E → ℂ)) x ∂(p : Measure E) := by
      change _ = ∫ x, VectorFourier.fourierIntegral Real.fourierChar volume (-innerₗ E)
        (⇑(𝓕 φ : 𝓢(E, ℂ))) x ∂(p : Measure E)
      simpa only [ContinuousLinearMap.mul_apply', hs, one_mul] using h
    _ = _ := by rw [← SchwartzMap.fourierInv_coe, FourierTransform.fourierInv_fourier_eq]

omit [FiniteDimensional ℝ E] in
private theorem q5 (p : FiniteMeasure E) :
    Continuous (q0 p) :=
  VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar continuous_inner
    (integrable_const _)

omit [FiniteDimensional ℝ E] [BorelSpace E] in
private theorem qv (p : FiniteMeasure E) (ξ : E) :
    ‖q0 p ξ‖ ≤ (p : Measure E).real Set.univ := by
  simpa only [q0, norm_one, integral_const, smul_eq_mul, mul_one] using
    (VectorFourier.norm_fourierIntegral_le_integral_norm Real.fourierChar (p : Measure E)
      (innerₗ E) (fun _ => (1 : ℂ)) ξ)

private theorem qs {m : E → ℂ} (hm : MemLp m ∞ volume)
    {p q r s : FiniteMeasure E}
    (h : ∀ φ : 𝓢(E, ℂ), (∫ ξ, m ξ * (𝓕 φ) ξ) = qf p q r s φ) :
    ∀ᵐ ξ ∂(volume : Measure E), m ξ =
      q0 (q3 p) ξ - q0 (q3 q) ξ +
        Complex.I * (q0 (q3 r) ξ - q0 (q3 s) ξ) := by
  let A := q0 (q3 p)
  let B := q0 (q3 q)
  let C := q0 (q3 r)
  let D := q0 (q3 s)
  have hcont : Continuous (fun ξ => A ξ - B ξ + Complex.I * (C ξ - D ξ)) :=
    ((q5 _).sub (q5 _)).add
      (continuous_const.mul ((q5 _).sub (q5 _)))
  change ∀ᵐ ξ ∂(volume : Measure E), m ξ = A ξ - B ξ + Complex.I * (C ξ - D ξ)
  apply ae_eq_of_integral_contDiff_smul_eq (hm.locallyIntegrable (by simp))
    hcont.locallyIntegrable
  intro f hf hfc
  have hc : HasCompactSupport (fun x => (f x : ℂ)) := hfc.comp_left Complex.ofReal_zero
  let ψ := hc.toSchwartzMap (Complex.ofRealCLM.contDiff.comp hf)
  let φ := 𝓕⁻ ψ
  have hh : 𝓕 φ = ψ := FourierTransform.fourier_fourierInv_eq ψ
  have hp' : (∫ ξ, A ξ * ψ ξ) = ∫ x, φ x ∂(p : Measure E) := by
    simpa only [hh] using qc p φ
  have hq' : (∫ ξ, B ξ * ψ ξ) = ∫ x, φ x ∂(q : Measure E) := by
    simpa only [hh] using qc q φ
  have hr' : (∫ ξ, C ξ * ψ ξ) = ∫ x, φ x ∂(r : Measure E) := by
    simpa only [hh] using qc r φ
  have hs' : (∫ ξ, D ξ * ψ ξ) = ∫ x, φ x ∂(s : Measure E) := by
    simpa only [hh] using qc s φ
  have hi (μ : FiniteMeasure E) : Integrable (fun ξ => q0 μ ξ * ψ ξ) :=
    ψ.integrable.bdd_mul (q5 μ).aestronglyMeasurable
      (ae_of_all _ (qv μ))
  have hL : (∫ x, f x • m x) = ∫ x, m x * (𝓕 φ) x := by
    rw [hh]
    apply integral_congr_ae
    exact ae_of_all _ (fun x => by change (f x : ℂ) * m x = m x * (f x : ℂ); ring)
  have hR : (∫ x, f x • (A x - B x + Complex.I * (C x - D x))) =
      (∫ x, A x * ψ x - B x * ψ x + Complex.I * (C x * ψ x - D x * ψ x)) := by
    apply integral_congr_ae
    exact ae_of_all _ (fun x => by
      change (f x : ℂ) * (A x - B x + Complex.I * (C x - D x)) =
        A x * (f x : ℂ) - B x * (f x : ℂ) + Complex.I * (C x * (f x : ℂ) - D x * (f x : ℂ))
      ring)
  have hA : Integrable (fun ξ => A ξ * ψ ξ) := hi _
  have hB : Integrable (fun ξ => B ξ * ψ ξ) := hi _
  have hC : Integrable (fun ξ => C ξ * ψ ξ) := hi _
  have hD : Integrable (fun ξ => D ξ * ψ ξ) := hi _
  have hAB : Integrable (fun x => A x * ψ x - B x * ψ x) := hA.sub hB
  have hCD : Integrable (fun x => Complex.I * (C x * ψ x - D x * ψ x)) :=
    (hC.sub hD).const_mul Complex.I
  rw [hL, h φ, hR, integral_add hAB hCD, integral_const_mul,
    integral_sub hA hB, integral_sub hC hD, hp', hq', hr', hs']
  rfl

private noncomputable def qg (p : FiniteMeasure E) (f : E → ℂ) (x : E) : ℂ :=
  ∫ y, f (x - y) ∂(p : Measure E)

private theorem q8 (p : FiniteMeasure E) {f : E → ℂ}
    (hf : Integrable f) :
    Integrable (fun z : E × E => f (z.1 - z.2)) (volume.prod (p : Measure E)) := by
  simpa only [ContinuousLinearMap.mul_apply', one_mul] using
    (integrable_const (1 : ℂ) (μ := (p : Measure E))).convolution_integrand (mul ℂ ℂ) hf

private theorem q7 (p : FiniteMeasure E) {f : E → ℂ}
    (hf : Integrable f) : Integrable (qg p f) :=
  (q8 p hf).integral_prod_left

private theorem qh (p : FiniteMeasure E) {f : E → ℂ} (hf : Integrable f) :
    (∫ x, ‖qg p f x‖) ≤ (p : Measure E).real Set.univ * (∫ x, ‖f x‖) := by
  have hprod := q8 p hf
  calc
    _ ≤ ∫ x, ∫ y, ‖f (x - y)‖ ∂(p : Measure E) :=
      integral_mono (q7 p hf).norm hprod.integral_norm_prod_left
        (fun _ => norm_integral_le_integral_norm _)
    _ = _ := by
      rw [integral_integral_swap hprod.norm]
      simp_rw [integral_sub_right_eq_self (fun x => ‖f x‖), integral_const, smul_eq_mul]

private theorem qd (p : FiniteMeasure E) {f : E → ℂ} (hf : Integrable f)
    (ξ : E) : 𝓕 (qg p f) ξ = q0 p ξ * 𝓕 f ξ := by
  have hprod := q8 p hf
  have hint : Integrable (fun z : E × E => 𝐞 (-⟪z.1, ξ⟫) • f (z.1 - z.2))
      (volume.prod (p : Measure E)) := by
    refine hprod.mono ?_ (ae_of_all _ (fun _ => by simp))
    have hchar : Continuous (fun z : E × E => 𝐞 (-⟪z.1, ξ⟫)) :=
      Real.continuous_fourierChar.comp (continuous_inner.comp
        (continuous_fst.prodMk continuous_const)).neg
    exact hchar.aestronglyMeasurable.smul hprod.aestronglyMeasurable
  calc
    _ = ∫ x, ∫ y, 𝐞 (-⟪x, ξ⟫) • f (x - y) ∂(p : Measure E) := by
      simp only [Real.fourier_eq, qg, Circle.smul_def, integral_smul]
    _ = ∫ y, 𝓕 (fun x => f (x - y)) ξ ∂(p : Measure E) := integral_integral_swap hint
    _ = ∫ y, (𝐞 (-⟪y, ξ⟫) : ℂ) * 𝓕 f ξ ∂(p : Measure E) := by
      apply integral_congr_ae
      filter_upwards with y
      change VectorFourier.fourierIntegral Real.fourierChar volume (innerₗ E)
        (fun x => f (x - y)) ξ = _ * VectorFourier.fourierIntegral Real.fourierChar volume
          (innerₗ E) f ξ
      simpa only [sub_eq_add_neg, Function.comp_def, innerₗ_apply_apply, inner_neg_left,
        Circle.smul_def, smul_eq_mul] using
        congrFun (VectorFourier.fourierIntegral_comp_add_right Real.fourierChar volume
          (innerₗ E) f (-y)) ξ
    _ = _ := by
      rw [integral_mul_const]
      simp only [q0, VectorFourier.fourierIntegral, innerₗ_apply_apply, Circle.smul_def, smul_eq_mul, mul_one]

private theorem qx {f g : E → ℂ} (hf : Integrable f) (hg : Integrable g) (ξ : E) :
    𝓕 (fun x => f x - g x) ξ = 𝓕 f ξ - 𝓕 g ξ := by
  simp only [Real.fourier_eq, smul_sub]
  exact integral_sub ((Real.fourierIntegral_convergent_iff ξ).2 hf)
    ((Real.fourierIntegral_convergent_iff ξ).2 hg)

private theorem qB {f g : E → ℂ} (hf : Integrable f) (hg : Integrable g) (ξ : E) :
    𝓕 (fun x => f x + g x) ξ = 𝓕 f ξ + 𝓕 g ξ := by
  simp only [Real.fourier_eq, smul_add]
  exact integral_add ((Real.fourierIntegral_convergent_iff ξ).2 hf)
    ((Real.fourierIntegral_convergent_iff ξ).2 hg)

private theorem qp {m : E → ℂ} (hm : MemLp m ∞ volume)
    (h : qm m) : BoundedOnL1 m := by
  obtain ⟨p, q, r, s, h⟩ := h
  have hfreq := qs hm h
  let P := q3 p
  let Q := q3 q
  let R := q3 r
  let S := q3 s
  let mass (t : FiniteMeasure E) := (t : Measure E).real Set.univ
  refine ⟨mass P + mass Q + mass R + mass S, by dsimp [mass]; positivity, fun f hf => ?_⟩
  let a := qg P f
  let b := qg Q f
  let c := qg R f
  let d := qg S f
  let g := fun x => a x - b x + Complex.I * (c x - d x)
  have ha : Integrable a := q7 P hf
  have hb : Integrable b := q7 Q hf
  have hc : Integrable c := q7 R hf
  have hd : Integrable d := q7 S hf
  have hg : Integrable g := (ha.sub hb).add ((hc.sub hd).const_mul _)
  refine ⟨g, hg, ?_, ?_⟩
  · calc
      (∫ x, ‖g x‖) ≤ ∫ x, ‖a x‖ + ‖b x‖ + (‖c x‖ + ‖d x‖) := by
        apply integral_mono hg.norm ((ha.norm.add hb.norm).add (hc.norm.add hd.norm))
        intro x
        unfold g
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul, Complex.norm_I, one_mul]
        exact add_le_add (norm_sub_le _ _) (norm_sub_le _ _)
      _ = (∫ x, ‖a x‖) + (∫ x, ‖b x‖) + ((∫ x, ‖c x‖) + (∫ x, ‖d x‖)) := by
        have hab : Integrable (fun x => ‖a x‖ + ‖b x‖) := ha.norm.add hb.norm
        have hcd : Integrable (fun x => ‖c x‖ + ‖d x‖) := hc.norm.add hd.norm
        rw [integral_add hab hcd, integral_add ha.norm hb.norm, integral_add hc.norm hd.norm]
      _ ≤ (mass P + mass Q + mass R + mass S) * (∫ x, ‖f x‖) := by
        simp only [add_mul]
        exact add_le_add (add_le_add (qh P hf) (qh Q hf))
          (add_le_add (qh R hf) (qh S hf)) |>.trans_eq (by ring)
  · filter_upwards [hfreq] with ξ hξ
    change m ξ = q0 P ξ - q0 Q ξ +
      Complex.I * (q0 R ξ - q0 S ξ) at hξ
    unfold g
    have hab : Integrable (fun x => a x - b x) := ha.sub hb
    have hcd : Integrable (fun x => Complex.I * (c x - d x)) := (hc.sub hd).const_mul _
    rw [qB hab hcd, qx ha hb]
    have hI : 𝓕 (fun x => Complex.I * (c x - d x)) ξ =
        Complex.I * 𝓕 (fun x => c x - d x) ξ :=
      congrFun (VectorFourier.fourierIntegral_const_smul Real.fourierChar volume
        (innerₗ E) (fun x => c x - d x) Complex.I) ξ
    rw [hI, qx hc hd]
    change 𝓕 (qg P f) ξ - 𝓕 (qg Q f) ξ +
        Complex.I * (𝓕 (qg R f) ξ - 𝓕 (qg S f) ξ) = _
    rw [qd P hf, qd Q hf, qd R hf,
      qd S hf, hξ]
    ring

private noncomputable def q2 (p : FiniteMeasure E) (z : ℂ) : ComplexMeasure E :=
  (p : Measure E).withDensityᵥ (fun _ => z)

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
private theorem qa (p : FiniteMeasure E) (z : ℂ) {A : Set E}
    (hA : MeasurableSet A) : q2 p z A = ((p : Measure E).real A : ℂ) * z := by
  rw [q2, withDensityᵥ_apply (integrable_const _) hA, setIntegral_const]
  rfl

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
private theorem q4 (p : FiniteMeasure E) {z : ℂ} (hz : ‖z‖ = 1) :
    (q2 p z).variation = (p : Measure E) := by
  rw [q2, Measure.variation_withDensityᵥ (integrable_const _)]
  have h : (fun _ : E => ‖z‖ₑ) = (1 : E → ℝ≥0∞) := by
    funext x
    rw [← ofReal_norm, hz]
    simp
  rw [h, withDensity_one]

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
private theorem qb (p : FiniteMeasure E) {z : ℂ} (hz : ‖z‖ = 1)
    {f : E → ℂ} (hf : Integrable f (p : Measure E)) :
    (q2 p z).integral f (mul ℝ ℂ) = z * ∫ x, f x ∂(p : Measure E) := by
  let μ := q2 p z
  have hv : μ.variation = (p : Measure E) := q4 p hz
  let : IsFiniteMeasure μ.variation := by rw [hv]; infer_instance
  have hi {g : E → ℂ} (hg : Integrable g (p : Measure E)) : μ.Integrable g := by
    rwa [VectorMeasure.Integrable, hv]
  apply hf.induction (P := fun g => μ.integral g (mul ℝ ℂ) = z * ∫ x, g x ∂(p : Measure E))
  · intro c A hA _
    have hval : μ A = ((p : Measure E).real A : ℂ) * z := qa p z hA
    rw [VectorMeasure.integral_indicator_const c hA,
      MeasureTheory.integral_indicator_const c hA, hval]
    simp only [ContinuousLinearMap.mul_apply', Complex.real_smul]
    ring
  · intro f₁ f₂ _ h₁ h₂ eq₁ eq₂
    rw [VectorMeasure.integral_add (hi h₁) (hi h₂), integral_add' h₁ h₂, eq₁, eq₂, mul_add]
  · have h₁ : Continuous (fun g : E →₁[(p : Measure E)] ℂ => μ.integral g (mul ℝ ℂ)) := by
      rw [← hv]
      exact VectorMeasure.continuous_integral
    exact isClosed_eq h₁ (continuous_const.mul MeasureTheory.continuous_integral)
  · intro f₁ f₂ heq _ he
    have he' : f₁ =ᵐ[μ.variation] f₂ := by rwa [hv]
    rw [← VectorMeasure.integral_congr_ae he', ← integral_congr_ae heq]
    exact he

private noncomputable def ql (p q r s : FiniteMeasure E) : ComplexMeasure E :=
  (q2 p 1 - q2 q 1) + (q2 r Complex.I - q2 s Complex.I)

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
private theorem qw (p q r s : FiniteMeasure E) :
    IsFiniteMeasure (ql p q r s).variation := by
  have h₁ : (q2 p 1 - q2 q 1).variation ≤
      (p : Measure E) + (q : Measure E) := by
    simpa only [q4 p norm_one, q4 q norm_one]
      using (VectorMeasure.variation_sub_le (μ := q2 p 1) (ν := q2 q 1))
  have h₂ : (q2 r Complex.I - q2 s Complex.I).variation ≤
      (r : Measure E) + (s : Measure E) := by
    simpa only [q4 r Complex.norm_I, q4 s Complex.norm_I]
      using (VectorMeasure.variation_sub_le (μ := q2 r Complex.I)
        (ν := q2 s Complex.I))
  have h₃ : (ql p q r s).variation ≤
      ((p : Measure E) + (q : Measure E)) + ((r : Measure E) + (s : Measure E)) :=
    VectorMeasure.variation_add_le.trans (add_le_add h₁ h₂)
  exact ⟨(h₃ Set.univ).trans_lt (measure_lt_top _ _)⟩

omit [FiniteDimensional ℝ E] in
private theorem qn (p q r s : FiniteMeasure E) (φ : 𝓢(E, ℂ)) :
    (ql p q r s).integral φ (mul ℝ ℂ) = qf p q r s φ := by
  have hf (t : FiniteMeasure E) : Integrable (⇑φ) (t : Measure E) :=
    Integrable.of_bound φ.continuous.aestronglyMeasurable (SchwartzMap.seminorm ℝ 0 0 φ)
      (ae_of_all _ (SchwartzMap.norm_le_seminorm ℝ φ))
  have hi (t : FiniteMeasure E) {z : ℂ} (hz : ‖z‖ = 1) : (q2 t z).Integrable (⇑φ) := by
    rw [VectorMeasure.Integrable, q4 t hz]
    exact hf t
  have hp := hi p (norm_one : ‖(1 : ℂ)‖ = 1)
  have hq := hi q (norm_one : ‖(1 : ℂ)‖ = 1)
  have hr := hi r Complex.norm_I
  have hs := hi s Complex.norm_I
  rw [ql, VectorMeasure.integral_add_vectorMeasure (hp.sub_vectorMeasure hq)
    (hr.sub_vectorMeasure hs), VectorMeasure.integral_sub_vectorMeasure hp hq,
    VectorMeasure.integral_sub_vectorMeasure hr hs, qb p norm_one (hf p),
    qb q norm_one (hf q), qb r Complex.norm_I (hf r),
    qb s Complex.norm_I (hf s), qf]
  ring

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
private theorem qA (μ : ComplexMeasure E) :
    ∃ p q r s : FiniteMeasure E, μ = ql p q r s := by
  let P := (ComplexMeasure.re μ).toJordanDecomposition
  let Q := (ComplexMeasure.im μ).toJordanDecomposition
  let p : FiniteMeasure E := ⟨P.posPart, inferInstance⟩
  let q : FiniteMeasure E := ⟨P.negPart, inferInstance⟩
  let r : FiniteMeasure E := ⟨Q.posPart, inferInstance⟩
  let s : FiniteMeasure E := ⟨Q.negPart, inferInstance⟩
  refine ⟨p, q, r, s, ?_⟩
  ext1 A hA
  have hr : (μ A).re = P.posPart.real A - P.negPart.real A :=
    (ComplexMeasure.re μ).apply_eq_posPart_real_sub_negPart_real hA
  have hi : (μ A).im = Q.posPart.real A - Q.negPart.real A :=
    (ComplexMeasure.im μ).apply_eq_posPart_real_sub_negPart_real hA
  change μ A = (ql p q r s) A
  simp only [ql, add_apply, sub_apply]
  rw [qa p 1 hA, qa q 1 hA,
    qa r Complex.I hA, qa s Complex.I hA]
  apply Complex.ext
  · simpa [p, q, Complex.mul_re] using hr
  · simpa [r, s, Complex.mul_im] using hi

private theorem qu {m : E → ℂ} :
    FourierIsFiniteMeasure m ↔ qm m := by
  constructor
  · rintro ⟨μ, -, hμ⟩
    obtain ⟨p, q, r, s, rfl⟩ := qA μ
    exact ⟨p, q, r, s, fun φ => (hμ φ).trans (qn p q r s φ)⟩
  · rintro ⟨p, q, r, s, h⟩
    exact ⟨ql p q r s, qw p q r s,
      fun φ => (h φ).trans (qn p q r s φ).symm⟩

end Mo462741Proof

theorem OMA.solution : type_of% @OMA.S_mo_462741.main := by
  intro n hn m hm
  exact (Iff.intro (Mo462741Proof.qq hm)
    (Mo462741Proof.qp hm)).trans Mo462741Proof.qu.symm
