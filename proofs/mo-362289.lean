import OMAStatements.S_mo_362289

open MeasureTheory Set Filter ProbabilityTheory
open scoped ENNReal Topology ContDiff

namespace OMA.Mo362289

noncomputable def density (x : ℝ) : ℝ :=
  if 0 < x ∧ x < 1 then (Real.pi * Real.sqrt (x * (1 - x)))⁻¹ else 0

noncomputable def law : Measure ℝ := volume.withDensity fun x => ENNReal.ofReal (density x)

lemma density_nonneg (x : ℝ) : 0 ≤ density x := by
  unfold density
  split <;> positivity

lemma density_beta (x : ℝ) : density x = betaPDFReal (1/2) (1/2) x := by
  have hb : beta (1/2) (1/2) = Real.pi := by
    rw [beta, show (1/2:ℝ) + 1/2 = 1 by norm_num, Real.Gamma_one,
      Real.Gamma_one_half_eq, div_one, Real.mul_self_sqrt Real.pi_pos.le]
  rw [density, betaPDFReal, hb]
  split_ifs with h
  · rw [show (1/2 : ℝ) - 1 = -(1/2) by norm_num,
      Real.rpow_neg h.1.le, Real.rpow_neg (sub_nonneg.mpr h.2.le),
      ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow,
      Real.sqrt_mul h.1.le]
    ring
  · rfl

lemma measurable_density : Measurable density := by
  have h : density = betaPDFReal (1/2) (1/2) := funext density_beta
  rw [h]
  exact measurable_betaPDFReal _ _

instance : IsProbabilityMeasure law := by
  constructor
  rw [law, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  simp_rw [density_beta]
  exact lintegral_betaPDF_eq_one (by norm_num) (by norm_num)

lemma law_support : ∀ᵐ y ∂law, y ∈ Icc (0:ℝ) 1 := by
  rw [ae_iff, law]
  change (volume.withDensity _) (Icc (0:ℝ) 1)ᶜ = 0
  rw [withDensity_apply _ measurableSet_Icc.compl]
  apply setLIntegral_eq_zero measurableSet_Icc.compl
  intro y hy
  have hh : ¬ (0 < y ∧ y < 1) := fun h => hy ⟨h.1.le,h.2.le⟩
  simp [density, hh]

lemma law_reflect : MeasurePreserving (fun y : ℝ => 1 - y) law law := by
  have hm : MeasurePreserving (fun y : ℝ => 1 - y) volume volume :=
    (volume : Measure ℝ).measurePreserving_sub_left 1
  refine ⟨hm.measurable, ?_⟩
  have hd (y : ℝ) : density (1-y) = density y := by
    unfold density
    have he : (0 < 1-y ∧ 1-y < 1) ↔ (0 < y ∧ y < 1) := by
      constructor <;> intro ⟨h₁,h₂⟩ <;> constructor <;> linarith
    by_cases h : 0 < y ∧ y < 1
    · rw [if_pos (he.mpr h), if_pos h]
      rw [show (1-y)*(1-(1-y)) = y*(1-y) by ring]
    · rw [if_neg (mt he.mp h), if_neg h]
  apply Measure.ext
  intro s hs
  rw [Measure.map_apply hm.measurable hs, law, withDensity_apply _ hs,
    withDensity_apply _ (hm.measurable hs), ← lintegral_indicator hs,
    ← lintegral_indicator (hm.measurable hs),
    ← hm.lintegral_comp (measurable_density.ennreal_ofReal.indicator hs)]
  congr 1
  funext y
  by_cases h : 1-y ∈ s <;> simp [h, hd]

-- The conditional density given the second summand's input.
noncomputable def kernel (t y : ℝ) : ℝ := (4/3) * density ((4*t-y)/3)

noncomputable def densityENN (t : ℝ) : ℝ≥0∞ := ∫⁻ y, ENNReal.ofReal (kernel t y) ∂law

noncomputable def averageLaw : Measure ℝ :=
  (law.prod law).map (fun xy => (3/4)*xy.1 + (1/4)*xy.2)

lemma kernel_nonneg (t y : ℝ) : 0 ≤ kernel t y := by
  exact mul_nonneg (by norm_num) (density_nonneg _)

lemma measurable_kernel : Measurable (fun z : ℝ × ℝ => kernel z.1 z.2) := by
  unfold kernel
  exact ((measurable_density.comp (by fun_prop)).const_mul _)

lemma affine_change (y : ℝ) :
    Measure.map (fun x : ℝ => (3/4)*x + (1/4)*y) volume =
      ENNReal.ofReal (4/3 : ℝ) • (volume : Measure ℝ) := by
  have h₁ : Measurable (fun x : ℝ => (3/4)*x) := by fun_prop
  have h₂ : Measurable (fun x : ℝ => x + (1/4)*y) := by fun_prop
  rw [show (fun x : ℝ => (3/4)*x + (1/4)*y) =
      (fun x : ℝ => x + (1/4)*y) ∘ (fun x : ℝ => (3/4)*x) from rfl,
    ← Measure.map_map h₂ h₁, Real.map_volume_mul_left (by norm_num),
    Measure.map_smul, (measurePreserving_add_right volume ((1/4)*y)).map_eq]
  norm_num

lemma lintegral_affine_kernel {s : Set ℝ} (hs : MeasurableSet s) (y : ℝ) :
    (∫⁻ x, s.indicator (fun _ : ℝ => (1 : ℝ≥0∞)) ((3/4)*x+(1/4)*y) ∂law) =
      ∫⁻ t, s.indicator (fun t => ENNReal.ofReal (kernel t y)) t ∂volume := by
  let f : ℝ → ℝ := fun x => (3/4)*x + (1/4)*y
  let g : ℝ → ℝ≥0∞ := s.indicator (fun t => ENNReal.ofReal (density ((4*t-y)/3)))
  have hf : Measurable f := by dsimp [f]; fun_prop
  have hg : Measurable g :=
    ((measurable_density.comp (by fun_prop)).ennreal_ofReal).indicator hs
  have hmeas : Measurable (fun x => s.indicator (fun _ : ℝ => (1 : ℝ≥0∞)) (f x)) :=
    (measurable_const.indicator hs).comp hf
  have he (x : ℝ) : ENNReal.ofReal (density x) * s.indicator (fun _ : ℝ => (1 : ℝ≥0∞)) (f x) = g (f x) := by
    have hx : (4 * f x - y) / 3 = x := by dsimp [f]; ring
    by_cases h : f x ∈ s <;> simp [g, h, hx]
  have hu : (∫⁻ x, s.indicator (fun _ : ℝ => (1 : ℝ≥0∞)) (f x) ∂law) =
      ∫⁻ x, g (f x) :=
    (lintegral_withDensity_eq_lintegral_mul volume measurable_density.ennreal_ofReal hmeas).trans
      (lintegral_congr he)
  rw [hu, ← lintegral_map hg hf, show Measure.map f volume = _ from affine_change y,
    lintegral_smul_measure, smul_eq_mul, ← lintegral_const_mul _ hg]
  apply lintegral_congr
  intro t
  by_cases h : t ∈ s
  · simp [g, h, kernel, ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 4/3)]
  · simp [g, h]

lemma measurable_swapped_kernel : Measurable (fun z : ℝ × ℝ => kernel z.2 z.1) := by
  unfold kernel
  have h : Measurable (fun z : ℝ × ℝ => (4*z.2-z.1)/3) := by fun_prop
  exact (measurable_density.comp h).const_mul _

lemma measurable_indicator_kernel {s : Set ℝ} (hs : MeasurableSet s) :
    Measurable (fun z : ℝ × ℝ =>
      s.indicator (fun t => ENNReal.ofReal (kernel t z.1)) z.2) := by
  let g : ℝ × ℝ → ℝ≥0∞ := fun z => ENNReal.ofReal (kernel z.2 z.1)
  have hg : Measurable g := measurable_swapped_kernel.ennreal_ofReal
  have hset : MeasurableSet (Prod.snd ⁻¹' s : Set (ℝ × ℝ)) := measurable_snd hs
  have heq : (fun z : ℝ × ℝ => s.indicator (fun t => ENNReal.ofReal (kernel t z.1)) z.2) =
      (Prod.snd ⁻¹' s).indicator g := by
    funext z
    by_cases h : z.2 ∈ s
    · rw [indicator_of_mem h, indicator_of_mem (show z ∈ Prod.snd ⁻¹' s from h)]
    · rw [indicator_of_notMem h, indicator_of_notMem (show z ∉ Prod.snd ⁻¹' s from h)]
  rw [heq]
  exact hg.indicator hset

lemma swap_kernel_integrals {s : Set ℝ} (hs : MeasurableSet s) :
    (∫⁻ y, ∫⁻ t, s.indicator (fun t => ENNReal.ofReal (kernel t y)) t ∂volume ∂law) =
    ∫⁻ t, ∫⁻ y, s.indicator (fun t => ENNReal.ofReal (kernel t y)) t ∂law ∂volume :=
  lintegral_lintegral_swap (μ := law) (ν := (volume : Measure ℝ))
    (f := fun y t => s.indicator (fun x => ENNReal.ofReal (kernel x y)) t)
    (measurable_indicator_kernel hs).aemeasurable

lemma averageLaw_eq : averageLaw = volume.withDensity densityENN := by
  have hm : Measurable (fun xy : ℝ × ℝ => (3/4)*xy.1 + (1/4)*xy.2) := by fun_prop
  apply Measure.ext
  intro s hs
  rw [averageLaw, ← lintegral_indicator_fun_one hs, lintegral_map (measurable_const.indicator hs) hm,
    withDensity_apply _ hs, ← lintegral_indicator hs]
  rw [lintegral_prod_symm (fun xy : ℝ × ℝ =>
    s.indicator (fun _ : ℝ => (1 : ℝ≥0∞)) ((3/4)*xy.1 + (1/4)*xy.2))
    ((measurable_const.indicator hs).comp hm).aemeasurable]
  calc
    _ = ∫⁻ y, ∫⁻ t, s.indicator (fun t => ENNReal.ofReal (kernel t y)) t ∂volume ∂law := by
      exact lintegral_congr (lintegral_affine_kernel hs)
    _ = ∫⁻ t, ∫⁻ y, s.indicator (fun t => ENNReal.ofReal (kernel t y)) t ∂law ∂volume :=
      swap_kernel_integrals hs
    _ = _ := by
      apply lintegral_congr
      intro t
      by_cases h : t ∈ s <;> simp [densityENN, h]

noncomputable def avgDensity (t : ℝ) : ℝ := (densityENN t).toReal

lemma avgDensity_nonneg (t : ℝ) : 0 ≤ avgDensity t := ENNReal.toReal_nonneg

lemma avgDensity_law : averageLaw = volume.withDensity (fun t => ENNReal.ofReal (avgDensity t)) := by
  rw [averageLaw_eq]
  apply withDensity_congr_ae
  have hfin : (∫⁻ t, densityENN t) < ⊤ := by
    rw [← Measure.restrict_univ (μ := (volume : Measure ℝ)),
      ← withDensity_apply _ MeasurableSet.univ, ← averageLaw_eq]
    unfold averageLaw
    rw [Measure.map_apply (by fun_prop) MeasurableSet.univ, preimage_univ, measure_univ]
    exact ENNReal.one_lt_top
  have hmeas : Measurable densityENN := by
    unfold densityENN
    apply Measurable.lintegral_prod_right
    exact measurable_kernel.ennreal_ofReal
  filter_upwards [ae_lt_top hmeas hfin.ne] with t ht
  exact (ENNReal.ofReal_toReal ht.ne).symm

-- The kernel is smooth on a common midpoint neighborhood for every input in the support.
noncomputable def rad (z : ℝ) : ℝ := 9/4-z^2
noncomputable def base (z : ℝ) : ℝ := (4/Real.pi) / Real.sqrt (rad z)
noncomputable def base' (z : ℝ) : ℝ := base z * z / rad z
noncomputable def base'' (z : ℝ) : ℝ := base z / rad z + 3 * base z * z^2 / (rad z)^2

noncomputable def window : Set ℝ := Ioo (3/8) (5/8)
noncomputable def argument (t y : ℝ) : ℝ := 4*t-y-3/2

lemma argument_mem {t y : ℝ} (ht : t ∈ window) (hy : y ∈ Icc (0:ℝ) 1) :
    argument t y ∈ Icc (-1:ℝ) 1 := by
  have ht' : 3/8 < t ∧ t < 5/8 := ht
  unfold argument
  exact ⟨by linarith [ht'.1, hy.2], by linarith [ht'.2, hy.1]⟩

lemma rad_pos {z : ℝ} (hz : z ∈ Icc (-1:ℝ) 1) : 0 < rad z := by
  have h := mul_nonneg (sub_nonneg.mpr hz.2) (show 0 ≤ 1+z by linarith [hz.1])
  unfold rad
  nlinarith

lemma base_pos {z : ℝ} (hz : z ∈ Icc (-1:ℝ) 1) : 0 < base z :=
  div_pos (div_pos (by norm_num) Real.pi_pos) (Real.sqrt_pos.2 (rad_pos hz))

lemma hasDerivAt_rad (z : ℝ) : HasDerivAt rad (-2*z) z := by
  convert (hasDerivAt_const z (9/4:ℝ)).sub ((hasDerivAt_id z).pow 2) using 1 <;> try rfl
  simp only [id_eq]
  ring

lemma hasDerivAt_base {z : ℝ} (hz : z ∈ Icc (-1:ℝ) 1) :
    HasDerivAt base (base' z) z := by
  have hr := rad_pos hz
  have hs := Real.sqrt_pos.2 hr
  have he := Real.sq_sqrt hr.le
  convert (hasDerivAt_const z (4/Real.pi)).div ((hasDerivAt_rad z).sqrt hr.ne') hs.ne' using 1 <;> try rfl
  unfold base' base
  field_simp
  linear_combination (4*z) * he

lemma hasDerivAt_base' {z : ℝ} (hz : z ∈ Icc (-1:ℝ) 1) :
    HasDerivAt base' (base'' z) z := by
  convert (((hasDerivAt_base hz).mul (hasDerivAt_id z)).div (hasDerivAt_rad z)
    (rad_pos hz).ne') using 1 <;> try rfl
  unfold base'' base'
  simp only [id_eq, Pi.mul_apply]
  field_simp [(rad_pos hz).ne']
  ring

lemma base''_continuous : ContinuousOn base'' (Icc (-1:ℝ) 1) := by
  have hr : Continuous rad := by unfold rad; fun_prop
  have hb : ContinuousOn base (Icc (-1:ℝ) 1) := by
    intro z hz
    exact (hasDerivAt_base hz).continuousAt.continuousWithinAt
  unfold base''
  exact (hb.div hr.continuousOn fun z hz => (rad_pos hz).ne').add
    (((continuousOn_const.mul hb).mul (continuousOn_id.pow 2)).div
      (hr.continuousOn.pow 2) fun z hz => pow_ne_zero _ (rad_pos hz).ne')

lemma kernel_eq_base {t y : ℝ} (ht : t ∈ window) (hy : y ∈ Icc (0:ℝ) 1) :
    kernel t y = base (argument t y) := by
  have hz := argument_mem ht hy
  have hz₁ : -1 ≤ argument t y := hz.1
  have hz₂ : argument t y ≤ 1 := hz.2
  have h : 0 < (4*t-y)/3 ∧ (4*t-y)/3 < 1 := by
    unfold argument at hz₁ hz₂
    constructor <;> linarith
  have he : ((4*t-y)/3)*(1-(4*t-y)/3) = rad (argument t y) * (1/9) := by
    unfold rad argument
    ring
  have hs : Real.sqrt (1/9:ℝ) = 1/3 := by
    rw [show (1/9:ℝ) = (1/3:ℝ)^2 by norm_num, Real.sqrt_sq (by norm_num)]
  unfold kernel density base
  rw [if_pos h, he, Real.sqrt_mul (rad_pos hz).le, hs]
  have hp := Real.pi_ne_zero
  have hr := (Real.sqrt_pos.2 (rad_pos hz)).ne'
  field_simp

lemma hasDerivAt_argument (t y : ℝ) : HasDerivAt (fun x => argument x y) 4 t := by
  have h : HasDerivAt (fun x : ℝ => 4*x) 4 t := by
    simpa only [id_eq, mul_one] using (hasDerivAt_id t).const_mul (4:ℝ)
  exact (h.sub_const y).sub_const (3/2)

lemma integrals_of_base {g : ℝ → ℝ} (hm : Measurable g)
    (hc : ContinuousOn g (Icc (-1:ℝ) 1)) :
    (∀ t ∈ window, Integrable (fun y => g (argument t y)) law) ∧
    ContinuousOn (fun t => ∫ y, g (argument t y) ∂law) window := by
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  have hm' (t : ℝ) : AEStronglyMeasurable (fun y => g (argument t y)) law :=
    (hm.comp (by unfold argument; fun_prop)).aestronglyMeasurable
  have hb (t : ℝ) (ht : t ∈ window) : ∀ᵐ y ∂law, ‖g (argument t y)‖ ≤ C :=
    law_support.mono fun y hy => hC _ (argument_mem ht hy)
  refine ⟨fun t ht => Integrable.mono' (integrable_const C) (hm' t) (hb t ht), ?_⟩
  refine continuousOn_of_dominated (fun t _ => hm' t) hb (integrable_const C) ?_
  filter_upwards [law_support] with y hy
  exact hc.comp (by unfold argument; fun_prop) (fun t ht => argument_mem ht hy)

lemma integral_hasDerivAt {g g' : ℝ → ℝ} (hm : Measurable g) (hm' : Measurable g')
    (hc : ContinuousOn g (Icc (-1:ℝ) 1)) (hc' : ContinuousOn g' (Icc (-1:ℝ) 1))
    (hd : ∀ z ∈ Icc (-1:ℝ) 1, HasDerivAt g (g' z) z)
    {t : ℝ} (ht : t ∈ window) :
    HasDerivAt (fun x => ∫ y, g (argument x y) ∂law)
      (4 * ∫ y, g' (argument t y) ∂law) t := by
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hc'
  have hn : window ∈ 𝓝 t := isOpen_Ioo.mem_nhds ht
  have hmeas (x : ℝ) : Measurable (fun y => argument x y) := by unfold argument; fun_prop
  have h' := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := law) (F := fun x y => g (argument x y)) (F' := fun x y => 4 * g' (argument x y))
    (bound := fun _ => 4*C) hn
    (Eventually.of_forall fun x => (hm.comp (hmeas x)).aestronglyMeasurable)
    ((integrals_of_base hm hc).1 t ht)
    (((hm'.comp (hmeas t)).const_mul _).aestronglyMeasurable)
    (law_support.mono fun y hy x hx => by
      rw [norm_mul, Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 4)]
      exact mul_le_mul_of_nonneg_left (hC _ (argument_mem hx hy)) (by norm_num))
    (integrable_const _)
    (law_support.mono fun y hy x hx => by
      simpa only [Function.comp_def, mul_comm] using
        (hd _ (argument_mem hx hy)).comp x (hasDerivAt_argument x y))
  simpa only [integral_const_mul] using h'.2

lemma measurable_base : Measurable base := by unfold base rad; fun_prop
lemma measurable_base' : Measurable base' := by unfold base' base rad; fun_prop
lemma measurable_base'' : Measurable base'' := by unfold base'' base rad; fun_prop

lemma continuous_base : ContinuousOn base (Icc (-1:ℝ) 1) :=
  fun _ hz => (hasDerivAt_base hz).continuousAt.continuousWithinAt
lemma continuous_base' : ContinuousOn base' (Icc (-1:ℝ) 1) :=
  fun _ hz => (hasDerivAt_base' hz).continuousAt.continuousWithinAt

noncomputable def localDensity (t : ℝ) : ℝ := ∫ y, base (argument t y) ∂law
noncomputable def localFirst (t : ℝ) : ℝ := 4 * ∫ y, base' (argument t y) ∂law
noncomputable def localSecond (t : ℝ) : ℝ := 16 * ∫ y, base'' (argument t y) ∂law

lemma localDensity_eq {t : ℝ} (ht : t ∈ window) : avgDensity t = localDensity t := by
  unfold avgDensity densityENN localDensity
  rw [lintegral_congr_ae (law_support.mono fun y hy =>
    congrArg ENNReal.ofReal (kernel_eq_base ht hy)),
    ← ofReal_integral_eq_lintegral_ofReal ((integrals_of_base measurable_base continuous_base).1 t ht)
      (law_support.mono fun y hy => (base_pos (argument_mem ht hy)).le),
    ENNReal.toReal_ofReal (integral_nonneg_of_ae (law_support.mono fun y hy =>
      (base_pos (argument_mem ht hy)).le))]

lemma localDensity_deriv {t : ℝ} (ht : t ∈ window) :
    HasDerivAt localDensity (localFirst t) t :=
  integral_hasDerivAt measurable_base measurable_base' continuous_base continuous_base'
    (fun _ => hasDerivAt_base) ht

lemma localFirst_deriv {t : ℝ} (ht : t ∈ window) :
    HasDerivAt localFirst (localSecond t) t := by
  convert (integral_hasDerivAt measurable_base' measurable_base'' continuous_base'
    base''_continuous (fun _ => hasDerivAt_base') ht).const_mul 4 using 1 <;> try rfl
  unfold localSecond
  ring

lemma localDensity_smooth : ContDiffOn ℝ 2 localDensity window := by
  have ho : IsOpen window := isOpen_Ioo
  rw [show (2:ℕ∞ω) = 1+1 by rfl, contDiffOn_succ_iff_deriv_of_isOpen ho]
  refine ⟨fun x hx => (localDensity_deriv hx).differentiableAt.differentiableWithinAt, by simp, ?_⟩
  apply ContDiffOn.congr (f := localFirst) _ (fun x hx => (localDensity_deriv hx).deriv)
  rw [show (1:ℕ∞ω) = 0+1 by rfl, contDiffOn_succ_iff_deriv_of_isOpen ho]
  refine ⟨fun x hx => (localFirst_deriv hx).differentiableAt.differentiableWithinAt, by simp, ?_⟩
  apply ContDiffOn.congr (f := localSecond) _ (fun x hx => (localFirst_deriv hx).deriv)
  exact contDiffOn_zero.mpr (continuousOn_const.mul
    (integrals_of_base measurable_base'' base''_continuous).2)

lemma midpoint_mem : (1/2:ℝ) ∈ window := by
  change (3/8:ℝ) < 1/2 ∧ (1/2:ℝ) < 5/8
  norm_num

lemma localDensity_pos : 0 < localDensity (1/2) := by
  have hp := law_support.mono fun y hy => base_pos (argument_mem midpoint_mem hy)
  unfold localDensity
  rw [integral_pos_iff_support_of_nonneg_ae (hp.mono fun _ h => h.le)
    ((integrals_of_base measurable_base continuous_base).1 _ midpoint_mem)]
  have hfull : Function.support (fun y => base (argument (1/2) y)) =ᵐ[law] univ :=
    ae_eq_univ.mpr (hp.mono fun _ h => h.ne')
  rw [measure_congr hfull, measure_univ]
  exact zero_lt_one

lemma localFirst_zero : localFirst (1/2) = 0 := by
  have hodd (z : ℝ) : base' (-z) = -base' z := by
    unfold base' base rad
    rw [neg_sq, mul_neg, neg_div]
  have hr (y : ℝ) : argument (1/2) (1-y) = -argument (1/2) y := by
    unfold argument
    ring
  have hm : Measurable (fun y => base' (argument (1/2) y)) :=
    measurable_base'.comp (by unfold argument; fun_prop)
  have he := integral_map (μ := law) law_reflect.measurable.aemeasurable hm.aestronglyMeasurable
  rw [law_reflect.map_eq] at he
  simp only [hr, hodd, integral_neg] at he
  unfold localFirst
  linarith

lemma localSecond_ge : (64/9) * localDensity (1/2) ≤ localSecond (1/2) := by
  unfold localDensity localSecond
  rw [← integral_const_mul, ← integral_const_mul]
  refine integral_mono_ae (((integrals_of_base measurable_base continuous_base).1
    _ midpoint_mem).const_mul _) (((integrals_of_base measurable_base'' base''_continuous).1
    _ midpoint_mem).const_mul _) ?_
  filter_upwards [law_support] with y hy
  let z := argument (1/2) y
  have hz := argument_mem midpoint_mem hy
  change (64/9) * base z ≤ 16 * base'' z
  have hp : 0 < rad z := rad_pos hz
  have hd : rad z ≤ 9/4 := by unfold rad; nlinarith [sq_nonneg z]
  have hb : 0 ≤ base z := (base_pos hz).le
  have h₁ : (4/9) * base z ≤ base z / rad z := by
    apply (le_div_iff₀ hp).2
    nlinarith [mul_le_mul_of_nonneg_right hd hb]
  have h₂ : 0 ≤ 3 * base z * z^2 / (rad z)^2 := by positivity
  unfold base''
  linarith

-- Continuous density versions agree locally, even if only local regularity is assumed.
lemma eventually_eq_local {q : ℝ → ℝ} (hn : ∀ x, 0 ≤ q x)
    (hq : averageLaw = volume.withDensity (fun x => ENNReal.ofReal (q x)))
    (hs : ContDiffAt ℝ 2 q (1/2)) : q =ᶠ[𝓝 (1/2:ℝ)] localDensity := by
  obtain ⟨u, hu, huq⟩ := hs.contDiffOn (m := 2) le_rfl (by simp)
  obtain ⟨v, hvu, hvo, hvm⟩ := mem_nhds_iff.mp hu
  let s := v ∩ window
  have hso : IsOpen s := hvo.inter isOpen_Ioo
  have hsm : (1/2:ℝ) ∈ s := ⟨hvm,midpoint_mem⟩
  have hqcont : ContinuousOn q s := huq.continuousOn.mono (fun _ h => hvu h.1)
  have hacont : ContinuousOn avgDensity s :=
    (localDensity_smooth.continuousOn.congr (fun _ hx => localDensity_eq hx)).mono
      (fun _ hx => hx.2)
  have heq : (volume.restrict s).withDensity (fun x => ENNReal.ofReal (q x)) =
      (volume.restrict s).withDensity (fun x => ENNReal.ofReal (avgDensity x)) := by
    rw [← restrict_withDensity hso.measurableSet, ← restrict_withDensity hso.measurableSet,
      ← hq, ← avgDensity_law]
  have hqa : ContinuousOn (fun x => ENNReal.ofReal (q x)) s :=
    ENNReal.continuous_ofReal.comp_continuousOn hqcont
  have haa : ContinuousOn (fun x => ENNReal.ofReal (avgDensity x)) s :=
    ENNReal.continuous_ofReal.comp_continuousOn hacont
  have hpoint := Measure.eqOn_open_of_ae_eq
    ((withDensity_eq_iff_of_sigmaFinite (hqa.aemeasurable hso.measurableSet)
      (haa.aemeasurable hso.measurableSet)).mp heq) hso hqa haa
  filter_upwards [hso.mem_nhds hsm] with x hx
  have hx' := congrArg ENNReal.toReal (hpoint hx)
  simp only [ENNReal.toReal_ofReal (hn x), ENNReal.toReal_ofReal (avgDensity_nonneg x)] at hx'
  exact hx'.trans (localDensity_eq hx.2)

lemma log_second {f g : ℝ → ℝ} {x c : ℝ} (hp : 0 < f x)
    (hd : ∀ᶠ y in 𝓝 x, HasDerivAt f (g y) y)
    (hg : HasDerivAt g c x) (hzero : g x = 0) :
    deriv (deriv (fun y => Real.log (f y))) x = c / f x := by
  have hf := mem_of_mem_nhds hd
  have hfpos : ∀ᶠ y in 𝓝 x, 0 < f y :=
    hf.continuousAt.eventually (lt_mem_nhds hp)
  have hEq : (deriv fun y => Real.log (f y)) =ᶠ[𝓝 x] (fun y => g y / f y) := by
    filter_upwards [hd, hfpos] with y hy hy'
    exact (hy.log hy'.ne').deriv
  rw [hEq.deriv_eq]
  have hdiv : HasDerivAt (fun y => g y / f y) ((c*f x-g x*g x)/(f x)^2) x :=
    hg.fun_div hf hp.ne'
  rw [hdiv.deriv, hzero]
  field_simp
  ring

lemma localLog_second :
    deriv (deriv (fun x => Real.log (localDensity x))) (1/2) =
      localSecond (1/2) / localDensity (1/2) := by
  apply log_second localDensity_pos _ (localFirst_deriv midpoint_mem) localFirst_zero
  filter_upwards [isOpen_Ioo.mem_nhds midpoint_mem] with x hx
  exact localDensity_deriv hx

noncomputable def trigInput (x : ℝ) : ℝ := Real.sin x ^ 2
noncomputable def trigFactor (x : ℝ) : ℝ := Real.sin (2*x)/2

lemma midpoint_trigInput : trigInput (Real.pi/4) = 1/2 := by
  unfold trigInput
  rw [Real.sin_pi_div_four, div_pow, Real.sq_sqrt (by norm_num)]
  norm_num

lemma trigInput_deriv (x : ℝ) : HasDerivAt trigInput (Real.sin (2*x)) x := by
  rw [Real.sin_two_mul]
  convert (Real.hasDerivAt_sin x).pow 2 using 1 <;> try rfl
  ring

lemma trigFactor_deriv (x : ℝ) : HasDerivAt trigFactor (Real.cos (2*x)) x := by
  have hl : HasDerivAt (fun y : ℝ => 2*y) 2 x := by
    simpa using (hasDerivAt_id x).const_mul 2
  convert (((Real.hasDerivAt_sin (2*x)).comp x hl).div_const 2) using 1 <;> try rfl
  ring

lemma trigCos_deriv (x : ℝ) :
    HasDerivAt (fun y => Real.cos (2*y)) (-2 * Real.sin (2*x)) x := by
  have hl : HasDerivAt (fun y : ℝ => 2*y) 2 x := by
    simpa using (hasDerivAt_id x).const_mul 2
  convert (Real.hasDerivAt_cos (2*x)).comp x hl using 1 <;> try rfl
  ring

lemma trigSin_deriv (x : ℝ) :
    HasDerivAt (fun y => Real.sin (2*y)) (Real.cos (2*x) * 2) x := by
  have hl : HasDerivAt (fun y : ℝ => 2*y) 2 x := by
    simpa using (hasDerivAt_id x).const_mul 2
  exact (Real.hasDerivAt_sin (2*x)).comp x hl

noncomputable def transformed (x : ℝ) : ℝ := localDensity (trigInput x) * trigFactor x
noncomputable def transformedFirst (x : ℝ) : ℝ :=
  (localFirst (trigInput x) * Real.sin (2*x)) * trigFactor x +
    localDensity (trigInput x) * Real.cos (2*x)

lemma transformed_deriv {x : ℝ} (hx : trigInput x ∈ window) :
    HasDerivAt transformed (transformedFirst x) x := by
  exact ((localDensity_deriv hx).comp x (trigInput_deriv x)).mul (trigFactor_deriv x)

lemma double_angle_mid : 2 * (Real.pi/4) = Real.pi/2 := by ring

lemma transformed_pos : 0 < transformed (Real.pi/4) := by
  unfold transformed trigFactor
  rw [midpoint_trigInput, double_angle_mid, Real.sin_pi_div_two]
  exact mul_pos localDensity_pos (by norm_num)

lemma transformedFirst_zero : transformedFirst (Real.pi/4) = 0 := by
  unfold transformedFirst
  rw [midpoint_trigInput, localFirst_zero, double_angle_mid, Real.cos_pi_div_two]
  ring

lemma transformedFirst_deriv :
    HasDerivAt transformedFirst (localSecond (1/2)/2 - 2*localDensity (1/2)) (Real.pi/4) := by
  have hx : trigInput (Real.pi/4) ∈ window := midpoint_trigInput ▸ midpoint_mem
  have h₁ := ((localFirst_deriv hx).comp (Real.pi/4) (trigInput_deriv _)).mul
    (trigSin_deriv (Real.pi/4))
  have h₂ := ((localDensity_deriv hx).comp (Real.pi/4) (trigInput_deriv _)).mul
    (trigCos_deriv (Real.pi/4))
  convert (h₁.mul (trigFactor_deriv _)).add h₂ using 1 <;> try rfl
  simp only [Function.comp_apply, Pi.mul_apply, midpoint_trigInput, trigFactor, double_angle_mid,
    localFirst_zero, Real.sin_pi_div_two, Real.cos_pi_div_two]
  ring

lemma transformedLog_second :
    deriv (deriv (fun x => Real.log (transformed x))) (Real.pi/4) =
      localSecond (1/2) / localDensity (1/2) - 4 := by
  have hnear : ∀ᶠ x in 𝓝 (Real.pi/4), trigInput x ∈ window := by
    apply (trigInput_deriv _).continuousAt
    rw [midpoint_trigInput]
    exact isOpen_Ioo.mem_nhds midpoint_mem
  rw [log_second transformed_pos (hnear.mono fun _ hx => transformed_deriv hx)
    transformedFirst_deriv transformedFirst_zero]
  unfold transformed trigFactor
  rw [midpoint_trigInput, double_angle_mid, Real.sin_pi_div_two]
  have hn := localDensity_pos.ne'
  field_simp
  ring

lemma counterexample_for_density {q : ℝ → ℝ} (hn : ∀ x, 0 ≤ q x)
    (hq : averageLaw = volume.withDensity (fun x => ENNReal.ofReal (q x)))
    (hs : ContDiffAt ℝ 2 q (1/2)) :
    0 < q (1/2) ∧ -deriv (deriv (fun x => Real.log (q x))) (1/2) < -4 ∧
      -deriv (deriv (fun x => Real.log (q (Real.sin x ^ 2) * Real.sin x * Real.cos x)))
        (Real.pi/4) < 0 := by
  have he := eventually_eq_local hn hq hs
  have hlog : deriv (deriv (fun x => Real.log (q x))) (1/2) =
      deriv (deriv (fun x => Real.log (localDensity x))) (1/2) :=
    (he.fun_comp Real.log).deriv.deriv_eq
  have hcomp : ∀ᶠ x in 𝓝 (Real.pi/4), q (trigInput x) = localDensity (trigInput x) := by
    have ht := (trigInput_deriv (Real.pi/4)).continuousAt.tendsto
    rw [midpoint_trigInput] at ht
    exact ht.eventually he
  have hlog' : (fun x => Real.log (q (Real.sin x ^ 2) * Real.sin x * Real.cos x))
      =ᶠ[𝓝 (Real.pi/4)] (fun x => Real.log (transformed x)) := by
    filter_upwards [hcomp] with x hx
    unfold transformed trigFactor
    rw [Real.sin_two_mul]
    change Real.log (q (trigInput x) * Real.sin x * Real.cos x) = _
    rw [hx]
    congr 1
    ring
  have hc : 4 < localSecond (1/2) / localDensity (1/2) := by
    apply (lt_div_iff₀ localDensity_pos).2
    linarith [localSecond_ge, localDensity_pos]
  refine ⟨he.eq_of_nhds.symm ▸ localDensity_pos, ?_, ?_⟩
  · rw [hlog, localLog_second]
    linarith
  · rw [hlog'.deriv.deriv_eq, transformedLog_second]
    linarith

lemma map_fin_two :
    (Measure.pi fun _ : Fin 2 => law).map
      (fun X => ∑ i, (if i = 0 then (3/4:ℝ) else 1/4) * X i) = averageLaw := by
  let e : (Fin 2 → ℝ) ≃ᵐ ℝ × ℝ := MeasurableEquiv.finTwoArrow
  let f : ℝ × ℝ → ℝ := fun xy => (3/4)*xy.1 + (1/4)*xy.2
  have h : (fun X : Fin 2 → ℝ => ∑ i, (if i = 0 then (3/4:ℝ) else 1/4) * X i) = f ∘ e := by
    funext X
    simp [Fin.sum_univ_two, f, e, MeasurableEquiv.finTwoArrow, MeasurableEquiv.piFinTwo,
      piFinTwoEquiv]
  rw [h, ← Measure.map_map (by dsimp [f]; fun_prop) e.measurable]
  have hp : MeasurePreserving e (Measure.pi fun _ : Fin 2 => law) (law.prod law) :=
    measurePreserving_finTwoArrow law
  rw [hp.map_eq]
  rfl

end OMA.Mo362289

open OMA.Mo362289

theorem OMA.solution : type_of% @OMA.S_mo_362289.main := by
  dsimp only
  refine ⟨2, (fun i => if i = 0 then 3/4 else 1/4), by norm_num, ?_, ?_, ?_⟩
  · intro i
    change 0 ≤ (if i = 0 then (3/4:ℝ) else 1/4)
    split <;> norm_num
  · norm_num [Fin.sum_univ_two]
  · change (∃ q : ℝ → ℝ, (∀ x, 0 ≤ q x) ∧
        ((Measure.pi fun _ : Fin 2 => law).map
          (fun X => ∑ i, (if i = 0 then (3/4:ℝ) else 1/4) * X i)) =
          volume.withDensity (fun x => ENNReal.ofReal (q x)) ∧
        ContDiffAt ℝ 2 q (1/2) ∧ 0 < q (1/2)) ∧ _
    rw [map_fin_two]
    refine ⟨⟨avgDensity, avgDensity_nonneg, avgDensity_law, ?_, ?_⟩, ?_⟩
    · exact (localDensity_smooth.congr (fun _ hx => localDensity_eq hx)).contDiffAt
        (isOpen_Ioo.mem_nhds midpoint_mem)
    · rw [localDensity_eq midpoint_mem]
      exact localDensity_pos
    · intro q hn hq hs
      change ((Measure.pi fun _ : Fin 2 => law).map
        (fun X => ∑ i, (if i = 0 then (3/4:ℝ) else 1/4) * X i)) = _ at hq
      rw [map_fin_two] at hq
      exact counterexample_for_density hn hq hs
