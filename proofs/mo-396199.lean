import OMAStatements.S_mo_396199

open MeasureTheory Set Complex Filter Topology OMA.S_mo_396199
open scoped ENNReal

local instance fourAtLeastOne : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

private theorem weights (t : ℝ) (ht : 1 ≤ t) :
    (1 + t) ^ (3/4 : ℝ) / t^2 ≤ 4 / (1 + t ^ (5/4 : ℝ)) ∧
    1 / (1 + t ^ (5/4 : ℝ)) ≤ 1 / (1 + t ^ (3/4 : ℝ)) := by
  have ht0 : 0 < t := zero_lt_one.trans_le ht
  have h5 : 1 ≤ t ^ (5/4 : ℝ) := Real.one_le_rpow ht (by norm_num)
  have h3 : 1 ≤ t ^ (3/4 : ℝ) := Real.one_le_rpow ht (by norm_num)
  have hpow : t ^ (3/4 : ℝ) * t ^ (5/4 : ℝ) = t^2 := by
    rw [← Real.rpow_add ht0, show (3/4 : ℝ) + 5/4 = 2 by norm_num]
    exact Real.rpow_natCast t 2
  have htwo : (2 : ℝ) ^ (3/4 : ℝ) ≤ 2 := by
    simpa using (Real.rpow_le_rpow_of_exponent_le (x := (2:ℝ))
      (by norm_num) (show (3/4 : ℝ) ≤ 1 by norm_num))
  have hbase : (1+t) ^ (3/4 : ℝ) ≤ 2 * t ^ (3/4 : ℝ) :=
    calc
      _ ≤ (2*t) ^ (3/4 : ℝ) := Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
      _ = 2 ^ (3/4 : ℝ) * t ^ (3/4 : ℝ) :=
        Real.mul_rpow (by norm_num) ht0.le
      _ ≤ _ := mul_le_mul_of_nonneg_right htwo (by positivity)
  constructor
  · apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    calc
      _ ≤ (2 * t ^ (3/4 : ℝ)) * (2 * t ^ (5/4 : ℝ)) :=
        mul_le_mul hbase (by linarith) (by positivity) (by positivity)
      _ = 4 * t^2 := by rw [← hpow]; ring
  · have h : t ^ (3/4 : ℝ) ≤ t ^ (5/4 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le ht (by norm_num)
    exact one_div_le_one_div_of_le (by positivity) (add_le_add_right h 1)

private theorem pairing {U V : Type} [MeasurableSpace U] [MeasurableSpace V]
    (μ : Measure U) [SigmaFinite μ] (ν : Measure V) [SigmaFinite ν]
    {K : U × V → ℂ} (hK : Measurable K) (hKu : ∀ z, ‖K z‖ = 1)
    {a : U → ℂ} {f : V → ℂ} (ha : Integrable a μ) (hf : Integrable f ν) :
    (∫ v, star (synthesis μ K a v) * f v ∂ν) =
      ∫ u, star (a u) * analysis ν K f u ∂μ := by
  let G (u : U) (v : V) : ℂ := star (K (u,v)) * star (a u) * f v
  have hg : Integrable (Function.uncurry G) (μ.prod ν) := by
    apply Integrable.mono' (g := fun z : U × V => ‖a z.1‖ * ‖f z.2‖)
    · exact ha.norm.mul_prod hf.norm
    · exact ((Complex.continuous_conj.measurable.comp hK).aestronglyMeasurable.mul
          (Complex.continuous_conj.comp_aestronglyMeasurable ha.aestronglyMeasurable.comp_fst)).mul
          hf.aestronglyMeasurable.comp_snd
    · exact Eventually.of_forall (fun z => by simp [Function.uncurry, G, hKu])
  calc
    _ = ∫ v, ∫ u, G u v ∂μ ∂ν := by
      apply integral_congr_ae
      exact Eventually.of_forall fun v => by
        simp only [synthesis, G, Complex.star_def, ← integral_mul_const, ← integral_conj, map_mul]
    _ = ∫ u, ∫ v, G u v ∂ν ∂μ := (integral_integral_swap hg).symm
    _ = _ := by
      apply integral_congr_ae
      exact Eventually.of_forall fun u => by
        simp only [analysis, G, ← integral_const_mul]
        congr 1
        funext v
        ring

private theorem dual {U V : Type} [MeasurableSpace U] [MeasurableSpace V]
    (μ : Measure U) [SigmaFinite μ] (ν : Measure V) [SigmaFinite ν]
    (K : U × V → ℂ) (w : U → ℝ) (f : V → ℂ) (B : ℝ)
    (hK : Measurable K) (hKu : ∀ z, ‖K z‖ = 1) (hw : Measurable w) (hw1 : ∀ u, 1 ≤ w u)
    (hf : Measurable f) (hfi : Integrable f ν) (_hB : 0 ≤ B)
    (hs : synthesisBound μ ν K w f B) :
    (∫⁻ u, ENNReal.ofReal (‖analysis ν K f u‖^2 / w u) ∂μ) ≤ ENNReal.ofReal (B^2) := by
  let F := analysis ν K f
  have hmF : Measurable F :=
    (((Complex.continuous_conj.measurable.comp hK).mul (hf.comp measurable_snd)).stronglyMeasurable.integral_prod_right').measurable
  have hFn (u : U) : ‖F u‖ ≤ ∫ v, ‖f v‖ ∂ν :=
    (norm_integral_le_integral_norm _).trans_eq (by simp [hKu])
  let g (u : U) : ℝ := ‖F u‖^2 / w u
  have hg : Measurable g := (hmF.norm.pow_const _).div hw
  have hgn (u : U) : 0 ≤ g u := div_nonneg (sq_nonneg _) (zero_le_one.trans (hw1 u))
  have hbound (u : U) : g u ≤ (∫ v, ‖f v‖ ∂ν)^2 :=
    (div_le_self (sq_nonneg _) (hw1 u)).trans (pow_le_pow_left₀ (norm_nonneg _) (hFn u) _)
  have each (s : Set U) (hsm : MeasurableSet s) (hsf : μ s < ∞) :
      ∫⁻ u in s, ENNReal.ofReal (g u) ∂μ ≤ ENNReal.ofReal (B^2) := by
    let a : U → ℂ := s.indicator (fun u => F u / (w u : ℂ))
    have hma : Measurable a := (hmF.div (Complex.measurable_ofReal.comp hw)).indicator hsm
    have hai : Integrable a μ := by
      apply (integrable_indicator_iff hsm).mpr
      refine IntegrableOn.of_bound hsf
        (hmF.div (Complex.measurable_ofReal.comp hw)).aestronglyMeasurable
        (∫ v, ‖f v‖ ∂ν) (Eventually.of_forall fun u => ?_)
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (zero_le_one.trans (hw1 u))]
      exact (div_le_self (norm_nonneg _) (hw1 u)).trans (hFn u)
    have hgi : IntegrableOn g s μ :=
      IntegrableOn.of_bound hsf hg.aestronglyMeasurable _
        (Eventually.of_forall fun u => by rw [Real.norm_of_nonneg (hgn u)]; exact hbound u)
    have hweight : (fun u => w u * ‖a u‖^2) = s.indicator g := by
      funext u
      by_cases hu : u ∈ s
      · simp [a, hu, g, Complex.norm_real,
          Real.norm_of_nonneg (zero_le_one.trans (hw1 u))]
        field_simp
      · simp [a, hu]
    have hp : (fun u => star (a u) * F u) = s.indicator (fun u => (g u : ℂ)) := by
      funext u
      by_cases hu : u ∈ s
      · simp only [a, hu, indicator_of_mem, star_div₀, Complex.star_def, Complex.conj_ofReal]
        rw [div_mul_eq_mul_div, Complex.conj_mul']
        simp only [g, Complex.ofReal_div, Complex.ofReal_pow]
      · simp [a, hu]
    have hb := hs a hma hai (hweight ▸ (integrable_indicator_iff hsm).2 hgi)
    rw [pairing μ ν hK hKu hai hfi, hweight, integral_indicator hsm] at hb
    change ‖∫ u, star (a u) * F u ∂μ‖ ≤ B * Real.sqrt (∫ u in s, g u ∂μ) at hb
    rw [hp, integral_indicator hsm, integral_complex_ofReal] at hb
    have hnn : 0 ≤ ∫ u in s, g u ∂μ := integral_nonneg hgn
    rw [Complex.norm_real, Real.norm_of_nonneg hnn] at hb
    have hsq := Real.sq_sqrt hnn
    have hsqr : 0 ≤ Real.sqrt (∫ u in s, g u ∂μ) := Real.sqrt_nonneg _
    have hle : (∫ u in s, g u ∂μ) ≤ B^2 := by
      by_cases hz : Real.sqrt (∫ u in s, g u ∂μ) = 0
      · calc
          _ = Real.sqrt (∫ u in s, g u ∂μ)^2 := hsq.symm
          _ = 0 := by rw [hz]; norm_num
          _ ≤ _ := sq_nonneg _
      · have hpos : 0 < Real.sqrt (∫ u in s, g u ∂μ) := lt_of_le_of_ne hsqr (Ne.symm hz)
        have hl : Real.sqrt (∫ u in s, g u ∂μ) ≤ B :=
          le_of_mul_le_mul_right (by nlinarith only [hb, hsq]) hpos
        calc
          _ = Real.sqrt (∫ u in s, g u ∂μ)^2 := hsq.symm
          _ ≤ B^2 := pow_le_pow_left₀ hsqr hl _
    rw [← ofReal_integral_eq_lintegral_ofReal hgi (Eventually.of_forall hgn)]
    exact ENNReal.ofReal_le_ofReal hle
  change (∫⁻ u, ENNReal.ofReal (g u) ∂μ) ≤ ENNReal.ofReal (B^2)
  calc
    _ = ∫⁻ u in ⋃ n, spanningSets μ n, ENNReal.ofReal (g u) ∂μ := by
      rw [iUnion_spanningSets, Measure.restrict_univ]
    _ = ⨆ n, ∫⁻ u in spanningSets μ n, ENNReal.ofReal (g u) ∂μ :=
      setLIntegral_iUnion_of_directed _ (monotone_spanningSets μ).directed_le
    _ ≤ _ := iSup_le fun n => each _ (measurableSet_spanningSets μ n) (measure_spanningSets_lt_top μ n)

private theorem lastBound {U V : Type} [MeasurableSpace U] [MeasurableSpace V]
    (μ : Measure U) [SigmaFinite μ] (ν : Measure V) [IsFiniteMeasure ν]
    (K : U × V → ℂ) (w : U → ℝ) (f : V → ℂ) (C : ℝ)
    (hK : Measurable K) (hKu : ∀ z, ‖K z‖ = 1) (hw : Measurable w) (hw1 : ∀ u, 1 ≤ w u)
    (hf : Measurable f) (hfp : MemLp f (ENNReal.ofReal (4/3 : ℝ)) ν) (hC : 0 ≤ C)
    (hs : estimate26 μ ν K w C) :
    (∫⁻ u, ENNReal.ofReal (‖analysis ν K f u‖^2 / w u) ∂μ) ≤
      ENNReal.ofReal ((C * physicalNorm (4/3) ν f)^2) := by
  have hfi : Integrable f ν := hfp.integrable (by norm_num)
  have hf0 : 0 ≤ physicalNorm (4/3) ν f :=
    Real.rpow_nonneg (integral_nonneg fun _ => Real.rpow_nonneg (norm_nonneg _) _) _
  apply dual μ ν K w f _ hK hKu hw hw1 hf hfi (mul_nonneg hC hf0)
  intro a ham hai haw
  obtain ⟨halp, haest⟩ := hs a ham hai haw
  have hp : (4:ℝ).HolderConjugate (4/3) := by
    rw [Real.holderConjugate_iff]
    constructor <;> norm_num
  have hholder := integral_mul_norm_le_Lp_mul_Lq hp
    (show MemLp (synthesis μ K a) (ENNReal.ofReal 4) ν by simpa using halp) hfp
  calc
    _ ≤ ∫ v, ‖star (synthesis μ K a v) * f v‖ ∂ν :=
      norm_integral_le_integral_norm _
    _ = ∫ v, ‖synthesis μ K a v‖ * ‖f v‖ ∂ν := by simp
    _ ≤ physicalNorm 4 ν (synthesis μ K a) * physicalNorm (4/3) ν f := hholder
    _ ≤ (C * Real.sqrt (weightedEnergy μ w a)) * physicalNorm (4/3) ν f :=
      mul_le_mul_of_nonneg_right haest hf0
    _ = _ := by unfold weightedEnergy; ring

private theorem modulationUpper (t : ℝ) (ht : 0 ≤ t) :
    (1+t) ^ (3/4 : ℝ) ≤ 2*(1+t ^ (3/4 : ℝ)) := by
  have htwo : (2 : ℝ) ^ (3/4 : ℝ) ≤ 2 := by
    simpa using (Real.rpow_le_rpow_of_exponent_le (x := (2:ℝ))
      (by norm_num) (show (3/4 : ℝ) ≤ 1 by norm_num))
  by_cases h : t ≤ 1
  · have h' := Real.rpow_le_rpow (show 0 ≤ 1+t by positivity)
      (show 1+t ≤ 2 by linarith) (show 0 ≤ (3/4 : ℝ) by norm_num)
    nlinarith [Real.rpow_nonneg ht (3/4 : ℝ)]
  · have ht' : 1 ≤ t := le_of_lt (lt_of_not_ge h)
    have h' := Real.rpow_le_rpow (show 0 ≤ 1+t by positivity)
      (show 1+t ≤ 2*t by linarith) (show 0 ≤ (3/4 : ℝ) by norm_num)
    rw [Real.mul_rpow (show (0:ℝ) ≤ 2 by norm_num) ht] at h'
    nlinarith [mul_le_mul_of_nonneg_right htwo (Real.rpow_nonneg ht (3/4 : ℝ))]

private theorem lineBounds {U V : Type} [MeasurableSpace U] [MeasurableSpace V]
    (μ : Measure U) [SigmaFinite μ] (ν : Measure V) [IsFiniteMeasure ν]
    (K : U × V → ℂ) (m : U → ℝ) (f : V → ℂ) (C : ℝ)
    (hK : Measurable K) (hKu : ∀ z, ‖K z‖ = 1) (hm : Measurable m)
    (hf : Measurable f) (hfp : MemLp f (ENNReal.ofReal (4/3 : ℝ)) ν) (hC : 0 ≤ C)
    (h26 : estimate26 μ ν K (modulationWeight m) C) :
    let F := analysis ν K f
    denominatorEnergy μ m (3/4) F ≤
      2 * ENNReal.ofReal ((C * physicalNorm (4/3) ν f)^2) ∧
    denominatorEnergy μ m (5/4) F ≤ 2 * denominatorEnergy μ m (3/4) F ∧
    (∀ s : Set U, MeasurableSet s → μ s < ∞ →
      physicalNorm 4 ν (synthesis μ K (truncatedCoefficient s m F)) ≤
        2 * C * Real.sqrt (denominatorEnergy μ m (5/4) F).toReal) ∧
    (∃ (h : ∀ n, MemLp (synthesis μ K
        (truncatedCoefficient (spanningSets μ n) m F)) 4 ν) (g : Lp ℂ 4 ν),
      Tendsto (fun n => (h n).toLp _) atTop (𝓝 g) ∧
      ‖g‖ ≤ 2 * C * Real.sqrt (denominatorEnergy μ m (5/4) F).toReal) := by
  dsimp only
  let F := analysis ν K f
  let T (p : ℝ) (u : U) := ‖F u‖^2 / (1 + |m u| ^ p)
  let w := modulationWeight m
  have hmF : Measurable F :=
    (((Complex.continuous_conj.measurable.comp hK).mul (hf.comp measurable_snd)).stronglyMeasurable.integral_prod_right').measurable
  have hw : Measurable w := by unfold w modulationWeight; fun_prop
  have hw1 (u : U) : 1 ≤ w u :=
    Real.one_le_rpow (by linarith [abs_nonneg (m u)]) (by norm_num)
  have hmT (p : ℝ) : Measurable (T p) := by unfold T; fun_prop
  have low := lastBound μ ν K w f C hK hKu hw hw1 hf hfp hC h26
  have hA : denominatorEnergy μ m (3/4) F ≤
      2 * ENNReal.ofReal ((C * physicalNorm (4/3) ν f)^2) := by
    calc
      _ ≤ ∫⁻ u, (2 : ℝ≥0∞) * ENNReal.ofReal (‖F u‖^2 / w u) ∂μ := by
        apply lintegral_mono
        intro u
        dsimp only
        rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2)]
        apply ENNReal.ofReal_le_ofReal
        change T (3/4) u ≤ _
        have hwpos := zero_lt_one.trans_le (hw1 u)
        have hden : 0 < 1 + |m u| ^ (3/4 : ℝ) := by positivity
        calc
          T (3/4) u = ‖F u‖^2 * (2 / (2 * (1 + |m u| ^ (3/4 : ℝ)))) := by unfold T; field_simp
          _ ≤ ‖F u‖^2 * (2 / w u) := mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_left (by norm_num) hwpos (modulationUpper |m u| (abs_nonneg _)))
            (sq_nonneg _)
          _ = _ := by ring
      _ = 2 * (∫⁻ u, ENNReal.ofReal (‖F u‖^2 / w u) ∂μ) := by
        rw [lintegral_const_mul]
        exact (hmF.norm.pow_const _ |>.div hw).ennreal_ofReal
      _ ≤ _ := by gcongr
  have hD : denominatorEnergy μ m (5/4) F ≤ 2 * denominatorEnergy μ m (3/4) F := by
    calc
      _ ≤ ∫⁻ u, (2 : ℝ≥0∞) * ENNReal.ofReal (T (3/4) u) ∂μ := by
        apply lintegral_mono
        intro u
        dsimp only
        rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2)]
        apply ENNReal.ofReal_le_ofReal
        have hpr : 1 + |m u| ^ (3/4 : ℝ) ≤ 2*(1 + |m u| ^ (5/4 : ℝ)) := by
          by_cases h : 1 ≤ |m u|
          · linarith [Real.rpow_le_rpow_of_exponent_le h (by norm_num : (3/4:ℝ) ≤ 5/4),
                Real.rpow_nonneg (abs_nonneg (m u)) (5/4 : ℝ)]
          · have := Real.rpow_le_rpow (abs_nonneg (m u)) (le_of_not_ge h) (by norm_num : (0:ℝ) ≤ 3/4)
            linarith [Real.rpow_nonneg (abs_nonneg (m u)) (5/4 : ℝ)]
        unfold T
        calc
          _ = ‖F u‖^2 * (2 / (2*(1 + |m u| ^ (5/4 : ℝ)))) := by field_simp
          _ ≤ ‖F u‖^2 * (2 / (1 + |m u| ^ (3/4 : ℝ))) :=
            mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by norm_num) (by positivity) hpr) (sq_nonneg _)
          _ = _ := by ring
      _ = _ := lintegral_const_mul _ (hmT (3/4)).ennreal_ofReal
  have h5fin : denominatorEnergy μ m (5/4) F ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top (by simp)
      (ne_top_of_le_ne_top (ENNReal.mul_ne_top (by simp) ENNReal.ofReal_ne_top) hA)) hD
  have each (s : Set U) (hsm : MeasurableSet s) (hsf : μ s < ∞) :
      Measurable (truncatedCoefficient s m F) ∧ Integrable (truncatedCoefficient s m F) μ ∧
      (∀ u, w u * ‖truncatedCoefficient s m F u‖^2 ≤ 4 * T (5/4) u) ∧
      Integrable (fun u => w u * ‖truncatedCoefficient s m F u‖^2) μ ∧
      MemLp (synthesis μ K (truncatedCoefficient s m F)) 4 ν ∧
      physicalNorm 4 ν (synthesis μ K (truncatedCoefficient s m F)) ≤
        2 * C * Real.sqrt (denominatorEnergy μ m (5/4) F).toReal := by
    let a := truncatedCoefficient s m F
    let S := s ∩ {u | 1 < |m u|}
    have hS : MeasurableSet S := hsm.inter (measurableSet_lt measurable_const (by fun_prop))
    have ha : Measurable a := (hmF.div (Complex.measurable_ofReal.comp hm)).indicator hS
    let M := ∫ v, ‖f v‖ ∂ν
    have hM : 0 ≤ M := integral_nonneg fun _ => norm_nonneg _
    have hFn (u : U) : ‖F u‖ ≤ M :=
      (norm_integral_le_integral_norm _).trans_eq (by simp [hKu, M])
    have hai : Integrable a μ := by
      apply (integrable_indicator_iff hS).mpr
      apply IntegrableOn.of_bound ((measure_mono inter_subset_left).trans_lt hsf)
        (hmF.div (Complex.measurable_ofReal.comp hm)).aestronglyMeasurable M
      filter_upwards [ae_restrict_mem hS] with u hu
      change ‖F u / (m u : ℂ)‖ ≤ M
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs]
      exact (div_le_self (norm_nonneg _) hu.2.le).trans (hFn u)
    have he (u : U) : w u * ‖a u‖^2 ≤ 4 * T (5/4) u := by
      by_cases hu : u ∈ S
      · change w u * ‖S.indicator _ u‖^2 ≤ _
        rw [indicator_of_mem hu, norm_div, Complex.norm_real, Real.norm_eq_abs, div_pow]
        calc
          _ = ‖F u‖^2 * (w u / |m u|^2) := by ring
          _ ≤ ‖F u‖^2 * (4 / (1+|m u| ^ (5/4 : ℝ))) :=
            mul_le_mul_of_nonneg_left (weights _ hu.2.le).1 (sq_nonneg _)
          _ = _ := by unfold T; field_simp
      · change w u * ‖S.indicator _ u‖^2 ≤ _
        rw [indicator_of_notMem hu]
        simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]
        unfold T
        positivity

    have hwInt : Integrable (fun u => w u * ‖a u‖^2) μ := by
      refine ⟨(hw.mul (ha.norm.pow_const _)).aestronglyMeasurable, ?_⟩
      have htop : (∫⁻ u, (4 : ℝ≥0∞) * ENNReal.ofReal (T (5/4) u) ∂μ) < ⊤ := by
        rw [lintegral_const_mul _ (hmT (5/4)).ennreal_ofReal]
        exact ENNReal.mul_lt_top (by simp) h5fin.lt_top
      apply lt_of_le_of_lt (lintegral_mono fun u => ?_) htop
      rw [← ofReal_norm, Real.norm_of_nonneg (mul_nonneg (zero_le_one.trans (hw1 u)) (sq_nonneg _)),
        ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 4)]
      exact ENNReal.ofReal_le_ofReal (he u)
    have hlin : (∫⁻ u, ENNReal.ofReal (w u * ‖a u‖^2) ∂μ) ≤ 4 * denominatorEnergy μ m (5/4) F := by
      change _ ≤ 4 * (∫⁻ u, ENNReal.ofReal (T (5/4) u) ∂μ)
      rw [← lintegral_const_mul _ (hmT (5/4)).ennreal_ofReal]
      apply lintegral_mono
      intro u
      dsimp only
      rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 4)]
      exact ENNReal.ofReal_le_ofReal (he u)
    have hen : weightedEnergy μ w a ≤ 4 * (denominatorEnergy μ m (5/4) F).toReal := by
      have hh := ENNReal.toReal_mono (ENNReal.mul_ne_top (by simp) h5fin) hlin
      rw [← ofReal_integral_eq_lintegral_ofReal hwInt
        (Eventually.of_forall fun u => mul_nonneg (zero_le_one.trans (hw1 u)) (sq_nonneg _))] at hh
      simpa [weightedEnergy, ENNReal.toReal_mul,
        ENNReal.toReal_ofReal (integral_nonneg fun u => mul_nonneg (zero_le_one.trans (hw1 u)) (sq_nonneg _))] using hh
    refine ⟨ha, hai, he, hwInt, (h26 a ha hai hwInt).1, ?_⟩
    calc
      _ ≤ C * Real.sqrt (weightedEnergy μ w a) := (h26 a ha hai hwInt).2
      _ ≤ C * Real.sqrt (4 * (denominatorEnergy μ m (5/4) F).toReal) :=
        mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hen) hC
      _ = _ := by
        rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 4), show Real.sqrt (4 : ℝ) = 2 by
          rw [show (4 : ℝ) = 2^2 by norm_num, Real.sqrt_sq (by norm_num)]]
        ring

  refine ⟨hA, hD, fun s hsm hsf => (each s hsm hsf).2.2.2.2.2, ?_⟩
  let S := spanningSets μ
  have data (n : ℕ) := each (S n) (measurableSet_spanningSets μ n)
    (measure_spanningSets_lt_top μ n)
  let h (n : ℕ) := (data n).2.2.2.2.1
  let z (n : ℕ) : Lp ℂ 4 ν := (h n).toLp _
  have normBound {v : V → ℂ} (hv : MemLp v 4 ν) :
      ‖hv.toLp v‖ = physicalNorm 4 ν v := by
    rw [Lp.norm_toLp, toReal_eLpNorm hv.1,
      lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by simp) hv.1]
    norm_num [physicalNorm]
  let G (u : U) := 4 * T (5/4) u
  have hGm : Measurable G := measurable_const.mul (hmT (5/4))
  have hGn (u : U) : 0 ≤ G u := by unfold G T; positivity
  have hGi : Integrable G μ := by
    refine ⟨hGm.aestronglyMeasurable, ?_⟩
    change (∫⁻ u, ‖G u‖ₑ ∂μ) < ⊤
    simp_rw [← ofReal_norm, Real.norm_of_nonneg (hGn _),
      show G = fun u => 4 * T (5/4) u from rfl,
      ENNReal.ofReal_mul (show (0:ℝ) ≤ 4 by norm_num), ENNReal.ofReal_ofNat]
    rw [lintegral_const_mul _ (hmT (5/4)).ennreal_ofReal]
    exact ENNReal.mul_lt_top (by simp) h5fin.lt_top
  let tail (n : ℕ) := (S n)ᶜ.indicator G
  have tailLim : Tendsto (fun n => ∫ u, tail n u ∂μ) atTop (𝓝 0) := by
    have ht := tendsto_integral_of_dominated_convergence (μ := μ)
      (F := tail) (f := fun _ => (0 : ℝ)) G
    simp only [integral_zero] at ht
    apply ht
    · intro n
      exact (hGm.indicator (measurableSet_spanningSets μ n).compl).aestronglyMeasurable
    · exact hGi
    · intro n
      exact Eventually.of_forall fun u => by
        by_cases hu : u ∈ S n <;> simp [tail, hu, abs_of_nonneg (hGn u), hGn u]
    · exact Eventually.of_forall fun u => by
        obtain ⟨i, hi⟩ := iUnion_eq_univ_iff.1 (iUnion_spanningSets μ) u
        apply tendsto_const_nhds.congr'
        filter_upwards [eventually_ge_atTop i] with j hj
        have hj' : u ∈ S j := spanningSets_mono hj hi
        change 0 = (S j)ᶜ.indicator G u
        rw [indicator_of_notMem (show u ∉ (S j)ᶜ from fun hn => hn hj')]
  have distance (n k : ℕ) (hnk : n ≤ k) :
      dist (z k) (z n) ≤ C * Real.sqrt (∫ u, tail n u ∂μ) := by
    let A := truncatedCoefficient (S k \ S n) m F
    have hset : MeasurableSet (S k \ S n) :=
      (measurableSet_spanningSets μ k).diff (measurableSet_spanningSets μ n)
    have hmass : μ (S k \ S n) < ⊤ :=
      (measure_mono sdiff_subset).trans_lt (measure_spanningSets_lt_top μ k)
    obtain ⟨ham, hai, hae, haw, halp, _⟩ := each _ hset hmass
    have hdcoef : A = truncatedCoefficient (S k) m F - truncatedCoefficient (S n) m F := by
      funext u
      by_cases hn : u ∈ S n
      · have hk : u ∈ S k := spanningSets_mono hnk hn
        by_cases hfq : 1 < |m u| <;> simp [A, truncatedCoefficient, hfq, hk, hn]
      · by_cases hk : u ∈ S k <;> by_cases hfq : 1 < |m u| <;>
          simp [A, truncatedCoefficient, hfq, hk, hn]
    have hdsynth : synthesis μ K A = synthesis μ K (truncatedCoefficient (S k) m F) -
        synthesis μ K (truncatedCoefficient (S n) m F) := by
      funext v
      have int (i : ℕ) : Integrable (fun u => K (u,v) * truncatedCoefficient (S i) m F u) μ := by
        refine Integrable.mono' (data i).2.1.norm ?_ (Eventually.of_forall fun u => ?_)
        · exact (((hK.comp (measurable_id.prodMk measurable_const)).mul (data i).1)).aestronglyMeasurable
        · simp [hKu]
      simp only [hdcoef, synthesis, Pi.sub_apply, mul_sub, integral_sub (int k) (int n)]
    have hDist : dist (z k) (z n) = physicalNorm 4 ν (synthesis μ K A) := by
      have heq : z k - z n = halp.toLp _ := by
        change (h k).toLp _ - (h n).toLp _ = _
        rw [← MemLp.toLp_sub (h k) (h n)]
        exact (MemLp.toLp_eq_toLp_iff ((h k).sub (h n)) halp).2
          (Eventually.of_forall fun v => congrFun hdsynth.symm v)
      rw [dist_eq_norm, heq, normBound]
    have hE : weightedEnergy μ w A ≤ ∫ u, tail n u ∂μ := by
      apply integral_mono haw (hGi.indicator (measurableSet_spanningSets μ n).compl)
      intro u
      by_cases hu : u ∈ S n
      · change _ ≤ (S n)ᶜ.indicator G u
        rw [indicator_of_notMem (show u ∉ (S n)ᶜ from fun h' => h' hu)]
        simp [truncatedCoefficient, hu]
      · change _ ≤ (S n)ᶜ.indicator G u
        rw [indicator_of_mem (show u ∈ (S n)ᶜ from hu)]
        exact hae u
    rw [hDist]
    exact ((h26 A ham hai haw).2).trans
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hE) hC)
  have hlim : Tendsto (fun n => C * Real.sqrt (∫ u, tail n u ∂μ)) atTop (𝓝 0) := by
    simpa only [Function.comp_apply, Real.sqrt_zero, mul_zero] using (Real.continuous_sqrt.tendsto 0 |>.comp tailLim).const_mul C
  have hc : CauchySeq z := by
    refine Metric.cauchySeq_iff'.2 fun ε hε => ?_
    obtain ⟨n, hn⟩ := (eventually_atTop.1 (hlim.eventually (gt_mem_nhds hε)))
    exact ⟨n, fun k hk => (distance n k hk).trans_lt (hn n le_rfl)⟩
  obtain ⟨g, hg⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨h, g, hg, le_of_tendsto' hg.norm fun n => ?_⟩
  exact (normBound (h n)).trans_le (data n).2.2.2.2.2

theorem OMA.solution : type_of% @OMA.S_mo_396199.main := ⟨weights, dual, lastBound, lineBounds⟩
