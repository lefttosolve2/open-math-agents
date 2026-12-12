import OMAStatements.S_mo_474653

namespace OMA.S_mo_474653_proof

open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology Pointwise

local instance : Fact (1 ≤ (1 : ℝ≥0∞)) := ⟨le_rfl⟩

/-! Section 1: Convolution, Young's inequality, a.e. existence, and associativity -/

noncomputable def conv {n : ℕ} (f g : (Fin n → ℝ) → ℝ) : (Fin n → ℝ) → ℝ :=
  MeasureTheory.convolution f g (ContinuousLinearMap.mul ℝ ℝ) volume

lemma mul_eq_lsmul :
    (ContinuousLinearMap.mul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ) = ContinuousLinearMap.lsmul ℝ ℝ := by
  apply ContinuousLinearMap.ext
  intro x
  apply ContinuousLinearMap.ext
  intro y
  simp [ContinuousLinearMap.mul_apply', ContinuousLinearMap.lsmul_apply]

lemma conv_comm {n : ℕ} (f g : (Fin n → ℝ) → ℝ) : conv f g = conv g f := by
  have hflip : (ContinuousLinearMap.mul ℝ ℝ).flip = ContinuousLinearMap.mul ℝ ℝ := by
    apply ContinuousLinearMap.ext
    intro x
    apply ContinuousLinearMap.ext
    intro y
    simp [ContinuousLinearMap.flip_apply, ContinuousLinearMap.mul_apply', mul_comm]
  unfold conv
  rw [← MeasureTheory.convolution_flip, hflip]

lemma lintegral_rpow_lintegral_enorm_conv_le {n : ℕ} {p : ℝ≥0∞}
    (hp1 : 1 ≤ p) (hptop : p ≠ ⊤)
    {g h : (Fin n → ℝ) → ℝ}
    (hg : AEStronglyMeasurable g volume) (hh : AEStronglyMeasurable h volume) :
    ∫⁻ x, (∫⁻ t, ‖g t‖ₑ * ‖h (x - t)‖ₑ ∂volume) ^ p.toReal ∂volume ≤
      (∫⁻ t, ‖g t‖ₑ ∂volume) ^ p.toReal * (∫⁻ x, ‖h x‖ₑ ^ p.toReal ∂volume) := by
  set q : ℝ := p.toReal
  have hq1 : 1 ≤ q := by
    rw [← ENNReal.toReal_one]
    exact ENNReal.toReal_mono hptop hp1
  have hq0 : 0 < q := zero_lt_one.trans_le hq1
  have hq0' : 0 ≤ q := hq0.le
  have hq_ne : q ≠ 0 := hq0.ne'
  have ha : 0 ≤ 1 / q := by positivity
  have hb : 0 ≤ 1 - 1 / q := by
    rw [sub_nonneg, div_le_one hq0]
    exact hq1
  have hab : 1 / q + (1 - 1 / q) = 1 := by ring
  have hqm1 : 0 ≤ q - 1 := sub_nonneg.mpr hq1
  set I1 : ℝ≥0∞ := ∫⁻ t, ‖g t‖ₑ ∂volume
  have hpt : ∀ x : Fin n → ℝ,
      (∫⁻ t, ‖g t‖ₑ * ‖h (x - t)‖ₑ ∂volume) ^ q ≤
        (∫⁻ t, ‖g t‖ₑ * ‖h (x - t)‖ₑ ^ q ∂volume) * I1 ^ (q - 1) := by
    intro x
    have h_eq : ∀ t : Fin n → ℝ,
        ‖g t‖ₑ * ‖h (x - t)‖ₑ =
          (‖g t‖ₑ * ‖h (x - t)‖ₑ ^ q) ^ (1 / q) * ‖g t‖ₑ ^ (1 - 1 / q) := by
      intro t
      rw [ENNReal.mul_rpow_of_nonneg _ _ ha, ← ENNReal.rpow_mul, mul_one_div_cancel hq_ne,
        ENNReal.rpow_one, mul_right_comm, ← ENNReal.rpow_add_of_nonneg _ _ ha hb,
        hab, ENNReal.rpow_one]
    have hmeas_hx : AEMeasurable (fun t : Fin n → ℝ => ‖h (x - t)‖ₑ) volume :=
      (hh.comp_quasiMeasurePreserving
        (MeasureTheory.quasiMeasurePreserving_sub_left_of_right_invariant volume x)).enorm
    have hmeas_F : AEMeasurable (fun t : Fin n → ℝ => ‖g t‖ₑ * ‖h (x - t)‖ₑ ^ q) volume :=
      hg.enorm.fun_mul (hmeas_hx.pow_const q)
    have h_holder :
        ∫⁻ t, ‖g t‖ₑ * ‖h (x - t)‖ₑ ∂volume ≤
          (∫⁻ t, ‖g t‖ₑ * ‖h (x - t)‖ₑ ^ q ∂volume) ^ (1 / q) * I1 ^ (1 - 1 / q) := by
      rw [lintegral_congr h_eq]
      exact ENNReal.lintegral_mul_norm_pow_le hmeas_F hg.enorm ha hb hab
    calc
      (∫⁻ t, ‖g t‖ₑ * ‖h (x - t)‖ₑ ∂volume) ^ q
        ≤ ((∫⁻ t, ‖g t‖ₑ * ‖h (x - t)‖ₑ ^ q ∂volume) ^ (1 / q) * I1 ^ (1 - 1 / q)) ^ q :=
          ENNReal.rpow_le_rpow h_holder hq0'
      _ = (∫⁻ t, ‖g t‖ₑ * ‖h (x - t)‖ₑ ^ q ∂volume) * I1 ^ (q - 1) := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ hq0', ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
            one_div_mul_cancel hq_ne, ENNReal.rpow_one,
            show (1 - 1 / q) * q = q - 1 by rw [sub_mul, one_mul, one_div_mul_cancel hq_ne]]
  have hmeas_prod : AEMeasurable
      (Function.uncurry fun x t : Fin n → ℝ => ‖g t‖ₑ * ‖h (x - t)‖ₑ ^ q)
      (volume.prod volume) :=
    hg.enorm.comp_snd.fun_mul
      ((hh.comp_quasiMeasurePreserving
        (MeasureTheory.quasiMeasurePreserving_sub_of_right_invariant volume volume)).enorm.pow_const q)
  calc
    ∫⁻ x, (∫⁻ t, ‖g t‖ₑ * ‖h (x - t)‖ₑ ∂volume) ^ q ∂volume
      ≤ ∫⁻ x, (∫⁻ t, ‖g t‖ₑ * ‖h (x - t)‖ₑ ^ q ∂volume) * I1 ^ (q - 1) ∂volume :=
        lintegral_mono hpt
    _ = (∫⁻ x, ∫⁻ t, ‖g t‖ₑ * ‖h (x - t)‖ₑ ^ q ∂volume ∂volume) * I1 ^ (q - 1) :=
        lintegral_mul_const'' _ hmeas_prod.lintegral_prod_right
    _ = (∫⁻ t, ∫⁻ x, ‖g t‖ₑ * ‖h (x - t)‖ₑ ^ q ∂volume ∂volume) * I1 ^ (q - 1) := by
        rw [lintegral_lintegral_swap hmeas_prod]
    _ = (∫⁻ t, ‖g t‖ₑ * (∫⁻ x, ‖h (x - t)‖ₑ ^ q ∂volume) ∂volume) * I1 ^ (q - 1) := by
        congr 1
        refine lintegral_congr fun t => ?_
        exact lintegral_const_mul' (‖g t‖ₑ) _ enorm_ne_top
    _ = (∫⁻ t, ‖g t‖ₑ * (∫⁻ x, ‖h x‖ₑ ^ q ∂volume) ∂volume) * I1 ^ (q - 1) := by
        congr 1
        refine lintegral_congr fun t => ?_
        congr 1
        exact MeasureTheory.lintegral_sub_right_eq_self (fun x => ‖h x‖ₑ ^ q) t
    _ = (I1 * (∫⁻ x, ‖h x‖ₑ ^ q ∂volume)) * I1 ^ (q - 1) := by
        rw [lintegral_mul_const'' _ hg.enorm]
    _ = I1 ^ q * (∫⁻ x, ‖h x‖ₑ ^ q ∂volume) := by
        rw [mul_right_comm]
        congr 1
        conv_lhs => arg 1; rw [← ENNReal.rpow_one I1]
        rw [← ENNReal.rpow_add_of_nonneg (1 : ℝ) (q - 1) zero_le_one hqm1,
          show (1 : ℝ) + (q - 1) = q by ring]

lemma eLpNorm_conv_le {n : ℕ} {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hptop : p ≠ ⊤)
    {g h : (Fin n → ℝ) → ℝ}
    (hg : AEStronglyMeasurable g volume) (hh : AEStronglyMeasurable h volume) :
    eLpNorm (conv g h) p volume ≤ eLpNorm g 1 volume * eLpNorm h p volume := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp1).ne'
  have hq1 : 1 ≤ p.toReal := by
    rw [← ENNReal.toReal_one]
    exact ENNReal.toReal_mono hptop hp1
  have hq0 : 0 < p.toReal := zero_lt_one.trans_le hq1
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hptop,
    eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hptop,
    eLpNorm_one_eq_lintegral_enorm]
  have h1 : ∀ x : Fin n → ℝ, ‖conv g h x‖ₑ ≤ ∫⁻ t, ‖g t‖ₑ * ‖h (x - t)‖ₑ ∂volume := by
    intro x
    rw [conv, MeasureTheory.convolution_mul]
    calc
      ‖∫ t, g t * h (x - t) ∂volume‖ₑ ≤ ∫⁻ t, ‖g t * h (x - t)‖ₑ ∂volume :=
        enorm_integral_le_lintegral_enorm _
      _ = ∫⁻ t, ‖g t‖ₑ * ‖h (x - t)‖ₑ ∂volume := by
        refine lintegral_congr fun t => ?_
        simp only [enorm_eq_nnnorm, nnnorm_mul, ENNReal.coe_mul]
  calc
    (∫⁻ x, ‖conv g h x‖ₑ ^ p.toReal ∂volume) ^ (1 / p.toReal)
      ≤ (∫⁻ x, (∫⁻ t, ‖g t‖ₑ * ‖h (x - t)‖ₑ ∂volume) ^ p.toReal ∂volume) ^ (1 / p.toReal) :=
        ENNReal.rpow_le_rpow (lintegral_mono fun x => ENNReal.rpow_le_rpow (h1 x) hq0.le)
          (by positivity)
    _ ≤ ((∫⁻ t, ‖g t‖ₑ ∂volume) ^ p.toReal * (∫⁻ x, ‖h x‖ₑ ^ p.toReal ∂volume)) ^ (1 / p.toReal) :=
        ENNReal.rpow_le_rpow (lintegral_rpow_lintegral_enorm_conv_le hp1 hptop hg hh)
          (by positivity)
    _ = (∫⁻ t, ‖g t‖ₑ ∂volume) * (∫⁻ x, ‖h x‖ₑ ^ p.toReal ∂volume) ^ (1 / p.toReal) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
          mul_one_div_cancel hq0.ne', ENNReal.rpow_one]

lemma memLp_conv {n : ℕ} {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hptop : p ≠ ⊤)
    {g h : (Fin n → ℝ) → ℝ} (hg : MemLp g 1 volume) (hh : MemLp h p volume) :
    MemLp (conv g h) p volume := by
  refine ⟨(hg.aestronglyMeasurable.convolution_integrand
      (ContinuousLinearMap.mul ℝ ℝ) hh.aestronglyMeasurable).integral_prod_right', ?_⟩
  exact (eLpNorm_conv_le hp1 hptop hg.aestronglyMeasurable hh.aestronglyMeasurable).trans_lt
    (ENNReal.mul_lt_top hg.eLpNorm_lt_top hh.eLpNorm_lt_top)

lemma ae_convolutionExistsAt_of_memLp {n : ℕ} {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hptop : p ≠ ⊤)
    {g h : (Fin n → ℝ) → ℝ} (hg : MemLp g 1 volume) (hh : MemLp h p volume) :
    ∀ᵐ x ∂volume, ConvolutionExistsAt g h x (ContinuousLinearMap.mul ℝ ℝ) volume := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp1).ne'
  have hq0 : 0 < p.toReal := ENNReal.toReal_pos hp0 hptop
  have hmeas_prod : AEMeasurable
      (Function.uncurry fun x t : Fin n → ℝ => ‖g t‖ₑ * ‖h (x - t)‖ₑ)
      (volume.prod volume) :=
    hg.aestronglyMeasurable.enorm.comp_snd.fun_mul
      (hh.aestronglyMeasurable.comp_quasiMeasurePreserving
        (MeasureTheory.quasiMeasurePreserving_sub_of_right_invariant volume volume)).enorm
  have hfin : ∫⁻ x, (∫⁻ t, ‖g t‖ₑ * ‖h (x - t)‖ₑ ∂volume) ^ p.toReal ∂volume < ⊤ := by
    refine (lintegral_rpow_lintegral_enorm_conv_le hp1 hptop
      hg.aestronglyMeasurable hh.aestronglyMeasurable).trans_lt ?_
    refine ENNReal.mul_lt_top ?_ ?_
    · rw [← eLpNorm_one_eq_lintegral_enorm]
      exact ENNReal.rpow_lt_top_of_nonneg hq0.le hg.eLpNorm_ne_top
    · exact lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top hp0 hptop hh.eLpNorm_lt_top
  have hae : ∀ᵐ x ∂volume, (∫⁻ t, ‖g t‖ₑ * ‖h (x - t)‖ₑ ∂volume) ^ p.toReal < ⊤ :=
    ae_lt_top' (hmeas_prod.lintegral_prod_right.pow_const p.toReal) hfin.ne
  filter_upwards [hae] with x hx
  refine ⟨hg.aestronglyMeasurable.convolution_integrand_snd
    (ContinuousLinearMap.mul ℝ ℝ) hh.aestronglyMeasurable x, ?_⟩
  rw [hasFiniteIntegral_iff_enorm]
  have hlt : ∫⁻ t, ‖g t‖ₑ * ‖h (x - t)‖ₑ ∂volume < ⊤ :=
    (ENNReal.rpow_lt_top_iff_of_pos hq0).mp hx
  refine lt_of_eq_of_lt ?_ hlt
  refine lintegral_congr fun t => ?_
  simp only [ContinuousLinearMap.mul_apply', enorm_eq_nnnorm, nnnorm_mul, ENNReal.coe_mul]

lemma conv_assoc_ae {n : ℕ} {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hptop : p ≠ ⊤)
    {g₁ g₂ h : (Fin n → ℝ) → ℝ}
    (hg₁ : MemLp g₁ 1 volume) (hg₂ : MemLp g₂ 1 volume) (hh : MemLp h p volume) :
    conv (conv g₁ g₂) h =ᵐ[volume] conv g₁ (conv g₂ h) := by
  have hg₁₂ : ∀ᵐ y ∂volume, ConvolutionExistsAt g₁ g₂ y (ContinuousLinearMap.mul ℝ ℝ) volume :=
    (memLp_one_iff_integrable.mp hg₁).ae_convolution_exists (ContinuousLinearMap.mul ℝ ℝ)
      (memLp_one_iff_integrable.mp hg₂)
  have hg₂h : ∀ᵐ x ∂volume,
      ConvolutionExistsAt (fun t => ‖g₂ t‖) (fun t => ‖h t‖) x
        (ContinuousLinearMap.mul ℝ ℝ) volume :=
    ae_convolutionExistsAt_of_memLp hp1 hptop hg₂.norm hh.norm
  have hnorm_conv : MemLp (conv (fun t => ‖g₂ t‖) (fun t => ‖h t‖)) p volume :=
    memLp_conv hp1 hptop hg₂.norm hh.norm
  have hg₁₂h : ∀ᵐ x₀ ∂volume,
      ConvolutionExistsAt (fun t => ‖g₁ t‖) (conv (fun t => ‖g₂ t‖) (fun t => ‖h t‖))
        x₀ (ContinuousLinearMap.mul ℝ ℝ) volume :=
    ae_convolutionExistsAt_of_memLp hp1 hptop hg₁.norm hnorm_conv
  filter_upwards [hg₁₂h] with x₀ hx₀
  exact MeasureTheory.convolution_assoc
    (ContinuousLinearMap.mul ℝ ℝ) (ContinuousLinearMap.mul ℝ ℝ)
    (ContinuousLinearMap.mul ℝ ℝ) (ContinuousLinearMap.mul ℝ ℝ)
    (fun a b c => by simp [ContinuousLinearMap.mul_apply', mul_assoc])
    hg₁.aestronglyMeasurable hg₂.aestronglyMeasurable hh.aestronglyMeasurable
    hg₁₂ hg₂h hx₀

/-! Section 2: Convolution as a continuous bilinear map on Lp spaces -/

noncomputable def lpConv {n : ℕ} {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hptop : p ≠ ⊤)
    (g : Lp ℝ 1 (volume : Measure (Fin n → ℝ)))
    (h : Lp ℝ p (volume : Measure (Fin n → ℝ))) : Lp ℝ p (volume : Measure (Fin n → ℝ)) :=
  (memLp_conv hp1 hptop (Lp.memLp g) (Lp.memLp h)).toLp (conv (⇑g) (⇑h))

lemma coeFn_lpConv {n : ℕ} {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hptop : p ≠ ⊤)
    (g : Lp ℝ 1 (volume : Measure (Fin n → ℝ)))
    (h : Lp ℝ p (volume : Measure (Fin n → ℝ))) :
    ⇑(lpConv hp1 hptop g h) =ᵐ[volume] conv (⇑g) (⇑h) :=
  MemLp.coeFn_toLp _

lemma lpConv_toLp {n : ℕ} {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hptop : p ≠ ⊤)
    {g h : (Fin n → ℝ) → ℝ} (hg : MemLp g 1 volume) (hh : MemLp h p volume) :
    lpConv hp1 hptop (hg.toLp g) (hh.toLp h) = (memLp_conv hp1 hptop hg hh).toLp (conv g h) := by
  apply Lp.ext
  have hcongr : conv (⇑(hg.toLp g)) (⇑(hh.toLp h)) = conv g h :=
    MeasureTheory.convolution_congr (ContinuousLinearMap.mul ℝ ℝ) hg.coeFn_toLp hh.coeFn_toLp
  filter_upwards [coeFn_lpConv hp1 hptop (hg.toLp g) (hh.toLp h),
    (memLp_conv hp1 hptop hg hh).coeFn_toLp] with x hx₁ hx₂
  rw [hx₁, hx₂, hcongr]

lemma norm_lpConv_le {n : ℕ} {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hptop : p ≠ ⊤)
    (g : Lp ℝ 1 (volume : Measure (Fin n → ℝ)))
    (h : Lp ℝ p (volume : Measure (Fin n → ℝ))) :
    ‖lpConv hp1 hptop g h‖ ≤ ‖g‖ * ‖h‖ := by
  rw [lpConv, Lp.norm_toLp, Lp.norm_def, Lp.norm_def, ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top (Lp.eLpNorm_ne_top g) (Lp.eLpNorm_ne_top h))
    (eLpNorm_conv_le hp1 hptop (Lp.aestronglyMeasurable g) (Lp.aestronglyMeasurable h))

lemma lpConv_add_right {n : ℕ} {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hptop : p ≠ ⊤)
    (g : Lp ℝ 1 (volume : Measure (Fin n → ℝ)))
    (h₁ h₂ : Lp ℝ p (volume : Measure (Fin n → ℝ))) :
    lpConv hp1 hptop g (h₁ + h₂) = lpConv hp1 hptop g h₁ + lpConv hp1 hptop g h₂ := by
  apply Lp.ext
  have h1 := ae_convolutionExistsAt_of_memLp hp1 hptop (Lp.memLp g) (Lp.memLp h₁)
  have h2 := ae_convolutionExistsAt_of_memLp hp1 hptop (Lp.memLp g) (Lp.memLp h₂)
  have hcongr : conv (⇑g) (⇑(h₁ + h₂)) = conv (⇑g) (⇑h₁ + ⇑h₂) :=
    MeasureTheory.convolution_congr (ContinuousLinearMap.mul ℝ ℝ)
      EventuallyEq.rfl (Lp.coeFn_add h₁ h₂)
  filter_upwards [coeFn_lpConv hp1 hptop g (h₁ + h₂),
    Lp.coeFn_add (lpConv hp1 hptop g h₁) (lpConv hp1 hptop g h₂),
    coeFn_lpConv hp1 hptop g h₁, coeFn_lpConv hp1 hptop g h₂, h1, h2]
    with x hx hadd hx₁ hx₂ hex₁ hex₂
  rw [hx, hadd, Pi.add_apply, hx₁, hx₂, hcongr]
  exact hex₁.distrib_add hex₂

lemma lpConv_add_left {n : ℕ} {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hptop : p ≠ ⊤)
    (g₁ g₂ : Lp ℝ 1 (volume : Measure (Fin n → ℝ)))
    (h : Lp ℝ p (volume : Measure (Fin n → ℝ))) :
    lpConv hp1 hptop (g₁ + g₂) h = lpConv hp1 hptop g₁ h + lpConv hp1 hptop g₂ h := by
  apply Lp.ext
  have h1 := ae_convolutionExistsAt_of_memLp hp1 hptop (Lp.memLp g₁) (Lp.memLp h)
  have h2 := ae_convolutionExistsAt_of_memLp hp1 hptop (Lp.memLp g₂) (Lp.memLp h)
  have hcongr : conv (⇑(g₁ + g₂)) (⇑h) = conv (⇑g₁ + ⇑g₂) (⇑h) :=
    MeasureTheory.convolution_congr (ContinuousLinearMap.mul ℝ ℝ)
      (Lp.coeFn_add g₁ g₂) EventuallyEq.rfl
  filter_upwards [coeFn_lpConv hp1 hptop (g₁ + g₂) h,
    Lp.coeFn_add (lpConv hp1 hptop g₁ h) (lpConv hp1 hptop g₂ h),
    coeFn_lpConv hp1 hptop g₁ h, coeFn_lpConv hp1 hptop g₂ h, h1, h2]
    with x hx hadd hx₁ hx₂ hex₁ hex₂
  rw [hx, hadd, Pi.add_apply, hx₁, hx₂, hcongr]
  exact hex₁.add_distrib hex₂

lemma lpConv_smul_right {n : ℕ} {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hptop : p ≠ ⊤)
    (c : ℝ) (g : Lp ℝ 1 (volume : Measure (Fin n → ℝ)))
    (h : Lp ℝ p (volume : Measure (Fin n → ℝ))) :
    lpConv hp1 hptop g (c • h) = c • lpConv hp1 hptop g h := by
  apply Lp.ext
  have hcongr : conv (⇑g) (⇑(c • h)) = conv (⇑g) (c • ⇑h) :=
    MeasureTheory.convolution_congr (ContinuousLinearMap.mul ℝ ℝ)
      EventuallyEq.rfl (Lp.coeFn_smul c h)
  filter_upwards [coeFn_lpConv hp1 hptop g (c • h),
    Lp.coeFn_smul c (lpConv hp1 hptop g h),
    coeFn_lpConv hp1 hptop g h] with x hx hsmul hgh
  rw [hx, hsmul, Pi.smul_apply, hgh, hcongr]
  exact congr_fun
    (MeasureTheory.convolution_smul (L := ContinuousLinearMap.mul ℝ ℝ)
      (f := (⇑g : (Fin n → ℝ) → ℝ)) (g := (⇑h : (Fin n → ℝ) → ℝ)) (y := c)) x

lemma lpConv_smul_left {n : ℕ} {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hptop : p ≠ ⊤)
    (c : ℝ) (g : Lp ℝ 1 (volume : Measure (Fin n → ℝ)))
    (h : Lp ℝ p (volume : Measure (Fin n → ℝ))) :
    lpConv hp1 hptop (c • g) h = c • lpConv hp1 hptop g h := by
  apply Lp.ext
  have hcongr : conv (⇑(c • g)) (⇑h) = conv (c • ⇑g) (⇑h) :=
    MeasureTheory.convolution_congr (ContinuousLinearMap.mul ℝ ℝ)
      (Lp.coeFn_smul c g) EventuallyEq.rfl
  filter_upwards [coeFn_lpConv hp1 hptop (c • g) h,
    Lp.coeFn_smul c (lpConv hp1 hptop g h),
    coeFn_lpConv hp1 hptop g h] with x hx hsmul hgh
  rw [hx, hsmul, Pi.smul_apply, hgh, hcongr]
  exact congr_fun
    (MeasureTheory.smul_convolution (L := ContinuousLinearMap.mul ℝ ℝ)
      (f := (⇑g : (Fin n → ℝ) → ℝ)) (g := (⇑h : (Fin n → ℝ) → ℝ)) (y := c)) x

noncomputable def lpConvCLM {n : ℕ} {p : ℝ≥0∞} [hp : Fact (1 ≤ p)] (hptop : p ≠ ⊤) :
    Lp ℝ 1 (volume : Measure (Fin n → ℝ)) →L[ℝ]
      Lp ℝ p (volume : Measure (Fin n → ℝ)) →L[ℝ]
        Lp ℝ p (volume : Measure (Fin n → ℝ)) :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℝ (lpConv hp.out hptop)
      (lpConv_add_left hp.out hptop)
      (lpConv_smul_left hp.out hptop)
      (lpConv_add_right hp.out hptop)
      (lpConv_smul_right hp.out hptop))
    1
    (fun g h => by
      simpa only [LinearMap.mk₂_apply, one_mul] using norm_lpConv_le hp.out hptop g h)

lemma lpConvCLM_apply {n : ℕ} {p : ℝ≥0∞} [hp : Fact (1 ≤ p)] (hptop : p ≠ ⊤)
    (g : Lp ℝ 1 (volume : Measure (Fin n → ℝ)))
    (h : Lp ℝ p (volume : Measure (Fin n → ℝ))) :
    lpConvCLM hptop g h = lpConv hp.out hptop g h :=
  rfl

lemma norm_lpConvCLM_le {n : ℕ} {p : ℝ≥0∞} [hp : Fact (1 ≤ p)] (hptop : p ≠ ⊤)
    (g : Lp ℝ 1 (volume : Measure (Fin n → ℝ)))
    (h : Lp ℝ p (volume : Measure (Fin n → ℝ))) :
    ‖lpConvCLM hptop g h‖ ≤ ‖g‖ * ‖h‖ :=
  norm_lpConv_le hp.out hptop g h

lemma lpConv_assoc {n : ℕ} {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hptop : p ≠ ⊤)
    (g₁ g₂ : Lp ℝ 1 (volume : Measure (Fin n → ℝ)))
    (h : Lp ℝ p (volume : Measure (Fin n → ℝ))) :
    lpConv hp1 hptop (lpConv le_rfl ENNReal.one_ne_top g₁ g₂) h =
      lpConv hp1 hptop g₁ (lpConv hp1 hptop g₂ h) := by
  apply Lp.ext
  have hc1 : conv (⇑(lpConv le_rfl ENNReal.one_ne_top g₁ g₂)) (⇑h) =
      conv (conv (⇑g₁) (⇑g₂)) (⇑h) :=
    MeasureTheory.convolution_congr (ContinuousLinearMap.mul ℝ ℝ)
      (coeFn_lpConv le_rfl ENNReal.one_ne_top g₁ g₂) EventuallyEq.rfl
  have hc2 : conv (⇑g₁) (⇑(lpConv hp1 hptop g₂ h)) =
      conv (⇑g₁) (conv (⇑g₂) (⇑h)) :=
    MeasureTheory.convolution_congr (ContinuousLinearMap.mul ℝ ℝ)
      EventuallyEq.rfl (coeFn_lpConv hp1 hptop g₂ h)
  filter_upwards [coeFn_lpConv hp1 hptop (lpConv le_rfl ENNReal.one_ne_top g₁ g₂) h,
    coeFn_lpConv hp1 hptop g₁ (lpConv hp1 hptop g₂ h),
    conv_assoc_ae hp1 hptop (Lp.memLp g₁) (Lp.memLp g₂) (Lp.memLp h)] with x hx₁ hx₂ hassoc
  rw [hx₁, hx₂, hc1, hc2]
  exact hassoc

lemma lpConv_comm_one {n : ℕ}
    (g₁ g₂ : Lp ℝ 1 (volume : Measure (Fin n → ℝ))) :
    lpConv le_rfl ENNReal.one_ne_top g₁ g₂ = lpConv le_rfl ENNReal.one_ne_top g₂ g₁ := by
  apply Lp.ext
  filter_upwards [coeFn_lpConv le_rfl ENNReal.one_ne_top g₁ g₂,
    coeFn_lpConv le_rfl ENNReal.one_ne_top g₂ g₁] with x hx₁ hx₂
  rw [hx₁, hx₂, conv_comm]

/-! Section 3: Explicit approximate identity in L^1(Fin n -> R) -/

noncomputable def approxIdFun (n k : ℕ) : (Fin n → ℝ) → ℝ :=
  (Metric.closedBall (0 : Fin n → ℝ) (1 / ((k : ℝ) + 1))).indicator
    (fun _ => ((2 * (1 / ((k : ℝ) + 1))) ^ n)⁻¹)

lemma approxIdFun_nonneg (n k : ℕ) (x : Fin n → ℝ) : 0 ≤ approxIdFun n k x :=
  Set.indicator_nonneg (fun _ _ => by positivity) x

lemma approxIdFun_support_subset (n k : ℕ) :
    Function.support (approxIdFun n k) ⊆
      Metric.closedBall (0 : Fin n → ℝ) (1 / ((k : ℝ) + 1)) :=
  Set.support_indicator_subset

lemma approxIdFun_support_subset_one (n k : ℕ) :
    Function.support (approxIdFun n k) ⊆ Metric.closedBall (0 : Fin n → ℝ) 1 := by
  refine (approxIdFun_support_subset n k).trans (Metric.closedBall_subset_closedBall ?_)
  exact div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by positivity)

lemma approxIdFun_memLp (n k : ℕ) : MemLp (approxIdFun n k) 1 volume := by
  refine memLp_indicator_const 1 Metric.isClosed_closedBall.measurableSet _ (Or.inr ?_)
  rw [Real.volume_pi_closedBall 0 (by positivity)]
  exact ENNReal.ofReal_ne_top

lemma integral_approxIdFun (n k : ℕ) : ∫ x, approxIdFun n k x ∂volume = 1 := by
  unfold approxIdFun
  rw [integral_indicator Metric.isClosed_closedBall.measurableSet, setIntegral_const,
    measureReal_def, Real.volume_pi_closedBall 0 (by positivity), Fintype.card_fin,
    ENNReal.toReal_ofReal (by positivity), smul_eq_mul, mul_inv_cancel₀ (by positivity)]

lemma eLpNorm_approxIdFun_one (n k : ℕ) : eLpNorm (approxIdFun n k) 1 volume = 1 := by
  unfold approxIdFun
  rw [eLpNorm_indicator_const Metric.isClosed_closedBall.measurableSet one_ne_zero ENNReal.one_ne_top,
    ENNReal.toReal_one, div_one, ENNReal.rpow_one,
    Real.volume_pi_closedBall 0 (by positivity), Fintype.card_fin,
    Real.enorm_of_nonneg (by positivity),
    ← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ (by positivity), ENNReal.ofReal_one]

noncomputable def approxIdLp (n k : ℕ) : Lp ℝ 1 (volume : Measure (Fin n → ℝ)) :=
  (approxIdFun_memLp n k).toLp (approxIdFun n k)

lemma norm_approxIdLp (n k : ℕ) : ‖approxIdLp n k‖ = 1 := by
  rw [approxIdLp, Lp.norm_toLp, eLpNorm_approxIdFun_one, ENNReal.toReal_one]

lemma exists_approxId_conv_cc {n : ℕ} {p : ℝ≥0∞} (hp1 : 1 ≤ p) (hptop : p ≠ ⊤)
    {ψ : (Fin n → ℝ) → ℝ} (hψ_cont : Continuous ψ) (hψ_cs : HasCompactSupport ψ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℕ, ∀ k ≥ K,
      (eLpNorm (conv (approxIdFun n k) ψ - ψ) p volume).toReal < ε := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp1).ne'
  have hq0 : 0 < p.toReal := ENNReal.toReal_pos hp0 hptop
  let S : Set (Fin n → ℝ) := Metric.closedBall (0 : Fin n → ℝ) 1 + tsupport ψ
  have hS_compact : IsCompact S := (isCompact_closedBall 0 1).add hψ_cs
  have hS_meas : MeasurableSet S := hS_compact.isClosed.measurableSet
  have hS_fin : volume S < ⊤ := hS_compact.measure_lt_top
  have hS_pow_ne_top : volume S ^ (1 / p.toReal) ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (by positivity) hS_fin.ne
  set M : ℝ := (volume S ^ (1 / p.toReal)).toReal
  have hM : 0 ≤ M := ENNReal.toReal_nonneg
  let δ : ℝ := ε / (2 * (M + 1))
  have hδ : 0 < δ := by positivity
  have hδM : δ * M < ε := by
    have h1 : δ * M < δ * (M + 1) := mul_lt_mul_of_pos_left (lt_add_one M) hδ
    have hM1 : M + 1 ≠ 0 := by linarith
    have h2 : δ * (M + 1) = ε / 2 := by
      dsimp only [δ]
      field_simp
    linarith
  have hψ_uc : UniformContinuous ψ := hψ_cs.uniformContinuous_of_continuous hψ_cont
  obtain ⟨R, hRpos, hR⟩ := Metric.uniformContinuous_iff.mp hψ_uc δ hδ
  obtain ⟨K, hK⟩ := exists_nat_gt (2 / R)
  refine ⟨K, fun k hk => ?_⟩
  have h2R : 2 / ((k : ℝ) + 1) < R := by
    have hKk : (K : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
    have hlt : 2 / R < (k : ℝ) + 1 := by linarith
    rw [div_lt_iff₀ (by positivity)]
    have hlt' : 2 < ((k : ℝ) + 1) * R := (div_lt_iff₀ hRpos).mp hlt
    rwa [mul_comm]
  have hsupp_ball : Function.support (approxIdFun n k) ⊆ Metric.ball (0 : Fin n → ℝ) R := by
    refine (approxIdFun_support_subset n k).trans (Metric.closedBall_subset_ball ?_)
    exact lt_trans (div_lt_div_of_pos_right one_lt_two (by positivity)) h2R
  have hdist : ∀ x₀ : Fin n → ℝ, dist (conv (approxIdFun n k) ψ x₀) (ψ x₀) ≤ δ := by
    intro x₀
    rw [conv, mul_eq_lsmul]
    exact MeasureTheory.dist_convolution_le hδ.le hsupp_ball (approxIdFun_nonneg n k)
      (integral_approxIdFun n k) hψ_cont.aestronglyMeasurable
      (fun x hx => (hR (Metric.mem_ball.mp hx)).le)
  have hsupp1 : Function.support (conv (approxIdFun n k) ψ) ⊆ S := by
    unfold conv
    exact (MeasureTheory.support_convolution_subset (ContinuousLinearMap.mul ℝ ℝ)).trans
      (Set.add_subset_add (approxIdFun_support_subset_one n k) (subset_tsupport ψ))
  have hsupp2 : Function.support ψ ⊆ S := by
    intro x hx
    simpa only [zero_add] using
      Set.add_mem_add (Metric.mem_closedBall_self (x := (0 : Fin n → ℝ)) zero_le_one)
        (subset_tsupport ψ hx)
  have hbound : eLpNorm (conv (approxIdFun n k) ψ - ψ) p volume ≤
      ENNReal.ofReal δ * volume S ^ (1 / p.toReal) :=
    MeasureTheory.eLpNorm_sub_le_of_dist_bdd volume hptop hS_meas hδ.le hdist hsupp1 hsupp2
  calc
    (eLpNorm (conv (approxIdFun n k) ψ - ψ) p volume).toReal
      ≤ (ENNReal.ofReal δ * volume S ^ (1 / p.toReal)).toReal :=
        ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hS_pow_ne_top) hbound
    _ = δ * M := by rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hδ.le]
    _ < ε := hδM

lemma exists_approxId_conv_lp {n : ℕ} {p : ℝ≥0∞} [hp : Fact (1 ≤ p)] (hptop : p ≠ ⊤)
    (φ : Lp ℝ p (volume : Measure (Fin n → ℝ))) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℕ, ∀ k ≥ K, ‖lpConvCLM hptop (approxIdLp n k) φ - φ‖ < ε := by
  let ε₃ : ℝ := ε / 3
  have hε₃ : 0 < ε₃ := by positivity
  have hε₃_ne : ENNReal.ofReal ε₃ ≠ 0 := (ENNReal.ofReal_pos.mpr hε₃).ne'
  obtain ⟨ψ, hψ_cs, hψ_dist, hψ_cont, hψ_mem⟩ :=
    (Lp.memLp φ).exists_hasCompactSupport_eLpNorm_sub_le hptop hε₃_ne
  let ψLp : Lp ℝ p (volume : Measure (Fin n → ℝ)) := hψ_mem.toLp ψ
  have hφψ : ‖φ - ψLp‖ ≤ ε₃ := by
    rw [Lp.norm_def]
    have heq : eLpNorm (⇑(φ - ψLp)) p volume = eLpNorm (⇑φ - ψ) p volume :=
      eLpNorm_congr_ae ((Lp.coeFn_sub φ ψLp).trans (EventuallyEq.rfl.sub hψ_mem.coeFn_toLp))
    rw [heq]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hψ_dist).trans_eq
      (ENNReal.toReal_ofReal hε₃.le)
  obtain ⟨K, hK⟩ := exists_approxId_conv_cc hp.out hptop hψ_cont hψ_cs hε₃
  refine ⟨K, fun k hk => ?_⟩
  have hsplit :
      lpConvCLM hptop (approxIdLp n k) φ - φ =
        lpConvCLM hptop (approxIdLp n k) (φ - ψLp) +
          (lpConvCLM hptop (approxIdLp n k) ψLp - ψLp) + (ψLp - φ) := by
    rw [map_sub]
    abel
  have hterm1 : ‖lpConvCLM hptop (approxIdLp n k) (φ - ψLp)‖ ≤ ε₃ := by
    calc
      ‖lpConvCLM hptop (approxIdLp n k) (φ - ψLp)‖
        ≤ ‖approxIdLp n k‖ * ‖φ - ψLp‖ := norm_lpConvCLM_le hptop _ _
      _ = ‖φ - ψLp‖ := by rw [norm_approxIdLp, one_mul]
      _ ≤ ε₃ := hφψ
  have hterm2 : ‖lpConvCLM hptop (approxIdLp n k) ψLp - ψLp‖ < ε₃ := by
    rw [Lp.norm_def]
    have hlp : lpConvCLM hptop (approxIdLp n k) ψLp =
        (memLp_conv hp.out hptop (approxIdFun_memLp n k) hψ_mem).toLp (conv (approxIdFun n k) ψ) :=
      lpConv_toLp hp.out hptop (approxIdFun_memLp n k) hψ_mem
    have heq : eLpNorm (⇑(lpConvCLM hptop (approxIdLp n k) ψLp - ψLp)) p volume =
        eLpNorm (conv (approxIdFun n k) ψ - ψ) p volume := by
      refine eLpNorm_congr_ae ?_
      rw [hlp]
      exact (Lp.coeFn_sub _ _).trans
        (((memLp_conv hp.out hptop (approxIdFun_memLp n k) hψ_mem).coeFn_toLp).sub
          hψ_mem.coeFn_toLp)
    rw [heq]
    exact hK k hk
  have hterm3 : ‖ψLp - φ‖ ≤ ε₃ := by
    rw [norm_sub_rev]
    exact hφψ
  calc
    ‖lpConvCLM hptop (approxIdLp n k) φ - φ‖
      = ‖lpConvCLM hptop (approxIdLp n k) (φ - ψLp) +
          (lpConvCLM hptop (approxIdLp n k) ψLp - ψLp) + (ψLp - φ)‖ := by rw [hsplit]
    _ ≤ ‖lpConvCLM hptop (approxIdLp n k) (φ - ψLp) +
          (lpConvCLM hptop (approxIdLp n k) ψLp - ψLp)‖ + ‖ψLp - φ‖ := norm_add_le _ _
    _ ≤ ‖lpConvCLM hptop (approxIdLp n k) (φ - ψLp)‖ +
          ‖lpConvCLM hptop (approxIdLp n k) ψLp - ψLp‖ + ‖ψLp - φ‖ := by
        gcongr
        exact norm_add_le _ _
    _ < ε₃ + ε₃ + ε₃ := by linarith
    _ = ε := by dsimp only [ε₃]; ring

/-! Section 4: Explicit Cohen-Hewitt operator T_u and its Neumann-series inverse S_u -/

noncomputable def iterConv {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hptop : p ≠ ⊤)
    (u : Lp ℝ 1 (volume : Measure (Fin n → ℝ))) :
    ℕ → Lp ℝ p (volume : Measure (Fin n → ℝ)) → Lp ℝ p (volume : Measure (Fin n → ℝ))
  | 0, x => x
  | j + 1, x => lpConvCLM hptop u (iterConv hptop u j x)

lemma norm_iterConv_le {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hptop : p ≠ ⊤)
    {u : Lp ℝ 1 (volume : Measure (Fin n → ℝ))} (hu : ‖u‖ ≤ 1) :
    ∀ (j : ℕ) (x : Lp ℝ p (volume : Measure (Fin n → ℝ))),
      ‖iterConv hptop u j x‖ ≤ ‖x‖
  | 0, _ => le_rfl
  | j + 1, x => by
    calc
      ‖lpConvCLM hptop u (iterConv hptop u j x)‖
        ≤ ‖u‖ * ‖iterConv hptop u j x‖ := norm_lpConvCLM_le hptop _ _
      _ ≤ 1 * ‖x‖ := mul_le_mul hu (norm_iterConv_le hptop hu j x) (norm_nonneg _) zero_le_one
      _ = ‖x‖ := one_mul _

lemma iterConv_add {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hptop : p ≠ ⊤)
    (u : Lp ℝ 1 (volume : Measure (Fin n → ℝ))) :
    ∀ (j : ℕ) (x y : Lp ℝ p (volume : Measure (Fin n → ℝ))),
      iterConv hptop u j (x + y) = iterConv hptop u j x + iterConv hptop u j y
  | 0, _, _ => rfl
  | j + 1, x, y => by
    simp only [iterConv, iterConv_add hptop u j x y, map_add]

lemma iterConv_sub {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hptop : p ≠ ⊤)
    (u : Lp ℝ 1 (volume : Measure (Fin n → ℝ))) :
    ∀ (j : ℕ) (x y : Lp ℝ p (volume : Measure (Fin n → ℝ))),
      iterConv hptop u j (x - y) = iterConv hptop u j x - iterConv hptop u j y
  | 0, _, _ => rfl
  | j + 1, x, y => by
    simp only [iterConv, iterConv_sub hptop u j x y, map_sub]

lemma iterConv_smul {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hptop : p ≠ ⊤)
    (u : Lp ℝ 1 (volume : Measure (Fin n → ℝ))) (c : ℝ) :
    ∀ (j : ℕ) (x : Lp ℝ p (volume : Measure (Fin n → ℝ))),
      iterConv hptop u j (c • x) = c • iterConv hptop u j x
  | 0, _ => rfl
  | j + 1, x => by
    simp only [iterConv, iterConv_smul hptop u c j x, map_smul]

lemma iterConv_comm {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hptop : p ≠ ⊤)
    (u : Lp ℝ 1 (volume : Measure (Fin n → ℝ))) :
    ∀ (j : ℕ) (x : Lp ℝ p (volume : Measure (Fin n → ℝ))),
      lpConvCLM hptop u (iterConv hptop u j x) = iterConv hptop u j (lpConvCLM hptop u x)
  | 0, _ => rfl
  | j + 1, x => by
    simp only [iterConv, iterConv_comm hptop u j x]

noncomputable def cohenT {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hptop : p ≠ ⊤)
    (u : Lp ℝ 1 (volume : Measure (Fin n → ℝ)))
    (x : Lp ℝ p (volume : Measure (Fin n → ℝ))) : Lp ℝ p (volume : Measure (Fin n → ℝ)) :=
  (2 / 3 : ℝ) • x + (1 / 3 : ℝ) • lpConvCLM hptop u x

noncomputable def cohenS {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hptop : p ≠ ⊤)
    (u : Lp ℝ 1 (volume : Measure (Fin n → ℝ)))
    (x : Lp ℝ p (volume : Measure (Fin n → ℝ))) : Lp ℝ p (volume : Measure (Fin n → ℝ)) :=
  (3 / 2 : ℝ) • ∑' j : ℕ, ((-1 / 2 : ℝ) ^ j) • iterConv hptop u j x

lemma cohenS_summable {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hptop : p ≠ ⊤)
    {u : Lp ℝ 1 (volume : Measure (Fin n → ℝ))} (hu : ‖u‖ ≤ 1)
    (x : Lp ℝ p (volume : Measure (Fin n → ℝ))) :
    Summable (fun j : ℕ => ((-1 / 2 : ℝ) ^ j) • iterConv hptop u j x) := by
  refine Summable.of_norm_bounded (summable_geometric_two.mul_right ‖x‖) fun j => ?_
  rw [norm_smul, Real.norm_eq_abs, abs_pow, show |(-1 / 2 : ℝ)| = 1 / 2 by norm_num]
  exact mul_le_mul_of_nonneg_left (norm_iterConv_le hptop hu j x) (by positivity)

lemma norm_cohenS_le {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hptop : p ≠ ⊤)
    {u : Lp ℝ 1 (volume : Measure (Fin n → ℝ))} (hu : ‖u‖ ≤ 1)
    (x : Lp ℝ p (volume : Measure (Fin n → ℝ))) :
    ‖cohenS hptop u x‖ ≤ 3 * ‖x‖ := by
  rw [cohenS, norm_smul, Real.norm_of_nonneg (by positivity)]
  have htsum : ‖∑' j : ℕ, ((-1 / 2 : ℝ) ^ j) • iterConv hptop u j x‖ ≤ 2 * ‖x‖ := by
    refine tsum_of_norm_bounded (hasSum_geometric_two.mul_right ‖x‖) fun j => ?_
    rw [norm_smul, Real.norm_eq_abs, abs_pow, show |(-1 / 2 : ℝ)| = 1 / 2 by norm_num]
    exact mul_le_mul_of_nonneg_left (norm_iterConv_le hptop hu j x) (by positivity)
  calc
    (3 / 2 : ℝ) * ‖∑' j : ℕ, ((-1 / 2 : ℝ) ^ j) • iterConv hptop u j x‖
      ≤ (3 / 2 : ℝ) * (2 * ‖x‖) := mul_le_mul_of_nonneg_left htsum (by positivity)
    _ = 3 * ‖x‖ := by ring

lemma cohenS_add {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hptop : p ≠ ⊤)
    {u : Lp ℝ 1 (volume : Measure (Fin n → ℝ))} (hu : ‖u‖ ≤ 1)
    (x y : Lp ℝ p (volume : Measure (Fin n → ℝ))) :
    cohenS hptop u (x + y) = cohenS hptop u x + cohenS hptop u y := by
  unfold cohenS
  have hfun : (fun j : ℕ => ((-1 / 2 : ℝ) ^ j) • iterConv hptop u j (x + y)) =
      fun j : ℕ =>
        ((-1 / 2 : ℝ) ^ j) • iterConv hptop u j x + ((-1 / 2 : ℝ) ^ j) • iterConv hptop u j y := by
    ext j
    rw [iterConv_add, smul_add]
  rw [hfun, ((cohenS_summable hptop hu x).hasSum.add (cohenS_summable hptop hu y).hasSum).tsum_eq,
    smul_add]

lemma cohenS_sub {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hptop : p ≠ ⊤)
    {u : Lp ℝ 1 (volume : Measure (Fin n → ℝ))} (hu : ‖u‖ ≤ 1)
    (x y : Lp ℝ p (volume : Measure (Fin n → ℝ))) :
    cohenS hptop u (x - y) = cohenS hptop u x - cohenS hptop u y := by
  unfold cohenS
  have hfun : (fun j : ℕ => ((-1 / 2 : ℝ) ^ j) • iterConv hptop u j (x - y)) =
      fun j : ℕ =>
        ((-1 / 2 : ℝ) ^ j) • iterConv hptop u j x - ((-1 / 2 : ℝ) ^ j) • iterConv hptop u j y := by
    ext j
    rw [iterConv_sub, smul_sub]
  rw [hfun, ((cohenS_summable hptop hu x).hasSum.sub (cohenS_summable hptop hu y).hasSum).tsum_eq,
    smul_sub]

lemma cohenS_smul {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hptop : p ≠ ⊤)
    (u : Lp ℝ 1 (volume : Measure (Fin n → ℝ))) (c : ℝ)
    (x : Lp ℝ p (volume : Measure (Fin n → ℝ))) :
    cohenS hptop u (c • x) = c • cohenS hptop u x := by
  unfold cohenS
  have hfun : (fun j : ℕ => ((-1 / 2 : ℝ) ^ j) • iterConv hptop u j (c • x)) =
      fun j : ℕ => c • (((-1 / 2 : ℝ) ^ j) • iterConv hptop u j x) := by
    ext j
    rw [iterConv_smul, smul_comm]
  rw [hfun, tsum_const_smul'', smul_comm]

lemma lpConvCLM_cohenS {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hptop : p ≠ ⊤)
    {u : Lp ℝ 1 (volume : Measure (Fin n → ℝ))} (hu : ‖u‖ ≤ 1)
    (x : Lp ℝ p (volume : Measure (Fin n → ℝ))) :
    lpConvCLM hptop u (cohenS hptop u x) = cohenS hptop u (lpConvCLM hptop u x) := by
  unfold cohenS
  rw [map_smul, (lpConvCLM hptop u).map_tsum (cohenS_summable hptop hu x)]
  congr 1
  refine tsum_congr fun j => ?_
  rw [map_smul, iterConv_comm]

lemma cohenT_cohenS {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hptop : p ≠ ⊤)
    {u : Lp ℝ 1 (volume : Measure (Fin n → ℝ))} (hu : ‖u‖ ≤ 1)
    (x : Lp ℝ p (volume : Measure (Fin n → ℝ))) :
    cohenT hptop u (cohenS hptop u x) = x := by
  have hsum := cohenS_summable hptop hu x
  set S0 : Lp ℝ p (volume : Measure (Fin n → ℝ)) :=
    ∑' j : ℕ, ((-1 / 2 : ℝ) ^ j) • iterConv hptop u j x
  have hS0 : S0 = x + (-1 / 2 : ℝ) • lpConvCLM hptop u S0 := by
    calc
      S0 = ((-1 / 2 : ℝ) ^ 0) • iterConv hptop u 0 x +
            ∑' j : ℕ, ((-1 / 2 : ℝ) ^ (j + 1)) • iterConv hptop u (j + 1) x :=
        hsum.tsum_eq_zero_add
      _ = x + ∑' j : ℕ, (-1 / 2 : ℝ) •
            lpConvCLM hptop u (((-1 / 2 : ℝ) ^ j) • iterConv hptop u j x) := by
        rw [pow_zero, one_smul]
        congr 1
        refine tsum_congr fun j => ?_
        rw [pow_succ', iterConv, map_smul, mul_smul]
      _ = x + (-1 / 2 : ℝ) •
            ∑' j : ℕ, lpConvCLM hptop u (((-1 / 2 : ℝ) ^ j) • iterConv hptop u j x) := by
        rw [tsum_const_smul'']
      _ = x + (-1 / 2 : ℝ) • lpConvCLM hptop u S0 := by
        rw [← (lpConvCLM hptop u).map_tsum hsum]
  calc
    cohenT hptop u (cohenS hptop u x)
      = (2 / 3 : ℝ) • ((3 / 2 : ℝ) • S0) + (1 / 3 : ℝ) • lpConvCLM hptop u ((3 / 2 : ℝ) • S0) :=
        rfl
    _ = S0 + (1 / 2 : ℝ) • lpConvCLM hptop u S0 := by
        rw [map_smul, smul_smul, smul_smul,
          show (2 / 3 : ℝ) * (3 / 2 : ℝ) = 1 by norm_num,
          show (1 / 3 : ℝ) * (3 / 2 : ℝ) = 1 / 2 by norm_num, one_smul]
    _ = (x + (-1 / 2 : ℝ) • lpConvCLM hptop u S0) + (1 / 2 : ℝ) • lpConvCLM hptop u S0 := by
        nth_rw 1 [hS0]
    _ = x := by
        rw [add_assoc, ← add_smul, show (-1 / 2 : ℝ) + (1 / 2 : ℝ) = 0 by norm_num,
          zero_smul, add_zero]

lemma cohenS_cohenT {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hptop : p ≠ ⊤)
    {u : Lp ℝ 1 (volume : Measure (Fin n → ℝ))} (hu : ‖u‖ ≤ 1)
    (x : Lp ℝ p (volume : Measure (Fin n → ℝ))) :
    cohenS hptop u (cohenT hptop u x) = x := by
  rw [cohenT, cohenS_add hptop hu, cohenS_smul, cohenS_smul, ← lpConvCLM_cohenS hptop hu]
  exact cohenT_cohenS hptop hu x

lemma norm_cohenS_sub_self_le {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hptop : p ≠ ⊤)
    {u : Lp ℝ 1 (volume : Measure (Fin n → ℝ))} (hu : ‖u‖ ≤ 1)
    (x : Lp ℝ p (volume : Measure (Fin n → ℝ))) :
    ‖cohenS hptop u x - x‖ ≤ ‖x - lpConvCLM hptop u x‖ := by
  have h1 : x - cohenT hptop u x = (1 / 3 : ℝ) • (x - lpConvCLM hptop u x) := by
    unfold cohenT
    rw [smul_sub, sub_add_eq_sub_sub]
    congr 1
    nth_rw 1 [← one_smul ℝ x]
    rw [← sub_smul, show (1 : ℝ) - 2 / 3 = 1 / 3 by norm_num]
  have h2 : cohenS hptop u x - x = (1 / 3 : ℝ) • cohenS hptop u (x - lpConvCLM hptop u x) := by
    calc
      cohenS hptop u x - x = cohenS hptop u x - cohenS hptop u (cohenT hptop u x) := by
        rw [cohenS_cohenT hptop hu]
      _ = cohenS hptop u (x - cohenT hptop u x) := (cohenS_sub hptop hu _ _).symm
      _ = cohenS hptop u ((1 / 3 : ℝ) • (x - lpConvCLM hptop u x)) := by rw [h1]
      _ = (1 / 3 : ℝ) • cohenS hptop u (x - lpConvCLM hptop u x) := cohenS_smul hptop u _ _
  rw [h2, norm_smul, Real.norm_of_nonneg (by positivity)]
  calc
    (1 / 3 : ℝ) * ‖cohenS hptop u (x - lpConvCLM hptop u x)‖
      ≤ (1 / 3 : ℝ) * (3 * ‖x - lpConvCLM hptop u x‖) :=
        mul_le_mul_of_nonneg_left (norm_cohenS_le hptop hu _) (by positivity)
    _ = ‖x - lpConvCLM hptop u x‖ := by ring

/-! Section 5: Cohen-Hewitt inductive construction and main proof -/

lemma exists_approxId_pair {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hptop : p ≠ ⊤)
    (g : Lp ℝ 1 (volume : Measure (Fin n → ℝ)))
    (h : Lp ℝ p (volume : Measure (Fin n → ℝ))) (k : ℕ) :
    ∃ m : ℕ,
      ‖lpConvCLM ENNReal.one_ne_top (approxIdLp n m) g - g‖ < (1 / 2 : ℝ) ^ (k + 1) ∧
      ‖lpConvCLM hptop (approxIdLp n m) h - h‖ < (1 / 2 : ℝ) ^ (k + 1) := by
  have hε : 0 < (1 / 2 : ℝ) ^ (k + 1) := by positivity
  obtain ⟨K₁, hK₁⟩ := exists_approxId_conv_lp ENNReal.one_ne_top g hε
  obtain ⟨K₂, hK₂⟩ := exists_approxId_conv_lp hptop h hε
  exact ⟨max K₁ K₂, hK₁ _ (le_max_left _ _), hK₂ _ (le_max_right _ _)⟩

noncomputable def cohenSeq {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hptop : p ≠ ⊤)
    (fLp : Lp ℝ p (volume : Measure (Fin n → ℝ))) :
    ℕ → Lp ℝ 1 (volume : Measure (Fin n → ℝ)) × Lp ℝ p (volume : Measure (Fin n → ℝ))
  | 0 => (0, fLp)
  | k + 1 =>
    let cur := cohenSeq hptop fLp k
    let m := Classical.choose (exists_approxId_pair hptop cur.1 cur.2 k)
    let u := approxIdLp n m
    let gNext :=
      (2 / 3 : ℝ) • cur.1 +
        (1 / 3 : ℝ) • (((2 / 3 : ℝ) ^ k) • u + lpConvCLM ENNReal.one_ne_top cur.1 u)
    let hNext := cohenS hptop u cur.2
    (gNext, hNext)

lemma cohenSeq_invariant {n : ℕ} {p : ℝ≥0∞} [hp : Fact (1 ≤ p)] (hptop : p ≠ ⊤)
    (fLp : Lp ℝ p (volume : Measure (Fin n → ℝ))) :
    ∀ k : ℕ,
      ((2 / 3 : ℝ) ^ k) • (cohenSeq hptop fLp k).2 +
        lpConvCLM hptop (cohenSeq hptop fLp k).1 (cohenSeq hptop fLp k).2 = fLp
  | 0 => by
    simp [cohenSeq]
  | k + 1 => by
    have ih := cohenSeq_invariant hptop fLp k
    set cur := cohenSeq hptop fLp k
    set m := Classical.choose (exists_approxId_pair hptop cur.1 cur.2 k)
    set u := approxIdLp n m
    set c : ℝ := (2 / 3 : ℝ) ^ k
    set y : Lp ℝ p (volume : Measure (Fin n → ℝ)) := cohenS hptop u cur.2
    have hu : ‖u‖ ≤ 1 := (norm_approxIdLp n m).le
    have hTy : cohenT hptop u y = cur.2 := cohenT_cohenS hptop hu cur.2
    have hstep1 : (cohenSeq hptop fLp (k + 1)).1 =
        (2 / 3 : ℝ) • cur.1 + (1 / 3 : ℝ) • (c • u + lpConvCLM ENNReal.one_ne_top cur.1 u) :=
      rfl
    have hstep2 : (cohenSeq hptop fLp (k + 1)).2 = y := rfl
    have hassoc :
        lpConvCLM hptop (lpConvCLM ENNReal.one_ne_top cur.1 u) y =
          lpConvCLM hptop cur.1 (lpConvCLM hptop u y) :=
      lpConv_assoc hp.out hptop cur.1 u y
    rw [hstep1, hstep2]
    calc
      ((2 / 3 : ℝ) ^ (k + 1)) • y +
          lpConvCLM hptop
            ((2 / 3 : ℝ) • cur.1 + (1 / 3 : ℝ) • (c • u + lpConvCLM ENNReal.one_ne_top cur.1 u)) y
        = (c * (2 / 3 : ℝ)) • y +
            ((2 / 3 : ℝ) • lpConvCLM hptop cur.1 y +
              (1 / 3 : ℝ) • (c • lpConvCLM hptop u y +
                lpConvCLM hptop cur.1 (lpConvCLM hptop u y))) := by
          simp only [pow_succ, map_add, map_smul, ContinuousLinearMap.add_apply,
            ContinuousLinearMap.smul_apply, hassoc]
          rfl
      _ = c • ((2 / 3 : ℝ) • y + (1 / 3 : ℝ) • lpConvCLM hptop u y) +
            lpConvCLM hptop cur.1 ((2 / 3 : ℝ) • y + (1 / 3 : ℝ) • lpConvCLM hptop u y) := by
          simp only [smul_add, map_add, map_smul, smul_smul]
          rw [mul_comm (1 / 3 : ℝ) c]
          abel
      _ = c • cohenT hptop u y + lpConvCLM hptop cur.1 (cohenT hptop u y) := rfl
      _ = c • cur.2 + lpConvCLM hptop cur.1 cur.2 := by rw [hTy]
      _ = fLp := ih

lemma cohenSeq_fst_dist_le {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hptop : p ≠ ⊤)
    (fLp : Lp ℝ p (volume : Measure (Fin n → ℝ))) (k : ℕ) :
    dist (cohenSeq hptop fLp k).1 (cohenSeq hptop fLp (k + 1)).1 ≤ 1 * (2 / 3 : ℝ) ^ k := by
  set cur := cohenSeq hptop fLp k
  set m := Classical.choose (exists_approxId_pair hptop cur.1 cur.2 k)
  set u := approxIdLp n m
  have hm := Classical.choose_spec (exists_approxId_pair hptop cur.1 cur.2 k)
  have hgu : lpConvCLM ENNReal.one_ne_top cur.1 u = lpConvCLM ENNReal.one_ne_top u cur.1 :=
    lpConv_comm_one cur.1 u
  have hdiff : (cohenSeq hptop fLp (k + 1)).1 - cur.1 =
      (1 / 3 : ℝ) • (lpConvCLM ENNReal.one_ne_top u cur.1 - cur.1) +
        (1 / 3 : ℝ) • (((2 / 3 : ℝ) ^ k) • u) := by
    change ((2 / 3 : ℝ) • cur.1 +
        (1 / 3 : ℝ) • (((2 / 3 : ℝ) ^ k) • u + lpConvCLM ENNReal.one_ne_top cur.1 u)) - cur.1 = _
    rw [hgu, smul_add, smul_sub]
    have hcur : (2 / 3 : ℝ) • cur.1 - cur.1 = -((1 / 3 : ℝ) • cur.1) := by
      nth_rw 2 [← one_smul ℝ cur.1]
      rw [← sub_smul, show (2 / 3 : ℝ) - 1 = -(1 / 3 : ℝ) by norm_num, neg_smul]
    calc
      (2 / 3 : ℝ) • cur.1 +
          ((1 / 3 : ℝ) • ((2 / 3 : ℝ) ^ k • u) + (1 / 3 : ℝ) • lpConvCLM ENNReal.one_ne_top u cur.1) -
          cur.1
        = ((2 / 3 : ℝ) • cur.1 - cur.1) +
            (1 / 3 : ℝ) • lpConvCLM ENNReal.one_ne_top u cur.1 +
            (1 / 3 : ℝ) • ((2 / 3 : ℝ) ^ k • u) := by abel
      _ = (1 / 3 : ℝ) • lpConvCLM ENNReal.one_ne_top u cur.1 - (1 / 3 : ℝ) • cur.1 +
            (1 / 3 : ℝ) • ((2 / 3 : ℝ) ^ k • u) := by rw [hcur]; abel
  have hpow : (1 / 2 : ℝ) ^ (k + 1) ≤ (2 / 3 : ℝ) ^ k := by
    calc
      (1 / 2 : ℝ) ^ (k + 1) = (1 / 2 : ℝ) ^ k * (1 / 2 : ℝ) := pow_succ _ _
      _ ≤ (1 / 2 : ℝ) ^ k * 1 := by gcongr; norm_num
      _ = (1 / 2 : ℝ) ^ k := mul_one _
      _ ≤ (2 / 3 : ℝ) ^ k := pow_le_pow_left₀ (by positivity) (by norm_num) k
  rw [dist_comm, dist_eq_norm, hdiff]
  calc
    ‖(1 / 3 : ℝ) • (lpConvCLM ENNReal.one_ne_top u cur.1 - cur.1) +
        (1 / 3 : ℝ) • (((2 / 3 : ℝ) ^ k) • u)‖
      ≤ ‖(1 / 3 : ℝ) • (lpConvCLM ENNReal.one_ne_top u cur.1 - cur.1)‖ +
          ‖(1 / 3 : ℝ) • (((2 / 3 : ℝ) ^ k) • u)‖ := norm_add_le _ _
    _ = (1 / 3 : ℝ) * ‖lpConvCLM ENNReal.one_ne_top u cur.1 - cur.1‖ +
          (1 / 3 : ℝ) * ((2 / 3 : ℝ) ^ k * ‖u‖) := by
        rw [norm_smul, norm_smul, norm_smul, Real.norm_of_nonneg (by positivity),
          Real.norm_of_nonneg (by positivity)]
    _ ≤ (1 / 3 : ℝ) * (1 / 2 : ℝ) ^ (k + 1) + (1 / 3 : ℝ) * (2 / 3 : ℝ) ^ k := by
        have hu : ‖u‖ = 1 := norm_approxIdLp n m
        rw [hu, mul_one]
        gcongr
        exact hm.1.le
    _ ≤ (1 / 3 : ℝ) * (2 / 3 : ℝ) ^ k + (1 / 3 : ℝ) * (2 / 3 : ℝ) ^ k := by gcongr
    _ ≤ 1 * (2 / 3 : ℝ) ^ k := by
        have hnn : (0 : ℝ) ≤ (2 / 3 : ℝ) ^ k := by positivity
        linarith

lemma cohenSeq_snd_dist_le {n : ℕ} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hptop : p ≠ ⊤)
    (fLp : Lp ℝ p (volume : Measure (Fin n → ℝ))) (k : ℕ) :
    dist (cohenSeq hptop fLp k).2 (cohenSeq hptop fLp (k + 1)).2 ≤ 1 * (1 / 2 : ℝ) ^ k := by
  set cur := cohenSeq hptop fLp k
  set m := Classical.choose (exists_approxId_pair hptop cur.1 cur.2 k)
  set u := approxIdLp n m
  have hm := Classical.choose_spec (exists_approxId_pair hptop cur.1 cur.2 k)
  have hu : ‖u‖ ≤ 1 := (norm_approxIdLp n m).le
  rw [dist_comm, dist_eq_norm]
  calc
    ‖cohenS hptop u cur.2 - cur.2‖
      ≤ ‖cur.2 - lpConvCLM hptop u cur.2‖ := norm_cohenS_sub_self_le hptop hu cur.2
    _ = ‖lpConvCLM hptop u cur.2 - cur.2‖ := norm_sub_rev _ _
    _ ≤ (1 / 2 : ℝ) ^ (k + 1) := hm.2.le
    _ = (1 / 2 : ℝ) ^ k * (1 / 2 : ℝ) := pow_succ _ _
    _ ≤ (1 / 2 : ℝ) ^ k * 1 := by gcongr; norm_num
    _ = 1 * (1 / 2 : ℝ) ^ k := by ring

theorem main_proof (n : ℕ) {p : ENNReal} (hp1 : 1 ≤ p) (hptop : p ≠ ⊤)
    {f : (Fin n → ℝ) → ℝ} (hf : MemLp f p volume) :
    ∃ g h : (Fin n → ℝ) → ℝ,
      Integrable g volume ∧ MemLp h p volume ∧
      MeasureTheory.convolution h g (ContinuousLinearMap.mul ℝ ℝ) volume =ᵐ[volume] f := by
  haveI : Fact (1 ≤ p) := ⟨hp1⟩
  let fLp : Lp ℝ p (volume : Measure (Fin n → ℝ)) := hf.toLp f
  have hCauchy_g : CauchySeq (fun k => (cohenSeq hptop fLp k).1) :=
    cauchySeq_of_le_geometric (2 / 3 : ℝ) 1 (by norm_num) (cohenSeq_fst_dist_le hptop fLp)
  have hCauchy_h : CauchySeq (fun k => (cohenSeq hptop fLp k).2) :=
    cauchySeq_of_le_geometric (1 / 2 : ℝ) 1 (by norm_num) (cohenSeq_snd_dist_le hptop fLp)
  obtain ⟨gLim, hgLim⟩ := cauchySeq_tendsto_of_complete hCauchy_g
  obtain ⟨hLim, hhLim⟩ := cauchySeq_tendsto_of_complete hCauchy_h
  have hlim1 : Tendsto (fun k : ℕ => ((2 / 3 : ℝ) ^ k) • (cohenSeq hptop fLp k).2)
      atTop (𝓝 (0 : Lp ℝ p (volume : Measure (Fin n → ℝ)))) := by
    have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2 / 3 : ℝ))
      (by norm_num) (by norm_num)).smul hhLim
    simpa only [zero_smul] using h
  have hlim2 : Tendsto (fun k : ℕ =>
      lpConvCLM hptop (cohenSeq hptop fLp k).1 (cohenSeq hptop fLp k).2)
      atTop (𝓝 (lpConvCLM hptop gLim hLim)) :=
    ((lpConvCLM hptop).isBoundedBilinearMap.continuous.tendsto (gLim, hLim)).comp
      (hgLim.prodMk_nhds hhLim)
  have hlim_sum : Tendsto (fun k : ℕ =>
      ((2 / 3 : ℝ) ^ k) • (cohenSeq hptop fLp k).2 +
        lpConvCLM hptop (cohenSeq hptop fLp k).1 (cohenSeq hptop fLp k).2)
      atTop (𝓝 (lpConvCLM hptop gLim hLim)) := by
    simpa only [zero_add] using hlim1.add hlim2
  have hconst : Tendsto (fun k : ℕ =>
      ((2 / 3 : ℝ) ^ k) • (cohenSeq hptop fLp k).2 +
        lpConvCLM hptop (cohenSeq hptop fLp k).1 (cohenSeq hptop fLp k).2)
      atTop (𝓝 fLp) := by
    simpa only [cohenSeq_invariant hptop fLp] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => fLp) atTop (𝓝 fLp))
  have hEq : lpConvCLM hptop gLim hLim = fLp := tendsto_nhds_unique hlim_sum hconst
  refine ⟨(gLim : (Fin n → ℝ) → ℝ), (hLim : (Fin n → ℝ) → ℝ),
    memLp_one_iff_integrable.mp (Lp.memLp gLim), Lp.memLp hLim, ?_⟩
  have h1 : MeasureTheory.convolution (⇑hLim) (⇑gLim) (ContinuousLinearMap.mul ℝ ℝ) volume =
      conv (⇑gLim) (⇑hLim) := conv_comm (⇑hLim) (⇑gLim)
  rw [h1]
  have h2 : conv (⇑gLim) (⇑hLim) =ᵐ[volume] ⇑(lpConv hp1 hptop gLim hLim) :=
    (coeFn_lpConv hp1 hptop gLim hLim).symm
  have h3 : lpConv hp1 hptop gLim hLim = fLp := hEq
  rw [h3] at h2
  exact h2.trans hf.coeFn_toLp

theorem main_upstream (n : ℕ) (p : ℝ≥0∞) (hp1 : 1 ≤ p) (hptop : p ≠ ⊤)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (hf : MemLp f p volume) :
    ∃ g h : EuclideanSpace ℝ (Fin n) → ℝ,
      MemLp g 1 volume ∧ MemLp h p volume ∧
        f =ᵐ[volume]
          MeasureTheory.convolution g h (ContinuousLinearMap.mul ℝ ℝ) volume := by
  let e : EuclideanSpace ℝ (Fin n) ≃ᵐ (Fin n → ℝ) := (MeasurableEquiv.toLp 2 (Fin n → ℝ)).symm
  have he : MeasurePreserving e volume volume :=
    EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin n)
  have hf' : MemLp (f ∘ e.symm) p volume := hf.comp_measurePreserving he.symm
  obtain ⟨g', h', hg', hh', hconv'⟩ := main_proof n hp1 hptop hf'
  refine ⟨g' ∘ e, h' ∘ e, (memLp_one_iff_integrable.mpr hg').comp_measurePreserving he,
    hh'.comp_measurePreserving he, ?_⟩
  have hconv_pt :
      MeasureTheory.convolution (g' ∘ e) (h' ∘ e) (ContinuousLinearMap.mul ℝ ℝ) volume =
        (MeasureTheory.convolution g' h' (ContinuousLinearMap.mul ℝ ℝ) volume) ∘ e := by
    funext x
    simp only [Function.comp, MeasureTheory.convolution_def, ContinuousLinearMap.mul_apply']
    have hsub : ∀ t : EuclideanSpace ℝ (Fin n), e (x - t) = e x - e t := fun t => rfl
    simp_rw [hsub]
    exact he.integral_comp' (fun t : Fin n → ℝ => g' t * h' (e x - t))
  rw [hconv_pt]
  change f =ᵐ[volume] conv g' h' ∘ e
  rw [conv_comm g' h']
  have hae : (f ∘ e.symm) ∘ e =ᵐ[volume] conv h' g' ∘ e :=
    he.quasiMeasurePreserving.ae_eq_comp hconv'.symm
  have hfe : (f ∘ e.symm) ∘ e = f := by
    funext x
    simp [Function.comp]
  rwa [hfe] at hae

end OMA.S_mo_474653_proof

theorem OMA.solution : type_of% @OMA.S_mo_474653.main :=
  OMA.S_mo_474653_proof.main_upstream
