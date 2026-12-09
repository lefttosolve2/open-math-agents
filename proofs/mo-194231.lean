import OMAStatements.S_mo_194231

namespace OMA.P_mo_194231

open _root_ renaming measurableSet_Icc → mIcc, measurableSet_Ioo → mIoo, measurable_const → mc,
  measurable_fst → mf, measurable_snd → ms, mul_le_mul_of_nonneg_left → mlml,
  mul_le_mul_of_nonneg_right → mlmr, HasCompactSupport → HCS, abs_nonneg → aNN,
  norm_nonneg → nNN, mul_nonneg → mNN, zero_le_one → zL1, abs_sub_comm → aSC,
  norm_zero → nZ, mul_zero → mZ, zero_mul → zM, norm_mul → nM
open OMA.S_mo_194231 MeasureTheory Filter Set Real Complex
open scoped Topology ENNReal NNReal FourierTransform SchwartzMap
open Filter.Eventually renaming of_forall → eo
open Set renaming indicator_of_mem → iom, indicator_of_notMem → ion, indicator_nonneg → inn
open Real renaming norm_of_nonneg → nON, norm_eq_abs → nea, rpow_nonneg → rpn,
  rpow_le_rpow_of_nonpos → rpl, rpow_pos_of_pos → rpp, rpow_add → rpa, Gamma → Γ
open Complex renaming exp → cE, I → cI, norm_real → cnr, ofReal_zero → oZ, ofRealCLM → oCLM
open ENNReal renaming ofReal_lt_top → eLT, ofReal → eOR, toReal_ofReal → eTR
open MeasureTheory renaming integral_const_mul → icm, integral_congr_ae → ica,
  integral_indicator → iInd, integral_prod_mul → iPM, integral_nonneg → iNN,
  integral_zero → iZr, integral_mono_ae → iMA, integral_integral_swap → iIS,
  setIntegral_nonneg → sINN, setIntegral_congr_fun → sICF, integrableOn_const → iOC,
  integrable_indicator_iff → iII, integrable_prod_iff → iPI, AEStronglyMeasurable → AESM,
  LocallyIntegrableOn → LIO

private lemma cM : Measurable (fun x : ℝ => (x : ℂ)) := Complex.continuous_ofReal.measurable

abbrev E2 := EuclideanSpace ℝ (Fin 2)
noncomputable def p_1 : E2 ≃ᵐ ℝ × ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans (MeasurableEquiv.finTwoArrow)
lemma p_2 (p : ℝ × ℝ) : (p_1.symm p) 0 = p.1 := rfl
lemma p_3 (p : ℝ × ℝ) : (p_1.symm p) 1 = p.2 := rfl
lemma p_4 : MeasurePreserving p_1 volume volume :=
  (volume_preserving_finTwoArrow ℝ).comp (PiLp.volume_preserving_ofLp (Fin 2))
lemma p_5 {γ : ℝ} (hγ1 : -1 < γ) (hγ2 : γ < 1) (hγ0 : γ ≠ 0) :
    rieszConst γ =
      Real.sqrt π * (2 : ℝ) ^ (1 - γ) * Γ ((1 - γ) / 2) / Γ (γ / 2) := by
  have h1 : Γ ((1 - γ) / 2) * Γ ((1 - γ) / 2 + 1 / 2) =
      Γ (2 * ((1 - γ) / 2)) * (2 : ℝ) ^ (1 - 2 * ((1 - γ) / 2)) * Real.sqrt π :=
    Real.Gamma_mul_Gamma_add_half ((1 - γ) / 2)
  have h1' : Γ ((1 - γ) / 2) * Γ (1 - γ / 2) =
      Γ (1 - γ) * (2 : ℝ) ^ γ * Real.sqrt π := by
    convert h1 using 2 <;> ring_nf
  have h2 : Γ (γ / 2) * Γ (1 - γ / 2) =
      π / Real.sin (π * (γ / 2)) :=
    Real.Gamma_mul_Gamma_one_sub (γ / 2)
  have hsin : Real.sin (π * γ / 2) ≠ 0 := by
    have hlt : |π * γ / 2| < π := by
      rw [abs_div, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have : |γ| < 1 := abs_lt.mpr ⟨hγ1, hγ2⟩
      nlinarith [Real.pi_pos]
    intro hs
    rcases Real.sin_eq_zero_iff.mp hs with ⟨k, hk⟩
    have hk0 : k = 0 := by
      by_contra hkn
      have h1k : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hkn
      have : π ≤ |π * γ / 2| := by
        rw [← hk, abs_mul, abs_of_pos Real.pi_pos]
        nlinarith [Real.pi_pos]
      linarith
    rw [hk0, Int.cast_zero, zM] at hk
    have : γ = 0 := by nlinarith [Real.pi_pos]
    exact hγ0 this
  have hG1 : Γ (1 - γ / 2) ≠ 0 :=
    ne_of_gt (Real.Gamma_pos_of_pos (by linarith))
  have hG0 : Γ (γ / 2) ≠ 0 := by
    intro hz
    rw [hz, zM] at h2
    have hpi : π / Real.sin (π * (γ / 2)) ≠ 0 := by
      apply div_ne_zero Real.pi_ne_zero
      simpa [mul_div_assoc] using hsin
    exact hpi h2.symm
  have h2pow : (2 : ℝ) ^ (1 - γ) * (2 : ℝ) ^ γ = 2 := by
    rw [← rpa (by norm_num : (0 : ℝ) < 2)]; norm_num
  have hsqpi : Real.sqrt π * Real.sqrt π = π :=
    Real.mul_self_sqrt Real.pi_pos.le
  rw [rieszConst, eq_div_iff hG0]
  have hmul : 2 * Γ (1 - γ) * Real.sin (π * γ / 2) * Γ (γ / 2) *
      Γ (1 - γ / 2) =
      Real.sqrt π * (2 : ℝ) ^ (1 - γ) * Γ ((1 - γ) / 2) *
      Γ (1 - γ / 2) := by
    have h2' : Γ (γ / 2) * Γ (1 - γ / 2) * Real.sin (π * γ / 2) =
        π := by
      have : π * (γ / 2) = π * γ / 2 := by ring
      rw [this] at h2
      rw [h2, div_mul_cancel₀ _ hsin]
    calc 2 * Γ (1 - γ) * Real.sin (π * γ / 2) * Γ (γ / 2) *
          Γ (1 - γ / 2)
        = 2 * Γ (1 - γ) *
          (Γ (γ / 2) * Γ (1 - γ / 2) * Real.sin (π * γ / 2)) := by ring
      _ = 2 * Γ (1 - γ) * π := by rw [h2']
      _ = (2 : ℝ) ^ (1 - γ) * (2 : ℝ) ^ γ * Γ (1 - γ) *
          (Real.sqrt π * Real.sqrt π) := by rw [h2pow, hsqpi]
      _ = Real.sqrt π * (2 : ℝ) ^ (1 - γ) *
          (Γ (1 - γ) * (2 : ℝ) ^ γ * Real.sqrt π) := by ring
      _ = Real.sqrt π * (2 : ℝ) ^ (1 - γ) *
          (Γ ((1 - γ) / 2) * Γ (1 - γ / 2)) := by rw [← h1']
      _ = Real.sqrt π * (2 : ℝ) ^ (1 - γ) * Γ ((1 - γ) / 2) *
          Γ (1 - γ / 2) := by ring
  exact mul_right_cancel₀ hG1 hmul
noncomputable def p_6 (t y : ℝ) : ℂ :=
  (cE (cI * (t : ℂ) * (y : ℂ)) - 1) / (cI * (y : ℂ))
lemma p_7 {t y : ℝ} (ht : 0 < t) (hy : y ≠ 0) :
    p_6 t y = ∫ s in Ioo 0 t, cE (cI * (s : ℂ) * (y : ℂ)) := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ht.le]
  have hderiv : ∀ s ∈ uIcc (0 : ℝ) t,
      HasDerivAt (fun r : ℝ => cE (cI * (r : ℂ) * (y : ℂ)) /
        (cI * (y : ℂ)))
        (cE (cI * (s : ℂ) * (y : ℂ))) s := by
    intro s _
    have hiy : cI * (y : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero (ofReal_ne_zero.mpr hy)
    have h1 : HasDerivAt (fun r : ℝ => cI * (r : ℂ) * (y : ℂ)) (cI * (y : ℂ)) s := by
      have h0 : HasDerivAt (fun r : ℝ => (r : ℂ)) (1 : ℂ) s :=
        oCLM.hasDerivAt
      have h' := (h0.const_mul cI).mul_const (y : ℂ)
      simpa only [mul_one] using h'
    have h2 := h1.cexp.div_const (cI * (y : ℂ))
    simpa [mul_div_cancel_right₀ _ hiy] using h2
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv]
  · simp [p_6, sub_div]
  · exact Continuous.intervalIntegrable (by fun_prop) 0 t
lemma p_8 {t y : ℝ} (ht : 0 < t) :
    ‖p_6 t y‖ ≤ (t + 2) / (1 + |y|) := by
  by_cases hy : y = 0
  · subst hy
    simp only [p_6, ofReal_zero, mZ, div_zero, nZ]
    positivity
  · have h1 : ‖p_6 t y‖ ≤ t := by
      rw [p_7 ht hy]
      calc ‖∫ s in Ioo 0 t, cE (cI * (s : ℂ) * (y : ℂ))‖
          ≤ ∫ s in Ioo 0 t, ‖cE (cI * (s : ℂ) * (y : ℂ))‖ :=
            norm_integral_le_integral_norm _
        _ = ∫ _ in Ioo 0 t, (1 : ℝ) := by
            refine sICF mIoo fun s _ => ?_
            have : cI * (s : ℂ) * (y : ℂ) = ((s * y : ℝ) : ℂ) * cI := by
              push_cast; ring
            rw [this, Complex.norm_exp_ofReal_mul_I]
        _ = t := by simp [ht.le]
    have h2 : ‖p_6 t y‖ ≤ 2 / |y| := by
      rw [p_6, norm_div, nM, Complex.norm_I, one_mul, cnr, nea]
      refine div_le_div_of_nonneg_right ?_ (aNN y)
      calc ‖cE (cI * (t : ℂ) * (y : ℂ)) - 1‖
          ≤ ‖cE (cI * (t : ℂ) * (y : ℂ))‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
        _ = 2 := by
            have : cI * (t : ℂ) * (y : ℂ) = ((t * y : ℝ) : ℂ) * cI := by
              push_cast; ring
            rw [this, Complex.norm_exp_ofReal_mul_I, norm_one]
            norm_num
    have hpos : 0 < 1 + |y| := by positivity
    rw [le_div_iff₀ hpos]
    have hmul2 : ‖p_6 t y‖ * |y| ≤ 2 := by
      exact (mlmr h2 (aNN y)).trans_eq
        (div_mul_cancel₀ 2 (abs_ne_zero.mpr hy))
    nlinarith [nNN (p_6 t y)]
lemma p_9 (R : ℝ) :
    (Icc (-R) R : Set ℝ) =ᵐ[volume] ((Ico (-R) (0 : ℝ) ∪ Ioc 0 R : Set ℝ)) := by
  have hdiff : Icc (-R) R \ (Ico (-R) (0 : ℝ) ∪ Ioc 0 R) ⊆ ({0} : Set ℝ) := by
    intro x ⟨hx1, hx2⟩
    simp only [Set.mem_union, mem_Ico, mem_Ioc, not_or] at hx2
    simp only [Set.mem_singleton_iff]
    by_contra h0
    rcases lt_or_gt_of_ne h0 with hl | hg
    · exact hx2.1 ⟨hx1.1, hl⟩
    · exact hx2.2 ⟨hg, hx1.2⟩
  have hunion_sub : (Ico (-R) (0 : ℝ) ∪ Ioc 0 R : Set ℝ) ⊆ Icc (-R) R := by
    intro x hx
    rcases hx with ⟨a, b⟩ | ⟨a, b⟩ <;> exact ⟨by linarith, by linarith⟩
  exact ae_eq_set.mpr ⟨measure_mono_null hdiff (measure_singleton 0),
    by rw [Set.sdiff_eq_empty.mpr hunion_sub, measure_empty]⟩
lemma p_10 {p R : ℝ} (hp : -1 < p) (hR : 0 ≤ R) :
    IntegrableOn (fun x : ℝ => |x| ^ p) (Icc (-R) R) volume := by
  have hpos : IntegrableOn (fun x : ℝ => x ^ p) (Ioc 0 R) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hR).mp
      (intervalIntegral.intervalIntegrable_rpow' hp)
  have hpos' : IntegrableOn (fun x : ℝ => |x| ^ p) (Ioc 0 R) volume :=
    hpos.congr_fun (fun x hx => by rw [abs_of_pos hx.1]) measurableSet_Ioc
  have hneg' : IntegrableOn (fun x : ℝ => |x| ^ p) (Ico (-R) 0) volume := by
    have hmp : MeasurePreserving (fun x : ℝ => -x) volume volume :=
      Measure.measurePreserving_neg volume
    have hpre : (fun x : ℝ => -x) ⁻¹' Ioc (0 : ℝ) R = Ico (-R) 0 := by
      ext x; simp [mem_Ico]
    rw [← hpre]
    have hiff := hmp.integrableOn_comp_preimage (MeasurableEquiv.neg ℝ).measurableEmbedding
      (f := fun x : ℝ => |x| ^ p) (s := Ioc 0 R)
    have hcomp : IntegrableOn ((fun x : ℝ => |x| ^ p) ∘ fun x : ℝ => -x)
        ((fun x : ℝ => -x) ⁻¹' Ioc 0 R) volume := hiff.mpr hpos'
    refine hcomp.congr_fun (fun x _ => by simp) (by rw [hpre]; exact measurableSet_Ico)
  exact (hneg'.union hpos').congr_set_ae (p_9 R)
lemma p_11 {p R : ℝ} (hp : -1 < p) (hR : 0 ≤ R) :
    ∫ x in Icc (-R) R, |x| ^ p = 2 * (R ^ (p + 1) / (p + 1)) := by
  have hposI : ∫ x in Ioc 0 R, |x| ^ p = R ^ (p + 1) / (p + 1) := by
    calc ∫ x in Ioc 0 R, |x| ^ p
        = ∫ x in Ioc 0 R, x ^ p :=
          sICF measurableSet_Ioc fun x hx => by rw [abs_of_pos hx.1]
      _ = ∫ x in (0 : ℝ)..R, x ^ p := (intervalIntegral.integral_of_le hR).symm
      _ = (R ^ (p + 1) - (0 : ℝ) ^ (p + 1)) / (p + 1) := integral_rpow (Or.inl hp)
      _ = R ^ (p + 1) / (p + 1) := by rw [zero_rpow (by linarith), sub_zero]
  have hnegI : ∫ x in Ico (-R) 0, |x| ^ p = R ^ (p + 1) / (p + 1) := by
    have hmp : MeasurePreserving (fun x : ℝ => -x) volume volume :=
      Measure.measurePreserving_neg volume
    have hpre : (fun x : ℝ => -x) ⁻¹' Ioc (0 : ℝ) R = Ico (-R) 0 := by
      ext x; simp [mem_Ico]
    rw [← hposI, ← hmp.setIntegral_preimage_emb (MeasurableEquiv.neg ℝ).measurableEmbedding
      (fun x : ℝ => |x| ^ p) (Ioc 0 R), hpre]
    exact sICF measurableSet_Ico fun x _ => by simp
  rw [setIntegral_congr_set (p_9 R), setIntegral_union _ measurableSet_Ioc
    ((p_10 hp hR).mono_set (fun x hx => ⟨hx.1, hx.2.le.trans hR⟩))
    ((p_10 hp hR).mono_set (fun x hx => ⟨by linarith [hx.1], hx.2⟩))]
  · rw [hnegI, hposI]; ring
  · rw [Set.disjoint_iff]; intro x ⟨h1, h2⟩; linarith [h1.2, h2.1]
lemma p_12 {q : ℝ} (hq : q < -1) :
    Integrable (fun x : ℝ => (1 + |x|) ^ q) volume := by
  have hpos : IntegrableOn (fun x : ℝ => (1 + x) ^ q) (Ioi 0) volume := by
    simpa [add_comm] using integrableOn_add_rpow_Ioi_of_lt (m := 1) hq (by norm_num : (-1 : ℝ) < 0)
  have hpos' : IntegrableOn (fun x : ℝ => (1 + |x|) ^ q) (Ioi 0) volume :=
    hpos.congr_fun (fun x hx => by rw [abs_of_pos hx]) measurableSet_Ioi
  have hneg' : IntegrableOn (fun x : ℝ => (1 + |x|) ^ q) (Iio 0) volume := by
    have hmp : MeasurePreserving (fun x : ℝ => -x) volume volume :=
      Measure.measurePreserving_neg volume
    have hpre : (fun x : ℝ => -x) ⁻¹' Ioi (0 : ℝ) = Iio 0 := by ext x; simp
    rw [← hpre]
    have hiff := hmp.integrableOn_comp_preimage (MeasurableEquiv.neg ℝ).measurableEmbedding
      (f := fun x : ℝ => (1 + |x|) ^ q) (s := Ioi 0)
    have hcomp : IntegrableOn ((fun x : ℝ => (1 + |x|) ^ q) ∘ fun x : ℝ => -x)
        ((fun x : ℝ => -x) ⁻¹' Ioi 0) volume := hiff.mpr hpos'
    refine hcomp.congr_fun (fun x _ => by simp) (by rw [hpre]; exact measurableSet_Iio)
  have huniv : (univ : Set ℝ) =ᵐ[volume] ((Iio (0 : ℝ) ∪ Ioi 0 : Set ℝ)) := by
    have hd : (univ : Set ℝ) \ (Iio (0 : ℝ) ∪ Ioi 0) = {0} := by
      ext x; simp
    exact ae_eq_set.mpr ⟨by rw [hd, measure_singleton], by simp⟩
  rw [← integrableOn_univ]
  exact (hneg'.union hpos').congr_set_ae huniv
lemma p_13 {p q : ℝ} (hp : -1 < p) (hpq : p + q < -1) :
    Integrable (fun x : ℝ => |x| ^ p * (1 + |x|) ^ q) volume := by
  have hmeas : AESM (fun x : ℝ => |x| ^ p * (1 + |x|) ^ q) volume := by
    fun_prop
  have h1 : IntegrableOn (fun x : ℝ => |x| ^ p * (1 + |x|) ^ q) (Icc (-1) 1) volume := by
    have hdom : IntegrableOn (fun x : ℝ => (2 : ℝ) ^ (max q 0) * |x| ^ p)
        (Icc (-1) 1) volume :=
      (p_10 hp zL1).const_mul _
    refine hdom.mono' hmeas.restrict ?_
    filter_upwards [ae_restrict_mem mIcc] with x hx
    have habs : |x| ≤ 1 := abs_le.mpr hx
    have h1x : 1 ≤ 1 + |x| := by linarith [aNN x]
    have h2x : 1 + |x| ≤ 2 := by linarith
    rw [nON (by positivity)]
    have hqle : (1 + |x|) ^ q ≤ (2 : ℝ) ^ (max q 0) := by
      calc (1 + |x|) ^ q ≤ (1 + |x|) ^ (max q 0) :=
            rpow_le_rpow_of_exponent_le h1x (le_max_left _ _)
        _ ≤ (2 : ℝ) ^ (max q 0) :=
            rpow_le_rpow (by positivity) h2x (le_max_right _ _)
    nlinarith [rpn (aNN x) p]
  have h2 : IntegrableOn (fun x : ℝ => |x| ^ p * (1 + |x|) ^ q) (Icc (-1) 1)ᶜ volume := by
    have hdom : IntegrableOn (fun x : ℝ => (2 : ℝ) ^ (max (-p) 0) * (1 + |x|) ^ (p + q))
        (Icc (-1) 1)ᶜ volume :=
      ((p_12 hpq).const_mul _).integrableOn
    refine hdom.mono' hmeas.restrict ?_
    filter_upwards [ae_restrict_mem mIcc.compl] with x hx
    have hgt : 1 < |x| := by
      rw [Set.mem_compl_iff, mem_Icc] at hx
      by_contra hle; push Not at hle
      exact hx (abs_le.mp hle)
    rw [nON (by positivity)]
    have hple : |x| ^ p ≤ (2 : ℝ) ^ (max (-p) 0) * (1 + |x|) ^ p := by
      have hhalf : (1 + |x|) / 2 ≤ |x| := by linarith
      by_cases hp0 : 0 ≤ p
      · have h1' : |x| ^ p ≤ (1 + |x|) ^ p :=
          rpow_le_rpow (aNN x) (by linarith) hp0
        have h2' : (1 : ℝ) ≤ (2 : ℝ) ^ (max (-p) 0) :=
          Real.one_le_rpow (by norm_num) (le_max_right _ _)
        nlinarith [rpn (by positivity : (0 : ℝ) ≤ 1 + |x|) p]
      · push Not at hp0
        have hmp : max (-p) 0 = -p := max_eq_left (by linarith)
        rw [hmp]
        have h1' : |x| ^ p ≤ ((1 + |x|) / 2) ^ p :=
          rpl (by positivity) hhalf hp0.le
        rw [Real.div_rpow (by positivity) (by norm_num)] at h1'
        have h2' : ((1 + |x|) ^ p) / (2 : ℝ) ^ p = (2 : ℝ) ^ (-p) * (1 + |x|) ^ p := by
          rw [rpow_neg (by norm_num), div_eq_mul_inv, mul_comm]
        linarith
    have hrpow : (1 + |x|) ^ p * (1 + |x|) ^ q = (1 + |x|) ^ (p + q) :=
      (rpa (by positivity) p q).symm
    calc |x| ^ p * (1 + |x|) ^ q
        ≤ ((2 : ℝ) ^ (max (-p) 0) * (1 + |x|) ^ p) * (1 + |x|) ^ q :=
          mlmr hple (by positivity)
      _ = (2 : ℝ) ^ (max (-p) 0) * (1 + |x|) ^ (p + q) := by rw [mul_assoc, hrpow]
  rw [← integrableOn_univ, ← Set.union_compl_self (Icc (-1 : ℝ) 1)]
  exact h1.union h2
lemma p_14 {a b θ : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    1 / (a * b) ≤ (2 / (a + b)) ^ (1 - θ) * (a ^ (-(1 + θ)) + b ^ (-(1 + θ))) := by
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := by linarith
  have hab : 0 < a + b := by linarith
  have h1θ : 0 < 1 - θ := by linarith
  rcases le_total a b with hle | hle
  · have hb_ge : (a + b) / 2 ≤ b := by linarith
    have hpow1 : ((a + b) / 2) ^ (1 - θ) ≤ b ^ (1 - θ) :=
      rpow_le_rpow (by positivity) hb_ge h1θ.le
    have hpow2 : a ^ θ ≤ b ^ θ := rpow_le_rpow ha0.le hle hθ0.le
    have hmul : ((a + b) / 2) ^ (1 - θ) * a ^ (1 + θ) ≤ a * b := by
      calc ((a + b) / 2) ^ (1 - θ) * a ^ (1 + θ)
          ≤ b ^ (1 - θ) * (a * a ^ θ) := by
            rw [rpa ha0, rpow_one]
            exact mul_le_mul hpow1 le_rfl (by positivity) (by positivity)
        _ ≤ b ^ (1 - θ) * (a * b ^ θ) := by gcongr
        _ = a * (b ^ (1 - θ) * b ^ θ) := by ring
        _ = a * b := by rw [← rpa hb0]; norm_num
    have hstep : 1 / (a * b) ≤ (2 / (a + b)) ^ (1 - θ) * a ^ (-(1 + θ)) := by
      have hpos : 0 < ((a + b) / 2) ^ (1 - θ) * a ^ (1 + θ) := by positivity
      refine (one_div_le_one_div_of_le hpos hmul).trans_eq ?_
      rw [one_div, mul_inv, ← Real.inv_rpow (by positivity), inv_div, ← rpow_neg ha0.le]
    have hnonneg : 0 ≤ (2 / (a + b)) ^ (1 - θ) * b ^ (-(1 + θ)) := by positivity
    nlinarith
  · have ha_ge : (a + b) / 2 ≤ a := by linarith
    have hpow1 : ((a + b) / 2) ^ (1 - θ) ≤ a ^ (1 - θ) :=
      rpow_le_rpow (by positivity) ha_ge h1θ.le
    have hpow2 : b ^ θ ≤ a ^ θ := rpow_le_rpow hb0.le hle hθ0.le
    have hmul : ((a + b) / 2) ^ (1 - θ) * b ^ (1 + θ) ≤ a * b := by
      calc ((a + b) / 2) ^ (1 - θ) * b ^ (1 + θ)
          ≤ a ^ (1 - θ) * (b * b ^ θ) := by
            rw [rpa hb0, rpow_one]
            exact mul_le_mul hpow1 le_rfl (by positivity) (by positivity)
        _ ≤ a ^ (1 - θ) * (b * a ^ θ) := by gcongr
        _ = (a ^ (1 - θ) * a ^ θ) * b := by ring
        _ = a * b := by rw [← rpa ha0]; norm_num
    have hstep : 1 / (a * b) ≤ (2 / (a + b)) ^ (1 - θ) * b ^ (-(1 + θ)) := by
      have hpos : 0 < ((a + b) / 2) ^ (1 - θ) * b ^ (1 + θ) := by positivity
      refine (one_div_le_one_div_of_le hpos hmul).trans_eq ?_
      rw [one_div, mul_inv, ← Real.inv_rpow (by positivity), inv_div, ← rpow_neg hb0.le]
    have hnonneg : 0 ≤ (2 / (a + b)) ^ (1 - θ) * a ^ (-(1 + θ)) := by positivity
    nlinarith
lemma p_15 {α θ : ℝ} (hα1 : -1 / 2 < α) (hα2 : α < 1)
    (hθ0 : 0 < θ) (hαθ : -α < θ) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : ℝ,
      ∫ x : ℝ, |x| ^ (-α) * (1 + |x + u|) ^ (-(1 + θ)) ≤ C * (1 + |u|) ^ (-α) := by
  have hint_theta : Integrable (fun y : ℝ => (1 + |y|) ^ (-(1 + θ))) volume :=
    p_12 (by linarith)
  set I0 := ∫ y : ℝ, (1 + |y|) ^ (-(1 + θ))
  have hI0_pos : 0 ≤ I0 := iNN fun _ => by positivity
  by_cases hα_neg : α < 0
  · set p := -α
    have hp0 : 0 < p := by linarith
    have hp1 : p < 1 := by linarith
    have hint_pt : Integrable (fun y : ℝ => (1 + |y|) ^ (p - (1 + θ))) volume :=
      p_12 (by linarith)
    set I1 := ∫ y : ℝ, (1 + |y|) ^ (p - (1 + θ))
    have hI1_nn : 0 ≤ I1 := iNN fun _ => by positivity
    refine ⟨I1 + I0 + 1, by positivity, fun u => ?_⟩
    have hpt : ∀ x : ℝ, |x| ^ (-α) * (1 + |x + u|) ^ (-(1 + θ)) ≤
        (1 + |x + u|) ^ (p - (1 + θ)) + (1 + |u|) ^ p * (1 + |x + u|) ^ (-(1 + θ)) := by
      intro x
      have hxle : |x| ≤ (1 + |x + u|) + (1 + |u|) := by
        have htri : |x| ≤ |x + u| + |u| := by
          have := abs_sub (x + u) u
          simpa using this
        linarith
      have hrpow_sub : |x| ^ p ≤ (1 + |x + u|) ^ p + (1 + |u|) ^ p :=
        (rpow_le_rpow (aNN x) hxle hp0.le).trans
          (Real.rpow_add_le_add_rpow (by positivity) (by positivity) hp0.le hp1.le)
      have hmul := mlmr hrpow_sub
        (rpn (by positivity : (0 : ℝ) ≤ 1 + |x + u|) (-(1 + θ)))
      refine hmul.trans_eq ?_
      rw [add_mul, ← rpa (by positivity : (0 : ℝ) < 1 + |x + u|), sub_eq_add_neg]
    have hdom : Integrable (fun x : ℝ =>
        (1 + |x + u|) ^ (p - (1 + θ)) + (1 + |u|) ^ p * (1 + |x + u|) ^ (-(1 + θ))) volume :=
      (hint_pt.comp_add_right u).add ((hint_theta.comp_add_right u).const_mul _)
    have hint_lhs : Integrable (fun x : ℝ => |x| ^ (-α) * (1 + |x + u|) ^ (-(1 + θ))) volume :=
      hdom.mono' (by fun_prop) (eo fun x => by
        rw [nON (by positivity)]; exact hpt x)
    calc ∫ x : ℝ, |x| ^ (-α) * (1 + |x + u|) ^ (-(1 + θ))
        ≤ ∫ x : ℝ, ((1 + |x + u|) ^ (p - (1 + θ)) +
            (1 + |u|) ^ p * (1 + |x + u|) ^ (-(1 + θ))) :=
          integral_mono hint_lhs hdom hpt
      _ = (∫ x : ℝ, (1 + |x + u|) ^ (p - (1 + θ))) +
            (1 + |u|) ^ p * (∫ x : ℝ, (1 + |x + u|) ^ (-(1 + θ))) := by
          rw [integral_add (hint_pt.comp_add_right u) ((hint_theta.comp_add_right u).const_mul _),
            icm]
      _ = I1 + (1 + |u|) ^ p * I0 := by
          rw [integral_add_right_eq_self (fun y : ℝ => (1 + |y|) ^ (p - (1 + θ))) u,
            integral_add_right_eq_self (fun y : ℝ => (1 + |y|) ^ (-(1 + θ))) u]
      _ ≤ (I1 + I0 + 1) * (1 + |u|) ^ p := by
          have hge1 : (1 : ℝ) ≤ (1 + |u|) ^ p :=
            Real.one_le_rpow (by linarith [aNN u]) hp0.le
          nlinarith
  · push Not at hα_neg
    have hI_small : Integrable (fun x : ℝ => |x| ^ (-α) * (1 + |x|) ^ (-(1 + θ))) volume :=
      p_13 (by linarith) (by linarith)
    set J0 := ∫ x : ℝ, |x| ^ (-α) * (1 + |x|) ^ (-(1 + θ))
    have hJ0_nn : 0 ≤ J0 := iNN fun _ => by positivity
    set C0 := (4 : ℝ) ^ (1 + θ) * J0 + (4 : ℝ) ^ (1 + θ) * (2 / (1 - α)) +
      (4 : ℝ) ^ α * I0 + 1
    have h1a : 0 < 1 - α := by linarith
    refine ⟨C0, by positivity, fun u => ?_⟩
    have hint_lhs : Integrable (fun x : ℝ => |x| ^ (-α) * (1 + |x + u|) ^ (-(1 + θ))) volume := by
      have h1 : IntegrableOn (fun x : ℝ => |x| ^ (-α) * (1 + |x + u|) ^ (-(1 + θ)))
          (Icc (-1) 1) volume := by
        refine (p_10 (p := -α) (by linarith) zL1).mono'
          (by fun_prop) ?_
        filter_upwards [ae_restrict_mem mIcc] with x _
        rw [nON (by positivity)]
        have hle1 : (1 + |x + u|) ^ (-(1 + θ)) ≤ 1 :=
          Real.rpow_le_one_of_one_le_of_nonpos (by linarith [aNN (x + u)]) (by linarith)
        nlinarith [rpn (aNN x) (-α)]
      have h2 : IntegrableOn (fun x : ℝ => |x| ^ (-α) * (1 + |x + u|) ^ (-(1 + θ)))
          (Icc (-1) 1)ᶜ volume := by
        refine ((hint_theta.comp_add_right u).integrableOn).mono' (by fun_prop) ?_
        filter_upwards [ae_restrict_mem mIcc.compl] with x hx
        rw [nON (by positivity)]
        have hgt : 1 ≤ |x| := by
          rw [Set.mem_compl_iff, mem_Icc] at hx
          by_contra hlt; push Not at hlt
          exact hx (abs_le.mp hlt.le)
        have hle1 : |x| ^ (-α) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hgt (by linarith)
        nlinarith [rpn (by positivity : (0 : ℝ) ≤ 1 + |x + u|) (-(1 + θ))]
      rw [← integrableOn_univ, ← Set.union_compl_self (Icc (-1 : ℝ) 1)]
      exact h1.union h2
    by_cases hu : |u| ≤ 1
    · have hpt : ∀ x : ℝ, |x| ^ (-α) * (1 + |x + u|) ^ (-(1 + θ)) ≤
          (2 : ℝ) ^ (1 + θ) * (|x| ^ (-α) * (1 + |x|) ^ (-(1 + θ))) := by
        intro x
        have htri : 1 + |x| ≤ 2 * (1 + |x + u|) := by
          have : |x| ≤ |x + u| + |u| := by simpa using abs_sub (x + u) u
          linarith [aNN (x + u)]
        have hpow : (1 + |x + u|) ^ (-(1 + θ)) ≤
            (2 : ℝ) ^ (1 + θ) * (1 + |x|) ^ (-(1 + θ)) := by
          have := rpl (by positivity) htri (by linarith : -(1 + θ) ≤ 0)
          rw [Real.mul_rpow (by norm_num) (by positivity)] at this
          have hinv : (2 : ℝ) ^ (1 + θ) * (2 : ℝ) ^ (-(1 + θ)) = 1 := by
            rw [← rpa (by norm_num)]; norm_num
          calc (1 + |x + u|) ^ (-(1 + θ))
              = (2 : ℝ) ^ (1 + θ) * ((2 : ℝ) ^ (-(1 + θ)) * (1 + |x + u|) ^ (-(1 + θ))) := by
                rw [← mul_assoc, hinv, one_mul]
            _ ≤ (2 : ℝ) ^ (1 + θ) * (1 + |x|) ^ (-(1 + θ)) :=
                mlml this (by positivity)
        have := mlml hpow (rpn (aNN x) (-α))
        linarith
      have h1 : ∫ x : ℝ, |x| ^ (-α) * (1 + |x + u|) ^ (-(1 + θ)) ≤ (2 : ℝ) ^ (1 + θ) * J0 := by
        calc ∫ x : ℝ, |x| ^ (-α) * (1 + |x + u|) ^ (-(1 + θ))
            ≤ ∫ x : ℝ, (2 : ℝ) ^ (1 + θ) * (|x| ^ (-α) * (1 + |x|) ^ (-(1 + θ))) :=
              integral_mono hint_lhs (hI_small.const_mul _) hpt
          _ = (2 : ℝ) ^ (1 + θ) * J0 := icm _ _
      have hu_ge : (2 : ℝ) ^ (-α) ≤ (1 + |u|) ^ (-α) :=
        rpl (by positivity) (by linarith) (by linarith)
      have h4 : (2 : ℝ) ^ (1 + θ) ≤ (4 : ℝ) ^ (1 + θ) * (2 : ℝ) ^ (-α) := by
        have h24 : (4 : ℝ) = (2 : ℝ) * (2 : ℝ) := by norm_num
        rw [h24, Real.mul_rpow (by norm_num) (by norm_num), mul_assoc,
          ← rpa (by norm_num : (0 : ℝ) < 2)]
        have h1le : (1 : ℝ) ≤ (2 : ℝ) ^ (1 + θ + -α) :=
          Real.one_le_rpow (by norm_num) (by linarith)
        nlinarith [rpp (by norm_num : (0 : ℝ) < 2) (1 + θ)]
      have hC0 : (4 : ℝ) ^ (1 + θ) * J0 ≤ C0 := by
        dsimp only [C0]
        have : 0 ≤ (4 : ℝ) ^ (1 + θ) * (2 / (1 - α)) := by positivity
        nlinarith [rpn (by norm_num : (0 : ℝ) ≤ 4) α]
      calc ∫ x : ℝ, |x| ^ (-α) * (1 + |x + u|) ^ (-(1 + θ))
          ≤ (2 : ℝ) ^ (1 + θ) * J0 := h1
        _ ≤ ((4 : ℝ) ^ (1 + θ) * (2 : ℝ) ^ (-α)) * J0 := mlmr h4 hJ0_nn
        _ = (4 : ℝ) ^ (1 + θ) * J0 * (2 : ℝ) ^ (-α) := by ring
        _ ≤ C0 * (1 + |u|) ^ (-α) := mul_le_mul hC0 hu_ge (by positivity) (by positivity)
    · push Not at hu
      set R := |u| / 2 with hRdef
      have hR : 0 < R := by rw [hRdef]; linarith
      rw [← integral_add_compl mIcc (s := Icc (-R) R) hint_lhs]
      have hpart1 : ∫ x in Icc (-R) R, |x| ^ (-α) * (1 + |x + u|) ^ (-(1 + θ)) ≤
          (4 : ℝ) ^ (1 + θ) * (2 / (1 - α)) * (1 + |u|) ^ (-α) := by
        have hdom1 : IntegrableOn (fun x : ℝ => (4 / (1 + |u|)) ^ (1 + θ) * |x| ^ (-α))
            (Icc (-R) R) volume :=
          (p_10 (p := -α) (by linarith) hR.le).const_mul _
        have hpt1 : ∀ x ∈ Icc (-R) R,
            |x| ^ (-α) * (1 + |x + u|) ^ (-(1 + θ)) ≤
            (4 / (1 + |u|)) ^ (1 + θ) * |x| ^ (-α) := by
          intro x hx
          have hax : |x| ≤ R := abs_le.mpr hx
          have hxu : (1 + |u|) / 4 ≤ 1 + |x + u| := by
            have htri : |u| - |x| ≤ |x + u| := by
              have h1 := abs_sub (x + u) x
              have : x + u - x = u := by ring
              rw [this] at h1; linarith
            rw [hRdef] at hax; linarith
          have hpow : (1 + |x + u|) ^ (-(1 + θ)) ≤ (4 / (1 + |u|)) ^ (1 + θ) := by
            have := rpl (by positivity) hxu (by linarith : -(1 + θ) ≤ 0)
            refine this.trans_eq ?_
            rw [rpow_neg (by positivity), ← Real.inv_rpow (by positivity), inv_div]
          nlinarith [rpn (aNN x) (-α)]
        have hIntR : ∫ x in Icc (-R) R, |x| ^ (-α) = 2 * (R ^ (1 - α) / (1 - α)) := by
          have := p_11 (p := -α) (by linarith) hR.le
          simpa [sub_eq_add_neg, add_comm] using this
        have hstep1 : ∫ x in Icc (-R) R, |x| ^ (-α) * (1 + |x + u|) ^ (-(1 + θ)) ≤
            (4 / (1 + |u|)) ^ (1 + θ) * (2 * (R ^ (1 - α) / (1 - α))) := by
          calc ∫ x in Icc (-R) R, |x| ^ (-α) * (1 + |x + u|) ^ (-(1 + θ))
              ≤ ∫ x in Icc (-R) R, (4 / (1 + |u|)) ^ (1 + θ) * |x| ^ (-α) :=
                setIntegral_mono_on hint_lhs.integrableOn hdom1 mIcc hpt1
            _ = (4 / (1 + |u|)) ^ (1 + θ) * ∫ x in Icc (-R) R, |x| ^ (-α) :=
                icm _ _
            _ = (4 / (1 + |u|)) ^ (1 + θ) * (2 * (R ^ (1 - α) / (1 - α))) := by rw [hIntR]
        refine hstep1.trans ?_
        have hRle : R ^ (1 - α) ≤ (1 + |u|) ^ (1 - α) :=
          rpow_le_rpow hR.le (by rw [hRdef]; linarith) (by linarith)
        have h4pow : (4 / (1 + |u|)) ^ (1 + θ) =
            (4 : ℝ) ^ (1 + θ) * (1 + |u|) ^ (-(1 + θ)) := by
          rw [Real.div_rpow (by norm_num) (by positivity), div_eq_mul_inv,
            ← rpow_neg (by positivity)]
        have hcombine : (1 + |u|) ^ (-(1 + θ)) * (1 + |u|) ^ (1 - α) ≤ (1 + |u|) ^ (-α) := by
          rw [← rpa (by positivity)]
          exact rpow_le_rpow_of_exponent_le (by linarith [aNN u]) (by linarith)
        rw [h4pow]
        calc (4 : ℝ) ^ (1 + θ) * (1 + |u|) ^ (-(1 + θ)) * (2 * (R ^ (1 - α) / (1 - α)))
            = (4 : ℝ) ^ (1 + θ) * (2 / (1 - α)) * ((1 + |u|) ^ (-(1 + θ)) * R ^ (1 - α)) := by
              ring
          _ ≤ (4 : ℝ) ^ (1 + θ) * (2 / (1 - α)) *
              ((1 + |u|) ^ (-(1 + θ)) * (1 + |u|) ^ (1 - α)) := by gcongr
          _ ≤ (4 : ℝ) ^ (1 + θ) * (2 / (1 - α)) * (1 + |u|) ^ (-α) := by gcongr
      have hpart2 : ∫ x in (Icc (-R) R)ᶜ, |x| ^ (-α) * (1 + |x + u|) ^ (-(1 + θ)) ≤
          (4 : ℝ) ^ α * I0 * (1 + |u|) ^ (-α) := by
        have hdom2 : IntegrableOn (fun x : ℝ =>
            (4 : ℝ) ^ α * (1 + |u|) ^ (-α) * (1 + |x + u|) ^ (-(1 + θ)))
            (Icc (-R) R)ᶜ volume :=
          ((hint_theta.comp_add_right u).const_mul _).integrableOn
        have hpt2 : ∀ x ∈ (Icc (-R) R)ᶜ,
            |x| ^ (-α) * (1 + |x + u|) ^ (-(1 + θ)) ≤
            (4 : ℝ) ^ α * (1 + |u|) ^ (-α) * (1 + |x + u|) ^ (-(1 + θ)) := by
          intro x hx
          have hgt : R < |x| := by
            rw [Set.mem_compl_iff, mem_Icc] at hx
            by_contra hle; push Not at hle
            exact hx (abs_le.mp hle)
          have h4x : (1 + |u|) / 4 ≤ |x| := by rw [hRdef] at hgt; linarith
          have hpow : |x| ^ (-α) ≤ (4 : ℝ) ^ α * (1 + |u|) ^ (-α) := by
            have := rpl (by positivity) h4x (by linarith : -α ≤ 0)
            refine this.trans_eq ?_
            rw [Real.div_rpow (by positivity) (by norm_num), div_eq_mul_inv,
              rpow_neg (by norm_num : (0 : ℝ) ≤ 4), inv_inv, mul_comm]
          exact mlmr hpow (by positivity)
        calc ∫ x in (Icc (-R) R)ᶜ, |x| ^ (-α) * (1 + |x + u|) ^ (-(1 + θ))
            ≤ ∫ x in (Icc (-R) R)ᶜ,
                (4 : ℝ) ^ α * (1 + |u|) ^ (-α) * (1 + |x + u|) ^ (-(1 + θ)) :=
              setIntegral_mono_on hint_lhs.integrableOn hdom2 mIcc.compl hpt2
          _ ≤ ∫ x : ℝ, (4 : ℝ) ^ α * (1 + |u|) ^ (-α) * (1 + |x + u|) ^ (-(1 + θ)) :=
              setIntegral_le_integral ((hint_theta.comp_add_right u).const_mul _)
                (eo fun _ => by positivity)
          _ = (4 : ℝ) ^ α * (1 + |u|) ^ (-α) * ∫ x : ℝ, (1 + |x + u|) ^ (-(1 + θ)) :=
              icm _ _
          _ = (4 : ℝ) ^ α * I0 * (1 + |u|) ^ (-α) := by
              rw [integral_add_right_eq_self (fun y : ℝ => (1 + |y|) ^ (-(1 + θ))) u]; ring
      have hpos_pow : 0 < (1 + |u|) ^ (-α) := by positivity
      have hJ : 0 ≤ (4 : ℝ) ^ (1 + θ) * J0 := by positivity
      dsimp only [C0]
      linarith [mNN hJ hpos_pow.le]
noncomputable def p_16 (α u v : ℝ) : ℝ :=
  ∫ x : ℝ, |x| ^ (-α) / ((1 + |x + u|) * (1 + |x + v|))
lemma p_17 (α u v : ℝ) : p_16 α (-u) (-v) = p_16 α u v := by
  dsimp only [p_16]
  rw [← integral_neg_eq_self (fun x : ℝ => |x| ^ (-α) / ((1 + |x + u|) * (1 + |x + v|)))]
  refine ica (eo fun x => ?_)
  have h1 : |-x + u| = |x + -u| := by rw [← abs_neg (-x + u)]; congr 1; ring
  have h2 : |-x + v| = |x + -v| := by rw [← abs_neg (-x + v)]; congr 1; ring
  simp [h1, h2]
lemma p_18 {α θ : ℝ} (hα1 : -1 / 2 < α) (hα2 : α < 1)
    (hθ0 : 0 < θ) (hθ1 : θ < 1) (hαθ : -α < θ) :
    ∃ C : ℝ, 0 < C ∧ ∀ u v : ℝ,
      p_16 α u v ≤ C * ((1 + |u|) ^ (-α) + (1 + |v|) ^ (-α)) * (1 + |u - v|) ^ (-(1 - θ)) := by
  obtain ⟨CM, hCM, hM⟩ := p_15 hα1 hα2 hθ0 hαθ
  refine ⟨(2 : ℝ) ^ (1 - θ) * CM, by positivity, fun u v => ?_⟩
  have hpt : ∀ x : ℝ, |x| ^ (-α) / ((1 + |x + u|) * (1 + |x + v|)) ≤
      (2 : ℝ) ^ (1 - θ) * (1 + |u - v|) ^ (-(1 - θ)) *
        (|x| ^ (-α) * (1 + |x + u|) ^ (-(1 + θ)) +
         |x| ^ (-α) * (1 + |x + v|) ^ (-(1 + θ))) := by
    intro x
    have ha : 1 ≤ 1 + |x + u| := by linarith [aNN (x + u)]
    have hb : 1 ≤ 1 + |x + v| := by linarith [aNN (x + v)]
    have hinv := p_14 ha hb hθ0 hθ1
    have hsum : 1 + |u - v| ≤ (1 + |x + u|) + (1 + |x + v|) := by
      have : |u - v| ≤ |x + u| + |x + v| := by
        have h := abs_sub (x + u) (x + v)
        have h' : x + u - (x + v) = u - v := by ring
        rw [h'] at h; exact h
      linarith
    have hfrac : (2 / ((1 + |x + u|) + (1 + |x + v|))) ^ (1 - θ) ≤
        (2 : ℝ) ^ (1 - θ) * (1 + |u - v|) ^ (-(1 - θ)) := by
      have hle : 2 / ((1 + |x + u|) + (1 + |x + v|)) ≤ 2 / (1 + |u - v|) :=
        div_le_div_of_nonneg_left (by norm_num) (by positivity) hsum
      refine (rpow_le_rpow (by positivity) hle (by linarith)).trans_eq ?_
      rw [Real.div_rpow (by norm_num) (by positivity), div_eq_mul_inv,
        ← rpow_neg (by positivity)]
    have hstep : 1 / ((1 + |x + u|) * (1 + |x + v|)) ≤
        (2 : ℝ) ^ (1 - θ) * (1 + |u - v|) ^ (-(1 - θ)) *
          ((1 + |x + u|) ^ (-(1 + θ)) + (1 + |x + v|) ^ (-(1 + θ))) :=
      hinv.trans (mlmr hfrac (by positivity))
    calc |x| ^ (-α) / ((1 + |x + u|) * (1 + |x + v|))
        = |x| ^ (-α) * (1 / ((1 + |x + u|) * (1 + |x + v|))) := by ring
      _ ≤ |x| ^ (-α) * ((2 : ℝ) ^ (1 - θ) * (1 + |u - v|) ^ (-(1 - θ)) *
            ((1 + |x + u|) ^ (-(1 + θ)) + (1 + |x + v|) ^ (-(1 + θ)))) :=
          mlml hstep (by positivity)
      _ = (2 : ℝ) ^ (1 - θ) * (1 + |u - v|) ^ (-(1 - θ)) *
            (|x| ^ (-α) * (1 + |x + u|) ^ (-(1 + θ)) +
             |x| ^ (-α) * (1 + |x + v|) ^ (-(1 + θ))) := by ring
  have hint_M : ∀ w : ℝ,
    Integrable (fun x : ℝ => |x| ^ (-α) * (1 + |x + w|) ^ (-(1 + θ))) volume := by
    intro w
    have h1 : IntegrableOn (fun x : ℝ => |x| ^ (-α) * (1 + |x + w|) ^ (-(1 + θ)))
        (Icc (-1) 1) volume := by
      refine (p_10 (p := -α) (by linarith) zL1).mono' (by fun_prop) ?_
      filter_upwards [ae_restrict_mem mIcc] with x _
      rw [nON (by positivity)]
      have hle1 : (1 + |x + w|) ^ (-(1 + θ)) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos (by linarith [aNN (x + w)]) (by linarith)
      nlinarith [rpn (aNN x) (-α)]
    have h2 : IntegrableOn (fun x : ℝ => |x| ^ (-α) * (1 + |x + w|) ^ (-(1 + θ)))
        (Icc (-1) 1)ᶜ volume := by
      by_cases hα0 : 0 ≤ α
      · refine ((p_12 (q := -(1 + θ)) (by linarith)).comp_add_right w).integrableOn.mono'
          (by fun_prop) ?_
        filter_upwards [ae_restrict_mem mIcc.compl] with x hx
        rw [nON (by positivity)]
        have hgt : 1 ≤ |x| := by
          rw [Set.mem_compl_iff, mem_Icc] at hx
          by_contra hlt; push Not at hlt; exact hx (abs_le.mp hlt.le)
        have hle1 : |x| ^ (-α) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hgt (by linarith)
        nlinarith [rpn (by positivity : (0 : ℝ) ≤ 1 + |x + w|) (-(1 + θ))]
      · push Not at hα0
        have hp1 : -α < 1 := by linarith
        have hdom : Integrable (fun x : ℝ =>
            (1 + |x + w|) ^ (-α - (1 + θ)) +
            (1 + |w|) ^ (-α) * (1 + |x + w|) ^ (-(1 + θ))) volume :=
          ((p_12 (by linarith)).comp_add_right w).add
            (((p_12 (by linarith)).comp_add_right w).const_mul _)
        refine hdom.integrableOn.mono' (by fun_prop) ?_
        filter_upwards with x
        rw [nON (by positivity)]
        have hxle : |x| ≤ (1 + |x + w|) + (1 + |w|) := by
          have : |x| ≤ |x + w| + |w| := by simpa using abs_sub (x + w) w
          linarith
        have hrp := (rpow_le_rpow (aNN x) hxle (by linarith)).trans
          (Real.rpow_add_le_add_rpow (by positivity) (by positivity) (by linarith) hp1.le)
        have hmul := mlmr hrp
          (rpn (by positivity : (0 : ℝ) ≤ 1 + |x + w|) (-(1 + θ)))
        refine hmul.trans_eq ?_
        rw [add_mul, ← rpa (by positivity : (0 : ℝ) < 1 + |x + w|), sub_eq_add_neg]
    rw [← integrableOn_univ, ← Set.union_compl_self (Icc (-1 : ℝ) 1)]
    exact h1.union h2
  have hdom : Integrable (fun x : ℝ =>
      (2 : ℝ) ^ (1 - θ) * (1 + |u - v|) ^ (-(1 - θ)) *
        (|x| ^ (-α) * (1 + |x + u|) ^ (-(1 + θ)) +
         |x| ^ (-α) * (1 + |x + v|) ^ (-(1 + θ)))) volume :=
    ((hint_M u).add (hint_M v)).const_mul _
  have hint_lhs : Integrable (fun x : ℝ => |x| ^ (-α) / ((1 + |x + u|) * (1 + |x + v|))) volume :=
    hdom.mono' (Measurable.aestronglyMeasurable (by measurability)) (eo fun x => by
      rw [nON (by positivity)]; exact hpt x)
  calc p_16 α u v
      ≤ ∫ x : ℝ, (2 : ℝ) ^ (1 - θ) * (1 + |u - v|) ^ (-(1 - θ)) *
          (|x| ^ (-α) * (1 + |x + u|) ^ (-(1 + θ)) +
           |x| ^ (-α) * (1 + |x + v|) ^ (-(1 + θ))) :=
        integral_mono hint_lhs hdom hpt
    _ = (2 : ℝ) ^ (1 - θ) * (1 + |u - v|) ^ (-(1 - θ)) *
          ((∫ x : ℝ, |x| ^ (-α) * (1 + |x + u|) ^ (-(1 + θ))) +
           (∫ x : ℝ, |x| ^ (-α) * (1 + |x + v|) ^ (-(1 + θ)))) := by
        rw [icm, integral_add (hint_M u) (hint_M v)]
    _ ≤ (2 : ℝ) ^ (1 - θ) * (1 + |u - v|) ^ (-(1 - θ)) *
          (CM * (1 + |u|) ^ (-α) + CM * (1 + |v|) ^ (-α)) := by
        gcongr
        · exact hM u
        · exact hM v
    _ = (2 : ℝ) ^ (1 - θ) * CM * ((1 + |u|) ^ (-α) + (1 + |v|) ^ (-α)) *
          (1 + |u - v|) ^ (-(1 - θ)) := by ring
lemma p_19 {p : ℝ} (hp1 : -1 < p) (hp2 : p < 1) (a b : ℝ) :
    Integrable (fun x : ℝ => |x| ^ p / ((1 + |x + a|) * (1 + |x + b|))) volume := by
  have hdom : Integrable (fun x : ℝ => |x| ^ p * (1 + |x|) ^ (-2 : ℝ)) volume :=
    p_13 hp1 (by linarith)
  refine (hdom.const_mul ((1 + |a|) * (1 + |b|))).mono'
    (Measurable.aestronglyMeasurable (by measurability)) (eo fun x => ?_)
  rw [nON (by positivity)]
  have h1 : 1 + |x| ≤ (1 + |a|) * (1 + |x + a|) := by
    have : |x| ≤ |a| + |x + a| := by simpa [add_comm] using abs_sub (x + a) a
    nlinarith [aNN a, aNN (x + a)]
  have h2 : 1 + |x| ≤ (1 + |b|) * (1 + |x + b|) := by
    have : |x| ≤ |b| + |x + b| := by simpa [add_comm] using abs_sub (x + b) b
    nlinarith [aNN b, aNN (x + b)]
  have hcu : (1 + |x|) ^ 2 ≤ ((1 + |a|) * (1 + |b|)) * ((1 + |x + a|) * (1 + |x + b|)) := by
    have := mul_le_mul h1 h2 (by positivity) (by positivity)
    linarith [sq (1 + |x|)]
  have hdiv : 1 / ((1 + |x + a|) * (1 + |x + b|)) ≤
      ((1 + |a|) * (1 + |b|)) * (1 + |x|) ^ (-2 : ℝ) := by
    rw [rpow_neg (by positivity), show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast, div_le_iff₀ (by positivity)]
    calc (1 : ℝ) = (1 + |x|) ^ 2 * ((1 + |x|) ^ 2)⁻¹ := (mul_inv_cancel₀ (by positivity)).symm
      _ ≤ (((1 + |a|) * (1 + |b|)) * ((1 + |x + a|) * (1 + |x + b|))) * ((1 + |x|) ^ 2)⁻¹ := by
          gcongr
      _ = ((1 + |a|) * (1 + |b|)) * ((1 + |x|) ^ 2)⁻¹ * ((1 + |x + a|) * (1 + |x + b|)) := by ring
  calc |x| ^ p / ((1 + |x + a|) * (1 + |x + b|))
      = |x| ^ p * (1 / ((1 + |x + a|) * (1 + |x + b|))) := by ring
    _ ≤ |x| ^ p * (((1 + |a|) * (1 + |b|)) * (1 + |x|) ^ (-2 : ℝ)) := by gcongr
    _ = (1 + |a|) * (1 + |b|) * (|x| ^ p * (1 + |x|) ^ (-2 : ℝ)) := by ring
noncomputable def p_20 (α β θ : ℝ) (p : ℝ × ℝ) : ℝ :=
  |p.1| ^ (-β) * |p.2| ^ (-β) * (1 + |p.1|) ^ (-2 * α) * (1 + |p.1 - p.2|) ^ (-2 * (1 - θ))
lemma p_21 (α β θ : ℝ) : Measurable (p_20 α β θ) := by
  unfold p_20; measurability
lemma p_22 (α β θ : ℝ) (p : ℝ × ℝ) : 0 ≤ p_20 α β θ p := by
  dsimp only [p_20]; positivity
lemma p_23 {x s : ℝ} (hx : 0 < x) (_hs : 0 ≤ s) :
    (x / 4) ^ (-s) = (4 : ℝ) ^ s * x ^ (-s) := by
  rw [Real.div_rpow hx.le (by norm_num), div_eq_mul_inv,
    rpow_neg (by norm_num : (0 : ℝ) ≤ 4), inv_inv, mul_comm]
lemma p_24 {α β θ : ℝ} (hβ2 : β < 1) (hθ1 : θ < 1) :
    IntegrableOn (p_20 α β θ) (Icc (-4) 4 ×ˢ Icc (-4) 4) (volume.prod volume) := by
  have hS1m : MeasurableSet (Icc (-4 : ℝ) 4 ×ˢ Icc (-4 : ℝ) 4) :=
    mIcc.prod mIcc
  have h1 := p_10 (p := -β) (R := 4) (by linarith) (by norm_num)
  have hprod : IntegrableOn (fun p : ℝ × ℝ => (5 : ℝ) ^ (max (-2 * α) 0) *
      (|p.1| ^ (-β) * |p.2| ^ (-β))) (Icc (-4) 4 ×ˢ Icc (-4) 4) (volume.prod volume) := by
    rw [IntegrableOn, ← Measure.prod_restrict]
    exact (h1.mul_prod h1).const_mul _
  refine hprod.mono' (p_21 α β θ).aestronglyMeasurable.restrict ?_
  filter_upwards [ae_restrict_mem hS1m] with p hp
  rw [nON (p_22 α β θ p)]
  have h1u : 1 + |p.1| ≤ 5 := by linarith [abs_le.mpr hp.1]
  have ha_le : (1 + |p.1|) ^ (-2 * α) ≤ (5 : ℝ) ^ (max (-2 * α) 0) :=
    (rpow_le_rpow_of_exponent_le (by linarith [aNN p.1]) (le_max_left _ _)).trans
      (rpow_le_rpow (by positivity) h1u (le_max_right _ _))
  have hd_le : (1 + |p.1 - p.2|) ^ (-2 * (1 - θ)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith [aNN (p.1 - p.2)]) (by linarith)
  dsimp only [p_20]
  calc |p.1| ^ (-β) * |p.2| ^ (-β) * (1 + |p.1|) ^ (-2 * α) * (1 + |p.1 - p.2|) ^ (-2 * (1 - θ))
      ≤ |p.1| ^ (-β) * |p.2| ^ (-β) * (5 : ℝ) ^ (max (-2 * α) 0) * 1 := by gcongr
    _ = (5 : ℝ) ^ (max (-2 * α) 0) * (|p.1| ^ (-β) * |p.2| ^ (-β)) := by ring
lemma p_25 {α β θ : ℝ} (hαβ : 1 / 2 < α + β) (hθ_half : θ < 1 / 2) :
    IntegrableOn (p_20 α β θ)
      {p : ℝ × ℝ | 2 < |p.1| ∧ |p.1| / 2 ≤ |p.2| ∧ |p.2| ≤ 2 * |p.1|} (volume.prod volume) := by
  set S2 : Set (ℝ × ℝ) := {p | 2 < |p.1| ∧ |p.1| / 2 ≤ |p.2| ∧ |p.2| ≤ 2 * |p.1|}
  have hS2m : MeasurableSet S2 :=
    (measurableSet_lt mc mf.abs).inter
      ((measurableSet_le (mf.abs.div_const 2) ms.abs).inter
        (measurableSet_le ms.abs (mf.abs.const_mul 2)))
  set C2 : ℝ := max ((2 : ℝ) ^ β) ((2 : ℝ) ^ (-β)) * (2 : ℝ) ^ (max (2 * β) 0)
  have hdom2 : Integrable (fun p : ℝ × ℝ => C2 *
      ((1 + |p.1|) ^ (-2 * (α + β)) * (1 + |p.1 - p.2|) ^ (-2 * (1 - θ))))
      (volume.prod volume) := by
    apply Integrable.const_mul
    rw [iPI (Measurable.aestronglyMeasurable (by measurability))]
    refine ⟨eo fun u => ?_, ?_⟩
    · have h1 := (p_12 (q := -2 * (1 - θ)) (by linarith)).comp_sub_left u
      exact h1.const_mul ((1 + |u|) ^ (-2 * (α + β)))
    · have hval : ∀ u : ℝ, ∫ v : ℝ, ‖(1 + |u|) ^ (-2 * (α + β)) *
          (1 + |u - v|) ^ (-2 * (1 - θ))‖ =
          (1 + |u|) ^ (-2 * (α + β)) * ∫ y : ℝ, (1 + |y|) ^ (-2 * (1 - θ)) := by
        intro u
        simp_rw [nON (by positivity :
          0 ≤ (1 + |u|) ^ (-2 * (α + β)) * (1 + |u - _|) ^ (-2 * (1 - θ)))]
        rw [icm,
          integral_sub_left_eq_self (fun y : ℝ => (1 + |y|) ^ (-2 * (1 - θ))) volume u]
      simp_rw [hval]
      exact (p_12 (q := -2 * (α + β)) (by linarith)).mul_const _
  refine hdom2.integrableOn.mono' (p_21 α β θ).aestronglyMeasurable.restrict ?_
  filter_upwards [ae_restrict_mem hS2m] with p hp
  rcases hp with ⟨hu2, hlo, hhi⟩
  rw [nON (p_22 α β θ p)]
  have hv_le : |p.2| ^ (-β) ≤ max ((2 : ℝ) ^ β) ((2 : ℝ) ^ (-β)) * |p.1| ^ (-β) := by
    by_cases hβ0 : 0 ≤ β
    · have h1 := rpl (by linarith) hlo (by linarith : -β ≤ 0)
      rw [Real.div_rpow (aNN p.1) (by norm_num), div_eq_mul_inv,
        rpow_neg (by norm_num : (0 : ℝ) ≤ 2), inv_inv, mul_comm] at h1
      exact h1.trans (mlmr (le_max_left _ _) (by positivity))
    · push Not at hβ0
      have h1 := rpow_le_rpow (aNN p.2) hhi (by linarith : 0 ≤ -β)
      rw [Real.mul_rpow (by norm_num) (aNN p.1)] at h1
      exact h1.trans (mlmr (le_max_right _ _) (by positivity))
  have hu_le : |p.1| ^ (-2 * β) ≤ (2 : ℝ) ^ (max (2 * β) 0) * (1 + |p.1|) ^ (-2 * β) := by
    have hhalf : (1 + |p.1|) / 2 ≤ |p.1| := by linarith
    by_cases hβ0 : 0 ≤ β
    · have h1 := rpl (by positivity) hhalf (by linarith : -2 * β ≤ 0)
      rw [show -2 * β = -(2 * β) by ring] at h1 ⊢
      rw [Real.div_rpow (by positivity) (by norm_num), div_eq_mul_inv,
        rpow_neg (by norm_num : (0 : ℝ) ≤ 2), inv_inv, mul_comm] at h1
      rw [max_eq_left (by linarith : 0 ≤ 2 * β)]
      simpa [mul_comm] using h1
    · push Not at hβ0
      rw [max_eq_right (by linarith : 2 * β ≤ 0), Real.rpow_zero, one_mul]
      exact rpow_le_rpow (aNN p.1) (by linarith) (by linarith)
  have hprod_u : |p.1| ^ (-β) * |p.1| ^ (-β) = |p.1| ^ (-2 * β) := by
    rw [← rpa (by linarith)]; congr 1; ring
  have hprod_1u : (1 + |p.1|) ^ (-2 * β) * (1 + |p.1|) ^ (-2 * α) =
      (1 + |p.1|) ^ (-2 * (α + β)) := by
    rw [← rpa (by positivity)]; congr 1; ring
  dsimp only [p_20, C2]
  calc |p.1| ^ (-β) * |p.2| ^ (-β) * (1 + |p.1|) ^ (-2 * α) * (1 + |p.1 - p.2|) ^ (-2 * (1 - θ))
      ≤ |p.1| ^ (-β) * (max ((2 : ℝ) ^ β) ((2 : ℝ) ^ (-β)) * |p.1| ^ (-β)) *
          (1 + |p.1|) ^ (-2 * α) * (1 + |p.1 - p.2|) ^ (-2 * (1 - θ)) := by gcongr
    _ = max ((2 : ℝ) ^ β) ((2 : ℝ) ^ (-β)) * |p.1| ^ (-2 * β) *
          (1 + |p.1|) ^ (-2 * α) * (1 + |p.1 - p.2|) ^ (-2 * (1 - θ)) := by rw [← hprod_u]; ring
    _ ≤ max ((2 : ℝ) ^ β) ((2 : ℝ) ^ (-β)) *
          ((2 : ℝ) ^ (max (2 * β) 0) * (1 + |p.1|) ^ (-2 * β)) *
          (1 + |p.1|) ^ (-2 * α) * (1 + |p.1 - p.2|) ^ (-2 * (1 - θ)) := by gcongr
    _ = max ((2 : ℝ) ^ β) ((2 : ℝ) ^ (-β)) * (2 : ℝ) ^ (max (2 * β) 0) *
          ((1 + |p.1|) ^ (-2 * (α + β)) * (1 + |p.1 - p.2|) ^ (-2 * (1 - θ))) := by
        rw [← hprod_1u]; ring
lemma p_26 {α β θ : ℝ} (hβ2 : β < 1) (hθ1 : θ < 1)
    (h_exp1 : -1 - 2 * (α + β) + 2 * θ < -1) :
    IntegrableOn (p_20 α β θ) {p : ℝ × ℝ | 2 < |p.1| ∧ |p.2| < |p.1| / 2}
      (volume.prod volume) := by
  set S3 : Set (ℝ × ℝ) := {p | 2 < |p.1| ∧ |p.2| < |p.1| / 2}
  have hS3m : MeasurableSet S3 :=
    (measurableSet_lt mc mf.abs).inter
      (measurableSet_lt ms.abs (mf.abs.div_const 2))
  have hpt3 : ∀ u v : ℝ, (u, v) ∈ S3 → p_20 α β θ (u, v) ≤
      (4 : ℝ) ^ (2 * (1 - θ)) * (|u| ^ (-β) * (1 + |u|) ^ (-2 * α - 2 * (1 - θ))) * |v| ^ (-β) := by
    intro u v ⟨hu2, hv_lt⟩
    have hdiff : (1 + |u|) / 4 ≤ 1 + |u - v| := by
      have htri : |u| - |v| ≤ |u - v| := by
        have := abs_sub (u - v) (-v); have h1 : u - v - -v = u := by ring
        rw [h1, abs_neg] at this; linarith
      linarith
    have hpow : (1 + |u - v|) ^ (-2 * (1 - θ)) ≤
        (4 : ℝ) ^ (2 * (1 - θ)) * (1 + |u|) ^ (-2 * (1 - θ)) := by
      rw [show -2 * (1 - θ) = -(2 * (1 - θ)) by ring]
      exact (rpl (by positivity) hdiff (by linarith)).trans_eq
        (p_23 (by positivity) (by linarith))
    have hadd : (1 + |u|) ^ (-2 * α) * (1 + |u|) ^ (-2 * (1 - θ)) =
        (1 + |u|) ^ (-2 * α - 2 * (1 - θ)) := by
      rw [← rpa (by positivity)]; congr 1; ring
    dsimp only [p_20]
    calc |u| ^ (-β) * |v| ^ (-β) * (1 + |u|) ^ (-2 * α) * (1 + |u - v|) ^ (-2 * (1 - θ))
        ≤ |u| ^ (-β) * |v| ^ (-β) * (1 + |u|) ^ (-2 * α) *
            ((4 : ℝ) ^ (2 * (1 - θ)) * (1 + |u|) ^ (-2 * (1 - θ))) := by gcongr
      _ = (4 : ℝ) ^ (2 * (1 - θ)) * (|u| ^ (-β) * (1 + |u|) ^ (-2 * α - 2 * (1 - θ))) *
            |v| ^ (-β) := by rw [← hadd]; ring
  rw [← iII hS3m,
    iPI ((p_21 α β θ).indicator hS3m).aestronglyMeasurable]
  have hdom_v : ∀ u : ℝ, Integrable (fun v : ℝ => (Icc (-(|u| / 2)) (|u| / 2)).indicator
      (fun v => (4 : ℝ) ^ (2 * (1 - θ)) *
        (|u| ^ (-β) * (1 + |u|) ^ (-2 * α - 2 * (1 - θ))) * |v| ^ (-β)) v) volume := fun u => by
    rw [iII mIcc]
    exact (p_10 (p := -β) (by linarith) (by positivity)).const_mul _
  have hle_pt : ∀ u v : ℝ, ‖S3.indicator (p_20 α β θ) (u, v)‖ ≤
      (Icc (-(|u| / 2)) (|u| / 2)).indicator
        (fun v => (4 : ℝ) ^ (2 * (1 - θ)) *
          (|u| ^ (-β) * (1 + |u|) ^ (-2 * α - 2 * (1 - θ))) * |v| ^ (-β)) v := fun u v => by
    by_cases hp : (u, v) ∈ S3
    · rw [iom hp, nON (p_22 _ _ _ _),
        iom (show v ∈ Icc (-(|u| / 2)) (|u| / 2) from abs_le.mp hp.2.le)]
      exact hpt3 u v hp
    · rw [ion hp, nZ]
      exact inn (fun _ _ => by positivity) _
  refine ⟨eo fun u => ?_, ?_⟩
  · refine (hdom_v u).mono' (Measurable.aestronglyMeasurable ?_)
      (eo (hle_pt u))
    exact ((p_21 α β θ).indicator hS3m).comp (mc.prodMk measurable_id)
  · have houter : Integrable (fun u : ℝ => (4 : ℝ) ^ (2 * (1 - θ)) * (2 / (1 - β)) *
        (|u| ^ (-β) * (1 + |u|) ^ (1 - β - 2 * α - 2 * (1 - θ)))) volume :=
      (p_13 (p := -β) (q := 1 - β - 2 * α - 2 * (1 - θ))
        (by linarith) (by linarith)).const_mul _
    refine houter.mono' (Measurable.aestronglyMeasurable ?_) (eo fun u => ?_)
    · exact ((((p_21 α β θ).indicator
        hS3m).norm).stronglyMeasurable.integral_prod_right').measurable
    · rw [nON (iNN fun _ => nNN _)]
      have hslice_int : Integrable (fun v : ℝ => ‖S3.indicator (p_20 α β θ) (u, v)‖) volume := by
        refine (hdom_v u).mono' (Measurable.aestronglyMeasurable ?_) (eo fun v => ?_)
        · exact (((p_21 α β θ).indicator hS3m).comp
            (mc.prodMk measurable_id)).norm
        · rw [norm_norm]; exact hle_pt u v
      have hInt : ∫ v : ℝ, (Icc (-(|u| / 2)) (|u| / 2)).indicator
          (fun v => (4 : ℝ) ^ (2 * (1 - θ)) *
            (|u| ^ (-β) * (1 + |u|) ^ (-2 * α - 2 * (1 - θ))) * |v| ^ (-β)) v =
          (4 : ℝ) ^ (2 * (1 - θ)) * (|u| ^ (-β) * (1 + |u|) ^ (-2 * α - 2 * (1 - θ))) *
            (2 * ((|u| / 2) ^ (1 - β) / (1 - β))) := by
        rw [iInd mIcc, icm]
        congr 1
        simpa [sub_eq_add_neg, add_comm] using
          p_11 (p := -β) (R := |u| / 2) (by linarith) (by positivity)
      have h1 := (integral_mono hslice_int (hdom_v u) (hle_pt u)).trans_eq hInt
      refine h1.trans ?_
      have hpow_le : (|u| / 2) ^ (1 - β) ≤ (1 + |u|) ^ (1 - β) :=
        rpow_le_rpow (by positivity) (by linarith [aNN u]) (by linarith)
      have hcomb : (1 + |u|) ^ (-2 * α - 2 * (1 - θ)) * (1 + |u|) ^ (1 - β) =
          (1 + |u|) ^ (1 - β - 2 * α - 2 * (1 - θ)) := by
        rw [← rpa (by positivity)]; congr 1; ring
      have h1b : 0 < 1 - β := by linarith
      calc (4 : ℝ) ^ (2 * (1 - θ)) * (|u| ^ (-β) * (1 + |u|) ^ (-2 * α - 2 * (1 - θ))) *
            (2 * ((|u| / 2) ^ (1 - β) / (1 - β)))
          ≤ (4 : ℝ) ^ (2 * (1 - θ)) * (|u| ^ (-β) * (1 + |u|) ^ (-2 * α - 2 * (1 - θ))) *
            (2 * ((1 + |u|) ^ (1 - β) / (1 - β))) := by gcongr
        _ = (4 : ℝ) ^ (2 * (1 - θ)) * (2 / (1 - β)) *
            (|u| ^ (-β) * (1 + |u|) ^ (1 - β - 2 * α - 2 * (1 - θ))) := by rw [← hcomb]; ring
lemma p_27 {α β θ ε : ℝ} (hβ2 : β < 1) (_hθ1 : θ < 1) (hε0 : 0 < ε)
    (h_exp1 : -1 - 2 * (α + β) + 2 * θ < -1) (h_exp2 : -2 - β + 2 * θ + ε < -1) :
    IntegrableOn (p_20 α β θ) {p : ℝ × ℝ | 2 < |p.2| ∧ 2 * |p.1| < |p.2|}
      (volume.prod volume) := by
  set S4 : Set (ℝ × ℝ) := {p | 2 < |p.2| ∧ 2 * |p.1| < |p.2|}
  have hS4m : MeasurableSet S4 :=
    (measurableSet_lt mc ms.abs).inter
      (measurableSet_lt (mf.abs.const_mul 2) ms.abs)
  set q := max (-β - 2 * α) (-1 + ε)
  have hq_gt : -1 < q := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  have hq_pos : 0 < q + 1 := by linarith
  have hq_exp : -β + (q + 1 - 2 * (1 - θ)) < -1 := by
    dsimp only [q]
    rcases max_cases (-β - 2 * α) (-1 + ε) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> linarith
  set C4 : ℝ := (4 : ℝ) ^ (2 * (1 - θ)) * (2 : ℝ) ^ (max (-2 * α) 0)
  have hle_pt : ∀ v u : ℝ, ‖S4.indicator (p_20 α β θ) (u, v)‖ ≤
      C4 * (|v| ^ (-β) * (1 + |v|) ^ (-2 * (1 - θ))) *
        ((Icc (-1 : ℝ) 1).indicator (fun x => |x| ^ (-β)) u +
         (Icc (-(|v| / 2)) (|v| / 2)).indicator (fun x => |x| ^ q) u) := fun v u => by
    by_cases hp : (u, v) ∈ S4
    · rcases hp with ⟨hv2, hu_lt⟩
      rw [iom (show (u, v) ∈ S4 from ⟨hv2, hu_lt⟩),
        nON (p_22 _ _ _ _),
        iom (s := Icc (-(|v| / 2)) (|v| / 2))
          (abs_le.mp (by linarith))]
      have hdiff : (1 + |v|) / 4 ≤ 1 + |u - v| := by
        have htri : |v| - |u| ≤ |u - v| := by
          have := abs_sub (u - v) u; have h1 : u - v - u = -v := by ring
          rw [h1, abs_neg] at this; linarith
        linarith
      have hpow : (1 + |u - v|) ^ (-2 * (1 - θ)) ≤
          (4 : ℝ) ^ (2 * (1 - θ)) * (1 + |v|) ^ (-2 * (1 - θ)) := by
        rw [show -2 * (1 - θ) = -(2 * (1 - θ)) by ring]
        exact (rpl (by positivity) hdiff (by linarith)).trans_eq
          (p_23 (by positivity) (by linarith))
      have hu_bd : |u| ^ (-β) * (1 + |u|) ^ (-2 * α) ≤
          (2 : ℝ) ^ (max (-2 * α) 0) * ((Icc (-1 : ℝ) 1).indicator (fun x => |x| ^ (-β)) u +
            |u| ^ q) := by
        by_cases hu1 : |u| ≤ 1
        · rw [iom (show u ∈ Icc (-1 : ℝ) 1 from abs_le.mp hu1)]
          have h1u : (1 + |u|) ^ (-2 * α) ≤ (2 : ℝ) ^ (max (-2 * α) 0) :=
            (rpow_le_rpow_of_exponent_le (by linarith [aNN u]) (le_max_left _ _)).trans
              (rpow_le_rpow (by positivity) (by linarith) (le_max_right _ _))
          have hmul := mlml h1u (rpn (aNN u) (-β))
          have hnn : 0 ≤ (2 : ℝ) ^ (max (-2 * α) 0) * |u| ^ q := by positivity
          linarith
        · push Not at hu1
          rw [ion (fun h => by linarith [abs_le.mpr h]), zero_add]
          have h1u : (1 + |u|) ^ (-2 * α) ≤ (2 : ℝ) ^ (max (-2 * α) 0) * |u| ^ (-2 * α) := by
            by_cases hα0 : 0 ≤ α
            · rw [max_eq_right (by linarith : -2 * α ≤ 0), Real.rpow_zero, one_mul]
              exact rpl (by linarith) (by linarith) (by linarith)
            · push Not at hα0
              rw [max_eq_left (by linarith : 0 ≤ -2 * α)]
              exact (rpow_le_rpow (by positivity) (by linarith : 1 + |u| ≤ 2 * |u|)
                (by linarith)).trans_eq (Real.mul_rpow (by norm_num) (aNN u))
          have hadd : |u| ^ (-β) * |u| ^ (-2 * α) = |u| ^ (-β - 2 * α) := by
            rw [← rpa (by linarith)]; congr 1; ring
          calc |u| ^ (-β) * (1 + |u|) ^ (-2 * α)
              ≤ |u| ^ (-β) * ((2 : ℝ) ^ (max (-2 * α) 0) * |u| ^ (-2 * α)) := by gcongr
            _ = (2 : ℝ) ^ (max (-2 * α) 0) * |u| ^ (-β - 2 * α) := by rw [← hadd]; ring
            _ ≤ (2 : ℝ) ^ (max (-2 * α) 0) * |u| ^ q :=
                mlml
                  (rpow_le_rpow_of_exponent_le hu1.le (le_max_left _ _)) (by positivity)
      dsimp only [p_20, C4]
      calc |u| ^ (-β) * |v| ^ (-β) * (1 + |u|) ^ (-2 * α) * (1 + |u - v|) ^ (-2 * (1 - θ))
          ≤ |u| ^ (-β) * |v| ^ (-β) * (1 + |u|) ^ (-2 * α) *
              ((4 : ℝ) ^ (2 * (1 - θ)) * (1 + |v|) ^ (-2 * (1 - θ))) := by gcongr
        _ = (4 : ℝ) ^ (2 * (1 - θ)) * (|v| ^ (-β) * (1 + |v|) ^ (-2 * (1 - θ))) *
              (|u| ^ (-β) * (1 + |u|) ^ (-2 * α)) := by ring
        _ ≤ (4 : ℝ) ^ (2 * (1 - θ)) * (|v| ^ (-β) * (1 + |v|) ^ (-2 * (1 - θ))) *
              ((2 : ℝ) ^ (max (-2 * α) 0) *
                ((Icc (-1 : ℝ) 1).indicator (fun x => |x| ^ (-β)) u + |u| ^ q)) := by gcongr
        _ = (4 : ℝ) ^ (2 * (1 - θ)) * (2 : ℝ) ^ (max (-2 * α) 0) *
              (|v| ^ (-β) * (1 + |v|) ^ (-2 * (1 - θ))) *
              ((Icc (-1 : ℝ) 1).indicator (fun x => |x| ^ (-β)) u + |u| ^ q) := by ring
    · rw [ion hp, nZ]
      have hnn1 : 0 ≤ (Icc (-1 : ℝ) 1).indicator (fun x => |x| ^ (-β)) u :=
        inn (fun _ _ => by positivity) _
      have hnn2 : 0 ≤ (Icc (-(|v| / 2)) (|v| / 2)).indicator (fun x => |x| ^ q) u :=
        inn (fun _ _ => by positivity) _
      positivity
  have hdom_u : ∀ v : ℝ, Integrable (fun u : ℝ => C4 * (|v| ^ (-β) * (1 + |v|) ^ (-2 * (1 - θ))) *
      ((Icc (-1 : ℝ) 1).indicator (fun x => |x| ^ (-β)) u +
       (Icc (-(|v| / 2)) (|v| / 2)).indicator (fun x => |x| ^ q) u)) volume := fun v => by
    refine (Integrable.add ?_ ?_).const_mul _
    · rw [iII mIcc]
      exact p_10 (p := -β) (by linarith) zL1
    · rw [iII mIcc]
      exact p_10 hq_gt (by positivity)
  rw [← iII hS4m,
    integrable_prod_iff' ((p_21 α β θ).indicator hS4m).aestronglyMeasurable]
  refine ⟨eo fun v => ?_, ?_⟩
  · refine (hdom_u v).mono' (Measurable.aestronglyMeasurable ?_) (eo (hle_pt v))
    exact ((p_21 α β θ).indicator hS4m).comp (measurable_id.prodMk mc)
  · have houter : Integrable (fun v : ℝ =>
        C4 * (2 / (1 - β)) * (|v| ^ (-β) * (1 + |v|) ^ (-2 * (1 - θ))) +
        C4 * (2 / (q + 1)) * (|v| ^ (-β) * (1 + |v|) ^ (q + 1 - 2 * (1 - θ)))) volume :=
      ((p_13 (p := -β) (q := -2 * (1 - θ))
        (by linarith) (by linarith)).const_mul _).add
      ((p_13 (p := -β) (q := q + 1 - 2 * (1 - θ))
        (by linarith) hq_exp).const_mul _)
    refine houter.mono' (Measurable.aestronglyMeasurable ?_) (eo fun v => ?_)
    · exact ((((p_21 α β θ).indicator hS4m).norm).stronglyMeasurable.integral_prod_left').measurable
    · rw [nON (iNN fun _ => nNN _)]
      have hslice_int : Integrable (fun u : ℝ => ‖S4.indicator (p_20 α β θ) (u, v)‖) volume := by
        refine (hdom_u v).mono' (Measurable.aestronglyMeasurable ?_) (eo fun u => ?_)
        · exact (((p_21 α β θ).indicator hS4m).comp
            (measurable_id.prodMk mc)).norm
        · rw [norm_norm]; exact hle_pt v u
      have hInt : ∫ u : ℝ, C4 * (|v| ^ (-β) * (1 + |v|) ^ (-2 * (1 - θ))) *
          ((Icc (-1 : ℝ) 1).indicator (fun x => |x| ^ (-β)) u +
           (Icc (-(|v| / 2)) (|v| / 2)).indicator (fun x => |x| ^ q) u) =
          C4 * (|v| ^ (-β) * (1 + |v|) ^ (-2 * (1 - θ))) *
            (2 / (1 - β) + 2 * ((|v| / 2) ^ (q + 1) / (q + 1))) := by
        rw [icm, integral_add]
        · congr 1
          rw [iInd mIcc, iInd mIcc,
            p_11 (p := -β) (by linarith) zL1,
            p_11 hq_gt (by positivity), Real.one_rpow]
          ring_nf
        · rw [iII mIcc]
          exact p_10 (p := -β) (by linarith) zL1
        · rw [iII mIcc]
          exact p_10 hq_gt (by positivity)
      have h1 := (integral_mono hslice_int (hdom_u v) (hle_pt v)).trans_eq hInt
      refine h1.trans ?_
      have hpow_le : (|v| / 2) ^ (q + 1) ≤ (1 + |v|) ^ (q + 1) :=
        rpow_le_rpow (by positivity) (by linarith [aNN v]) hq_pos.le
      have hcomb : (1 + |v|) ^ (-2 * (1 - θ)) * (1 + |v|) ^ (q + 1) =
          (1 + |v|) ^ (q + 1 - 2 * (1 - θ)) := by
        rw [← rpa (by positivity)]; congr 1; ring
      calc C4 * (|v| ^ (-β) * (1 + |v|) ^ (-2 * (1 - θ))) *
            (2 / (1 - β) + 2 * ((|v| / 2) ^ (q + 1) / (q + 1)))
          ≤ C4 * (|v| ^ (-β) * (1 + |v|) ^ (-2 * (1 - θ))) *
            (2 / (1 - β) + 2 * ((1 + |v|) ^ (q + 1) / (q + 1))) := by gcongr
        _ = C4 * (2 / (1 - β)) * (|v| ^ (-β) * (1 + |v|) ^ (-2 * (1 - θ))) +
            C4 * (2 / (q + 1)) * (|v| ^ (-β) * (1 + |v|) ^ (q + 1 - 2 * (1 - θ))) := by
          rw [← hcomb]; ring
lemma p_28 {α β θ ε : ℝ}
    (hβ2 : β < 1) (hαβ : 1 / 2 < α + β) (hθ_half : θ < 1 / 2) (hε0 : 0 < ε)
    (h_exp1 : -1 - 2 * (α + β) + 2 * θ < -1) (h_exp2 : -2 - β + 2 * θ + ε < -1) :
    Integrable (p_20 α β θ) (volume.prod volume) := by
  have hcov : (univ : Set (ℝ × ℝ)) ⊆
      (Icc (-4) 4 ×ˢ Icc (-4) 4) ∪
        ({p : ℝ × ℝ | 2 < |p.1| ∧ |p.1| / 2 ≤ |p.2| ∧ |p.2| ≤ 2 * |p.1|} ∪
          ({p : ℝ × ℝ | 2 < |p.1| ∧ |p.2| < |p.1| / 2} ∪
            {p : ℝ × ℝ | 2 < |p.2| ∧ 2 * |p.1| < |p.2|})) := by
    intro ⟨u, v⟩ _
    by_cases hu : |u| ≤ 2
    · by_cases hv : |v| ≤ 4
      · exact Or.inl ⟨abs_le.mp (by linarith), abs_le.mp hv⟩
      · push Not at hv; exact Or.inr (Or.inr (Or.inr ⟨by linarith, by linarith⟩))
    · push Not at hu
      by_cases hlow : |v| < |u| / 2
      · exact Or.inr (Or.inr (Or.inl ⟨hu, hlow⟩))
      · push Not at hlow
        by_cases hhigh : |v| ≤ 2 * |u|
        · exact Or.inr (Or.inl ⟨hu, hlow, hhigh⟩)
        · push Not at hhigh; exact Or.inr (Or.inr (Or.inr ⟨by linarith, hhigh⟩))
  rw [← integrableOn_univ]
  exact ((p_24 hβ2 (by linarith)).union
    ((p_25 hαβ hθ_half).union
      ((p_26 hβ2 (by linarith) h_exp1).union
        (p_27 hβ2 (by linarith) hε0 h_exp1 h_exp2)))).mono_set hcov
lemma p_29 {α β : ℝ}
    (hα1 : -1 / 2 < α) (hα2 : α < 1) (_hβ1 : -1 / 2 < β) (hβ2 : β < 1) (hαβ : 1 / 2 < α + β) :
    Integrable (fun p : ℝ × ℝ => |p.1| ^ (-β) * |p.2| ^ (-β) * (p_16 α p.1 p.2) ^ 2)
      (volume.prod volume) := by
  set ε : ℝ := min (1 / 16) (min ((1 / 2 + α) / 8) (min ((1 / 2 + β) / 8)
    (min ((1 - α) / 8) (min ((1 - β) / 8) ((α + β - 1 / 2) / 8)))))
  have hε0 : 0 < ε := lt_min (by norm_num) (lt_min (by linarith) (lt_min (by linarith)
    (lt_min (by linarith) (lt_min (by linarith) (by linarith)))))
  have hε16 : ε ≤ 1 / 16 := min_le_left _ _
  have hε_a : ε ≤ (1 / 2 + α) / 8 := (min_le_right _ _).trans (min_le_left _ _)
  have hε_b : ε ≤ (1 / 2 + β) / 8 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hε_ab : ε ≤ (α + β - 1 / 2) / 8 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_right _ _))))
  set θ : ℝ := max 0 (-α) + ε
  have hθ0 : 0 < θ := by dsimp only [θ]; linarith [le_max_left (0 : ℝ) (-α)]
  have hαθ : -α < θ := by dsimp only [θ]; linarith [le_max_right (0 : ℝ) (-α)]
  have hθ_half : θ < 1 / 2 := by
    dsimp only [θ]; rcases max_cases (0 : ℝ) (-α) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> linarith
  have h_exp1 : -1 - 2 * (α + β) + 2 * θ < -1 := by
    dsimp only [θ]; rcases max_cases (0 : ℝ) (-α) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> linarith
  have h_exp2 : -2 - β + 2 * θ + ε < -1 := by
    dsimp only [θ]; rcases max_cases (0 : ℝ) (-α) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> linarith
  obtain ⟨CK, hCK, hK⟩ := p_18 hα1 hα2 hθ0 (by linarith) hαθ
  have hW := p_28 (α := α) hβ2 hαβ hθ_half hε0 h_exp1 h_exp2
  have hW_swap : Integrable (fun p : ℝ × ℝ => p_20 α β θ (p.2, p.1)) (volume.prod volume) :=
    ((Measure.measurePreserving_swap (μ := volume) (ν := volume)).integrable_comp_emb
      (MeasurableEquiv.prodComm (α := ℝ) (β := ℝ)).measurableEmbedding).mpr hW
  have hmK : Measurable (fun p : ℝ × ℝ => p_16 α p.1 p.2) := by
    have hm_num : Measurable (fun q : (ℝ × ℝ) × ℝ => |q.2| ^ (-α)) :=
      (ms.abs).pow_const (-α)
    have hm_d1 : Measurable (fun q : (ℝ × ℝ) × ℝ => 1 + |q.2 + q.1.1|) :=
      mc.add (ms.add (mf.comp mf)).abs
    have hm_d2 : Measurable (fun q : (ℝ × ℝ) × ℝ => 1 + |q.2 + q.1.2|) :=
      mc.add (ms.add (ms.comp mf)).abs
    exact (hm_num.div (hm_d1.mul hm_d2)).stronglyMeasurable.integral_prod_right'.measurable
  have hdom := (hW.add hW_swap).const_mul (2 * CK ^ 2)
  have hm_lhs : Measurable (fun p : ℝ × ℝ => |p.1| ^ (-β) * |p.2| ^ (-β) * (p_16 α p.1 p.2) ^ 2) :=
    (((mf.abs.pow_const (-β)).mul (ms.abs.pow_const (-β))).mul (hmK.pow_const 2))
  refine hdom.mono' hm_lhs.aestronglyMeasurable
    (eo fun ⟨u, v⟩ => ?_)
  rw [nON (by positivity)]
  have hK_nn : 0 ≤ p_16 α u v := iNN fun _ => by positivity
  have hsq : (p_16 α u v) ^ 2 ≤ 2 * CK ^ 2 *
      ((1 + |u|) ^ (-2 * α) + (1 + |v|) ^ (-2 * α)) * (1 + |u - v|) ^ (-2 * (1 - θ)) := by
    have h1 := pow_le_pow_left₀ hK_nn (hK u v) 2
    have ha2 : ((1 + |u|) ^ (-α)) ^ 2 = (1 + |u|) ^ (-2 * α) := by
      rw [← Real.rpow_natCast, ← rpow_mul (by positivity)]; congr 1; norm_num; ring
    have hb2 : ((1 + |v|) ^ (-α)) ^ 2 = (1 + |v|) ^ (-2 * α) := by
      rw [← Real.rpow_natCast, ← rpow_mul (by positivity)]; congr 1; norm_num; ring
    have h2 : ((1 + |u|) ^ (-α) + (1 + |v|) ^ (-α)) ^ 2 ≤
        2 * ((1 + |u|) ^ (-2 * α) + (1 + |v|) ^ (-2 * α)) := by
      rw [← ha2, ← hb2]; nlinarith [sq_nonneg ((1 + |u|) ^ (-α) - (1 + |v|) ^ (-α))]
    have h3 : ((1 + |u - v|) ^ (-(1 - θ))) ^ 2 = (1 + |u - v|) ^ (-2 * (1 - θ)) := by
      rw [← Real.rpow_natCast, ← rpow_mul (by positivity)]; congr 1; norm_num; ring
    calc (p_16 α u v) ^ 2
        ≤ (CK * ((1 + |u|) ^ (-α) + (1 + |v|) ^ (-α)) * (1 + |u - v|) ^ (-(1 - θ))) ^ 2 := h1
      _ = CK ^ 2 * ((1 + |u|) ^ (-α) + (1 + |v|) ^ (-α)) ^ 2 *
            ((1 + |u - v|) ^ (-(1 - θ))) ^ 2 := by ring
      _ ≤ CK ^ 2 * (2 * ((1 + |u|) ^ (-2 * α) + (1 + |v|) ^ (-2 * α))) *
            (1 + |u - v|) ^ (-2 * (1 - θ)) := by rw [h3]; gcongr
      _ = 2 * CK ^ 2 * ((1 + |u|) ^ (-2 * α) + (1 + |v|) ^ (-2 * α)) *
            (1 + |u - v|) ^ (-2 * (1 - θ)) := by ring
  simp only [Pi.add_apply, p_20]
  rw [aSC v u]
  calc |u| ^ (-β) * |v| ^ (-β) * (p_16 α u v) ^ 2
      ≤ |u| ^ (-β) * |v| ^ (-β) * (2 * CK ^ 2 *
          ((1 + |u|) ^ (-2 * α) + (1 + |v|) ^ (-2 * α)) * (1 + |u - v|) ^ (-2 * (1 - θ))) := by
            gcongr
    _ = 2 * CK ^ 2 * (|u| ^ (-β) * |v| ^ (-β) * (1 + |u|) ^ (-2 * α) *
          (1 + |u - v|) ^ (-2 * (1 - θ)) +
          |v| ^ (-β) * |u| ^ (-β) * (1 + |v|) ^ (-2 * α) *
          (1 + |u - v|) ^ (-2 * (1 - θ))) := by ring
lemma p_30 {t α β : ℝ} (ht : 0 < t) (hβ1 : -1 / 2 < β) (hβ2 : β < 1)
    (p : ℝ × ℝ) :
    ‖targetFn t α β (p_1.symm p)‖ₑ ^ (2 : ℕ) ≤
      eOR ((t + 2) ^ 4) *
        ∫⁻ u : ℝ, ∫⁻ v : ℝ,
          eOR (|u| ^ (-β) * |v| ^ (-β) *
            (|p.1| ^ (-α) / ((1 + |p.1 + u|) * (1 + |p.1 + v|))) *
            (|p.2| ^ (-α) / ((1 + |p.2 - u|) * (1 + |p.2 - v|)))) := by
  rcases p with ⟨x1, x2⟩
  set g : ℝ → ℝ := fun u => |u| ^ (-β) / ((1 + |x1 + u|) * (1 + |x2 - u|))
  have hg_nn : ∀ u, 0 ≤ g u := fun _ => by dsimp only [g]; positivity
  have hg_int : Integrable g volume := by
    have := p_19 (p := -β) (by linarith) (by linarith) x1 (-x2)
    refine this.congr (eo fun u => ?_)
    dsimp only [g]
    have h2 : |u + -x2| = |x2 - u| := by rw [← abs_neg (u + -x2)]; congr 1; ring
    rw [add_comm u x1, h2]
  have hbd_int : ‖∫ u : ℝ, p_6 t (x1 + u) * p_6 t (x2 - u) * ((|u| ^ (-β) : ℝ) : ℂ)‖ ≤
      (t + 2) ^ 2 * ∫ u : ℝ, g u := by
    have hpt : ∀ u : ℝ,
        ‖p_6 t (x1 + u) * p_6 t (x2 - u) * ((|u| ^ (-β) : ℝ) : ℂ)‖ ≤
          (t + 2) ^ 2 * g u := fun u => by
      rw [nM, nM, cnr, nON (by positivity)]
      have hm := mul_le_mul (p_8 (y := x1 + u) ht) (p_8 (y := x2 - u) ht)
        (nNN _) (by positivity)
      dsimp only [g]
      calc ‖p_6 t (x1 + u)‖ * ‖p_6 t (x2 - u)‖ * |u| ^ (-β)
          ≤ ((t + 2) / (1 + |x1 + u|) * ((t + 2) / (1 + |x2 - u|))) * |u| ^ (-β) :=
            mlmr hm (by positivity)
        _ = (t + 2) ^ 2 * (|u| ^ (-β) / ((1 + |x1 + u|) * (1 + |x2 - u|))) := by field_simp
    have hraw : Measurable (p_6 t) := by unfold p_6; measurability
    have hint_n : Integrable (fun u : ℝ =>
        ‖p_6 t (x1 + u) * p_6 t (x2 - u) * ((|u| ^ (-β) : ℝ) : ℂ)‖) volume :=
      (hg_int.const_mul _).mono' (Measurable.aestronglyMeasurable (by measurability))
        (eo fun u => by rw [norm_norm]; exact hpt u)
    calc ‖∫ u : ℝ, p_6 t (x1 + u) * p_6 t (x2 - u) * ((|u| ^ (-β) : ℝ) : ℂ)‖
        ≤ ∫ u : ℝ, ‖p_6 t (x1 + u) * p_6 t (x2 - u) * ((|u| ^ (-β) : ℝ) : ℂ)‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ u : ℝ, (t + 2) ^ 2 * g u := integral_mono hint_n (hg_int.const_mul _) hpt
      _ = (t + 2) ^ 2 * ∫ u : ℝ, g u := icm _ _
  have hnorm : ‖targetFn t α β (p_1.symm (x1, x2))‖ ≤
      |x1| ^ (-α / 2) * |x2| ^ (-α / 2) * (t + 2) ^ 2 * ∫ u : ℝ, g u := by
    dsimp only [targetFn]
    rw [p_2, p_3, nM, cnr,
      nON (by positivity), abs_mul,
      Real.mul_rpow (aNN x1) (aNN x2)]
    calc |x1| ^ (-α / 2) * |x2| ^ (-α / 2) *
          ‖∫ u : ℝ, p_6 t (x1 + u) * p_6 t (x2 - u) * ((|u| ^ (-β) : ℝ) : ℂ)‖
        ≤ |x1| ^ (-α / 2) * |x2| ^ (-α / 2) * ((t + 2) ^ 2 * ∫ u : ℝ, g u) :=
          mlml hbd_int (by positivity)
      _ = |x1| ^ (-α / 2) * |x2| ^ (-α / 2) * (t + 2) ^ 2 * ∫ u : ℝ, g u := by ring
  have hsq : ‖targetFn t α β (p_1.symm (x1, x2))‖ ^ 2 ≤
      (t + 2) ^ 4 * ((|x1| ^ (-α) * |x2| ^ (-α)) * (∫ u : ℝ, g u) ^ 2) := by
    have ha1 : (|x1| ^ (-α / 2)) ^ 2 = |x1| ^ (-α) := by
      rw [← Real.rpow_natCast, ← rpow_mul (aNN x1)]; congr 1; norm_num
    have ha2 : (|x2| ^ (-α / 2)) ^ 2 = |x2| ^ (-α) := by
      rw [← Real.rpow_natCast, ← rpow_mul (aNN x2)]; congr 1; norm_num
    refine (pow_le_pow_left₀ (nNN _) hnorm 2).trans_eq ?_
    rw [mul_pow, mul_pow, mul_pow, ha1, ha2]; ring
  rw [← ofReal_norm, ← ENNReal.ofReal_pow (nNN _)]
  refine (ENNReal.ofReal_le_ofReal hsq).trans_eq ?_
  rw [ENNReal.ofReal_mul (by positivity)]; congr 1
  have hmg : Measurable (fun u : ℝ => eOR (g u)) :=
    ENNReal.continuous_ofReal.measurable.comp (by dsimp only [g]; measurability)
  rw [sq, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (iNN hg_nn),
    ofReal_integral_eq_lintegral_ofReal hg_int (eo hg_nn),
    ← lintegral_const_mul _ hmg,
    ← lintegral_const_mul _ (hmg.const_mul _)]
  refine lintegral_congr fun u => ?_
  rw [mul_comm (∫⁻ x : ℝ, eOR (g x)), ← lintegral_const_mul _ hmg,
    ← lintegral_const_mul _ (hmg.const_mul _)]
  refine lintegral_congr fun v => ?_
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 1; dsimp only [g]; field_simp
lemma memLp_targetFn {t α β : ℝ} (ht : 0 < t)
    (hα1 : -1 / 2 < α) (hα2 : α < 1) (hβ1 : -1 / 2 < β) (hβ2 : β < 1) (hαβ : 1 / 2 < α + β) :
    MemLp (targetFn t α β) 2 (volume : Measure E2) := by
  have hraw : Measurable (p_6 t) := by unfold p_6; measurability
  have h0 : Measurable (fun x : E2 =>
    x 0) := (EuclideanSpace.proj (0 : Fin 2)).continuous.measurable
  have h1 : Measurable (fun x : E2 =>
    x 1) := (EuclideanSpace.proj (1 : Fin 2)).continuous.measurable
  have hmeas_int : Measurable (fun p : E2 × ℝ =>
      p_6 t (p.1 0 + p.2) * p_6 t (p.1 1 - p.2) * ((|p.2| ^ (-β) : ℝ) : ℂ)) :=
    ((hraw.comp ((h0.comp mf).add ms)).mul
      (hraw.comp ((h1.comp mf).sub ms))).mul
      (cM.comp ((ms.abs).pow_const (-β)))
  have hmeas_f : AESM (targetFn t α β) volume :=
    ((cM.comp (((h0.mul h1).abs).pow_const (-α / 2))).aestronglyMeasurable).mul
      (hmeas_int.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable)
  refine ⟨hmeas_f, ?_⟩
  rw [eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (by norm_num) (by norm_num)]
  simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two]
  have htransfer : ∫⁻ x : E2, ‖targetFn t α β x‖ₑ ^ (2 : ℕ) ∂volume =
      ∫⁻ p : ℝ × ℝ, ‖targetFn t α β (p_1.symm p)‖ₑ ^ (2 : ℕ) ∂(volume.prod volume) :=
    (p_4.symm.lintegral_comp_emb p_1.symm.measurableEmbedding
      (fun x : E2 => ‖targetFn t α β x‖ₑ ^ (2 : ℕ))).symm
  rw [htransfer]
  have hKsq_int := p_29 hα1 hα2 hβ1 hβ2 hαβ
  have hF_meas : Measurable (fun r : (ℝ × ℝ) × (ℝ × ℝ) =>
      eOR (|r.2.1| ^ (-β) * |r.2.2| ^ (-β) *
        (|r.1.1| ^ (-α) / ((1 + |r.1.1 + r.2.1|) * (1 + |r.1.1 + r.2.2|))) *
        (|r.1.2| ^ (-α) / ((1 + |r.1.2 - r.2.1|) * (1 + |r.1.2 - r.2.2|))))) := by
    refine ENNReal.continuous_ofReal.measurable.comp ?_
    have hq1 : Measurable (fun r : (ℝ × ℝ) × (ℝ × ℝ) => r.2.1) := mf.comp ms
    have hq2 : Measurable (fun r : (ℝ × ℝ) × (ℝ × ℝ) => r.2.2) := ms.comp ms
    have hp1 : Measurable (fun r : (ℝ × ℝ) × (ℝ × ℝ) => r.1.1) := mf.comp mf
    have hp2 : Measurable (fun r : (ℝ × ℝ) × (ℝ × ℝ) => r.1.2) := ms.comp mf
    exact (((hq1.abs.pow_const (-β)).mul (hq2.abs.pow_const (-β))).mul
      ((hp1.abs.pow_const (-α)).div ((mc.add (hp1.add hq1).abs).mul
        (mc.add (hp1.add hq2).abs)))).mul
      ((hp2.abs.pow_const (-α)).div ((mc.add (hp2.sub hq1).abs).mul
        (mc.add (hp2.sub hq2).abs)))
  have htonelli : ∫⁻ p : ℝ × ℝ, ‖targetFn t α β (p_1.symm p)‖ₑ ^ (2 : ℕ) ∂(volume.prod volume) ≤
      eOR ((t + 2) ^ 4) *
        ∫⁻ q : ℝ × ℝ, eOR (|q.1| ^ (-β) * |q.2| ^ (-β) * (p_16 α q.1 q.2) ^ 2)
          ∂(volume.prod volume) := by
    calc ∫⁻ p : ℝ × ℝ, ‖targetFn t α β (p_1.symm p)‖ₑ ^ (2 : ℕ) ∂(volume.prod volume)
        ≤ ∫⁻ p : ℝ × ℝ, (eOR ((t + 2) ^ 4) *
            ∫⁻ u : ℝ, ∫⁻ v : ℝ,
              eOR (|u| ^ (-β) * |v| ^ (-β) *
                (|p.1| ^ (-α) / ((1 + |p.1 + u|) * (1 + |p.1 + v|))) *
                (|p.2| ^ (-α) / ((1 + |p.2 - u|) * (1 + |p.2 - v|)))))
            ∂(volume.prod volume) := lintegral_mono (p_30 ht hβ1 hβ2)
      _ = eOR ((t + 2) ^ 4) *
            ∫⁻ p : ℝ × ℝ, ∫⁻ q : ℝ × ℝ,
              eOR (|q.1| ^ (-β) * |q.2| ^ (-β) *
                (|p.1| ^ (-α) / ((1 + |p.1 + q.1|) * (1 + |p.1 + q.2|))) *
                (|p.2| ^ (-α) / ((1 + |p.2 - q.1|) * (1 + |p.2 - q.2|))))
            ∂(volume.prod volume) ∂(volume.prod volume) := by
          have hinner : ∀ p : ℝ × ℝ,
              (∫⁻ u : ℝ, ∫⁻ v : ℝ,
                eOR (|u| ^ (-β) * |v| ^ (-β) *
                  (|p.1| ^ (-α) / ((1 + |p.1 + u|) * (1 + |p.1 + v|))) *
                  (|p.2| ^ (-α) / ((1 + |p.2 - u|) * (1 + |p.2 - v|))))) =
              ∫⁻ q : ℝ × ℝ,
                eOR (|q.1| ^ (-β) * |q.2| ^ (-β) *
                  (|p.1| ^ (-α) / ((1 + |p.1 + q.1|) * (1 + |p.1 + q.2|))) *
                  (|p.2| ^ (-α) / ((1 + |p.2 - q.1|) * (1 + |p.2 - q.2|))))
                ∂(volume.prod volume) := fun p =>
            (lintegral_prod _ (hF_meas.comp (mc.prodMk measurable_id)).aemeasurable).symm
          rw [lintegral_const_mul _ (by
            have : (fun p : ℝ × ℝ => ∫⁻ u : ℝ, ∫⁻ v : ℝ,
              eOR (|u| ^ (-β) * |v| ^ (-β) *
                (|p.1| ^ (-α) / ((1 + |p.1 + u|) * (1 + |p.1 + v|))) *
                (|p.2| ^ (-α) / ((1 + |p.2 - u|) * (1 + |p.2 - v|))))) =
              (fun p : ℝ × ℝ => ∫⁻ q : ℝ × ℝ,
                eOR (|q.1| ^ (-β) * |q.2| ^ (-β) *
                  (|p.1| ^ (-α) / ((1 + |p.1 + q.1|) * (1 + |p.1 + q.2|))) *
                  (|p.2| ^ (-α) / ((1 + |p.2 - q.1|) * (1 + |p.2 - q.2|))))
                ∂(volume.prod volume)) := funext hinner
            rw [this]; exact hF_meas.lintegral_prod_right')]
          congr 1; exact lintegral_congr hinner
      _ = eOR ((t + 2) ^ 4) *
            ∫⁻ q : ℝ × ℝ, ∫⁻ p : ℝ × ℝ,
              eOR (|q.1| ^ (-β) * |q.2| ^ (-β) *
                (|p.1| ^ (-α) / ((1 + |p.1 + q.1|) * (1 + |p.1 + q.2|))) *
                (|p.2| ^ (-α) / ((1 + |p.2 - q.1|) * (1 + |p.2 - q.2|))))
            ∂(volume.prod volume) ∂(volume.prod volume) := by
          rw [lintegral_lintegral_swap hF_meas.aemeasurable]
      _ = eOR ((t + 2) ^ 4) *
            ∫⁻ q : ℝ × ℝ, eOR (|q.1| ^ (-β) * |q.2| ^ (-β) * (p_16 α q.1 q.2) ^ 2)
              ∂(volume.prod volume) := by
          congr 1
          refine lintegral_congr fun ⟨u, v⟩ => ?_
          dsimp only
          have hm1 : Measurable (fun x1 : ℝ =>
            eOR (|x1| ^ (-α) / ((1 + |x1 + u|) * (1 + |x1 + v|)))) :=
            ENNReal.continuous_ofReal.measurable.comp
              ((measurable_id.abs.pow_const (-α)).div
                ((mc.add (measurable_id.add mc).abs).mul
                  (mc.add (measurable_id.add mc).abs)))
          have hm2 : Measurable (fun x2 : ℝ =>
            eOR (|x2| ^ (-α) / ((1 + |x2 - u|) * (1 + |x2 - v|)))) :=
            ENNReal.continuous_ofReal.measurable.comp
              ((measurable_id.abs.pow_const (-α)).div
                ((mc.add (measurable_id.sub mc).abs).mul
                  (mc.add (measurable_id.sub mc).abs)))
          have hm_uv : Measurable (fun p : ℝ × ℝ =>
              eOR (|u| ^ (-β) * |v| ^ (-β) *
                (|p.1| ^ (-α) / ((1 + |p.1 + u|) * (1 + |p.1 + v|))) *
                (|p.2| ^ (-α) / ((1 + |p.2 - u|) * (1 + |p.2 - v|))))) :=
            ENNReal.continuous_ofReal.measurable.comp
              ((mc.mul ((mf.abs.pow_const (-α)).div
                ((mc.add (mf.add mc).abs).mul
                  (mc.add (mf.add mc).abs)))).mul
                ((ms.abs.pow_const (-α)).div
                  ((mc.add (ms.sub mc).abs).mul
                    (mc.add (ms.sub mc).abs))))
          rw [lintegral_prod _ hm_uv.aemeasurable]
          have hfact : ∀ x1 x2 : ℝ,
              eOR (|u| ^ (-β) * |v| ^ (-β) *
                (|x1| ^ (-α) / ((1 + |x1 + u|) * (1 + |x1 + v|))) *
                (|x2| ^ (-α) / ((1 + |x2 - u|) * (1 + |x2 - v|)))) =
              eOR (|u| ^ (-β) * |v| ^ (-β)) *
                eOR (|x1| ^ (-α) / ((1 + |x1 + u|) * (1 + |x1 + v|))) *
                eOR (|x2| ^ (-α) / ((1 + |x2 - u|) * (1 + |x2 - v|))) := fun x1 x2 => by
            rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
          have hstep : (∫⁻ x1 : ℝ, ∫⁻ x2 : ℝ,
              eOR (|u| ^ (-β) * |v| ^ (-β) *
                (|x1| ^ (-α) / ((1 + |x1 + u|) * (1 + |x1 + v|))) *
                (|x2| ^ (-α) / ((1 + |x2 - u|) * (1 + |x2 - v|))))) =
              eOR (|u| ^ (-β) * |v| ^ (-β)) *
                (∫⁻ x1 : ℝ, eOR (|x1| ^ (-α) / ((1 + |x1 + u|) * (1 + |x1 + v|)))) *
                (∫⁻ x2 : ℝ, eOR (|x2| ^ (-α) / ((1 + |x2 - u|) * (1 + |x2 - v|)))) := by
            calc (∫⁻ x1 : ℝ, ∫⁻ x2 : ℝ,
                    eOR (|u| ^ (-β) * |v| ^ (-β) *
                      (|x1| ^ (-α) / ((1 + |x1 + u|) * (1 + |x1 + v|))) *
                      (|x2| ^ (-α) / ((1 + |x2 - u|) * (1 + |x2 - v|)))))
                = ∫⁻ x1 : ℝ, (eOR (|u| ^ (-β) * |v| ^ (-β)) *
                    eOR (|x1| ^ (-α) / ((1 + |x1 + u|) * (1 + |x1 + v|)))) *
                    (∫⁻ x2 : ℝ, eOR (|x2| ^ (-α) / ((1 + |x2 - u|) * (1 + |x2 - v|)))) := by
                  refine lintegral_congr fun x1 => ?_
                  rw [← lintegral_const_mul _ hm2]
                  exact lintegral_congr (hfact x1)
              _ = (∫⁻ x1 : ℝ, eOR (|u| ^ (-β) * |v| ^ (-β)) *
                    eOR (|x1| ^ (-α) / ((1 + |x1 + u|) * (1 + |x1 + v|)))) *
                    (∫⁻ x2 : ℝ, eOR (|x2| ^ (-α) / ((1 + |x2 - u|) * (1 + |x2 - v|)))) :=
                  lintegral_mul_const _ (hm1.const_mul _)
              _ = eOR (|u| ^ (-β) * |v| ^ (-β)) *
                    (∫⁻ x1 : ℝ, eOR (|x1| ^ (-α) / ((1 + |x1 + u|) * (1 + |x1 + v|)))) *
                    (∫⁻ x2 : ℝ, eOR (|x2| ^ (-α) / ((1 + |x2 - u|) * (1 + |x2 - v|)))) := by
                  rw [lintegral_const_mul _ hm1]
          rw [hstep]
          have hint1 := p_19 (p := -α) (by linarith) (by linarith) u v
          have hint2 : Integrable (fun x : ℝ => |x| ^ (-α) / ((1 + |x - u|) *
            (1 + |x - v|))) volume := by
            simpa [sub_eq_add_neg] using
              p_19 (p := -α) (by linarith) (by linarith) (-u) (-v)
          rw [← ofReal_integral_eq_lintegral_ofReal hint1 (eo fun _ => by positivity),
            ← ofReal_integral_eq_lintegral_ofReal hint2 (eo fun _ => by positivity)]
          have h2eq : (∫ x : ℝ, |x| ^ (-α) / ((1 + |x - u|) * (1 + |x - v|))) = p_16 α u v := by
            rw [← p_17 α u v]; dsimp only [p_16]; simp [sub_eq_add_neg]
          rw [h2eq,
            show (∫ x : ℝ, |x| ^ (-α) / ((1 + |x + u|) * (1 + |x + v|))) = p_16 α u v from rfl]
          have hKnn : 0 ≤ p_16 α u v := iNN fun _ => by positivity
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), sq]
          congr 1; ring
  refine lt_of_le_of_lt htonelli (ENNReal.mul_lt_top eLT ?_)
  rw [← ofReal_integral_eq_lintegral_ofReal hKsq_int (eo fun _ => by positivity)]
  exact eLT
lemma p_32 : ∀ᵐ x : ℝ ∂volume, x ≠ 0 := by
  rw [ae_iff]; simp
lemma p_33 {p : ℝ} (hp : p < -1) :
    IntegrableOn (fun x : ℝ => |x| ^ p) (Icc (-1 : ℝ) 1)ᶜ volume := by
  have hpos : IntegrableOn (fun x : ℝ => |x| ^ p) (Ioi 1) volume :=
    (integrableOn_Ioi_rpow_of_lt hp zero_lt_one).congr_fun
      (fun x hx => by rw [abs_of_pos (lt_trans zero_lt_one hx)]) measurableSet_Ioi
  have hneg : IntegrableOn (fun x : ℝ => |x| ^ p) (Iio (-1)) volume := by
    have hmp := Measure.measurePreserving_neg (volume : Measure ℝ)
    have hpre : (fun x : ℝ => -x) ⁻¹' Ioi (1 : ℝ) = Iio (-1) := by ext x; simp
    rw [← hpre]
    exact ((hmp.integrableOn_comp_preimage (MeasurableEquiv.neg ℝ).measurableEmbedding
      (f := fun x : ℝ => |x| ^ p) (s := Ioi 1)).mpr hpos).congr_fun
      (fun _ _ => by simp) (by rw [hpre]; exact measurableSet_Iio)
  have heq : (Icc (-1 : ℝ) 1)ᶜ = Iio (-1) ∪ Ioi 1 := by
    ext x; simp [mem_Icc, Set.mem_Iio, mem_Ioi]; constructor
    · intro h; by_cases hx : x < -1
      · exact Or.inl hx
      · push Not at hx; exact Or.inr (h hx)
    · rintro (h | h) hle <;> linarith
  rw [heq]; exact hneg.union hpos
lemma p_34 {a c : ℝ} (ha : 0 < a) (hc : 0 < c) :
    ∫ s in Ioi (0 : ℝ), s ^ (a - 1) * Real.exp (-c * s) = c ^ (-a) * Γ a := by
  have hsub := integral_comp_mul_right_Ioi (fun u : ℝ => u ^ (a - 1) * Real.exp (-u)) 0 hc
  rw [zM, smul_eq_mul] at hsub
  have hgam : ∫ u in Ioi (0 : ℝ), u ^ (a - 1) * Real.exp (-u) = Γ a := by
    rw [Real.Gamma_eq_integral ha]
    refine sICF measurableSet_Ioi fun u _ => mul_comm _ _
  rw [hgam] at hsub
  have hcongr : ∫ s in Ioi (0 : ℝ), (s * c) ^ (a - 1) * Real.exp (-(s * c)) =
      c ^ (a - 1) * ∫ s in Ioi (0 : ℝ), s ^ (a - 1) * Real.exp (-c * s) := by
    rw [← icm]
    refine sICF measurableSet_Ioi fun s hs => ?_
    rw [Real.mul_rpow (le_of_lt hs) hc.le, mul_comm s c]; ring_nf
  rw [hcongr] at hsub
  have hc_ne : c ^ (a - 1) ≠ 0 := ne_of_gt (rpp hc _)
  have hinv : (c ^ (a - 1))⁻¹ * c⁻¹ = c ^ (-a) := by
    rw [← rpow_neg hc.le, ← Real.rpow_neg_one, ← rpa hc]; congr 1; ring
  calc ∫ s in Ioi (0 : ℝ), s ^ (a - 1) * Real.exp (-c * s)
      = (c ^ (a - 1))⁻¹ * (c ^ (a - 1) *
          ∫ s in Ioi (0 : ℝ), s ^ (a - 1) * Real.exp (-c * s)) := by
        rw [inv_mul_cancel_left₀ hc_ne]
    _ = (c ^ (a - 1))⁻¹ * (c⁻¹ * Γ a) := by rw [hsub]
    _ = c ^ (-a) * Γ a := by rw [← mul_assoc, hinv]
lemma p_35 {γ x : ℝ} (hγ : 0 < γ) (hx : x ≠ 0) :
    |x| ^ (-γ) =
      (Γ (γ / 2))⁻¹ *
        ∫ s in Ioi (0 : ℝ), s ^ (γ / 2 - 1) * Real.exp (-s * x ^ 2) := by
  have hx2 : 0 < x ^ 2 := sq_pos_of_ne_zero hx
  have h := p_34 (a := γ / 2) (c := x ^ 2) (by linarith) hx2
  have hpow : (x ^ 2) ^ (-(γ / 2)) = |x| ^ (-γ) := by
    rw [← sq_abs, ← Real.rpow_natCast, ← rpow_mul (aNN x)]
    congr 1; norm_num; ring
  have hcomm : ∫ s in Ioi (0 : ℝ), s ^ (γ / 2 - 1) * Real.exp (-s * x ^ 2) =
      ∫ s in Ioi (0 : ℝ), s ^ (γ / 2 - 1) * Real.exp (-(x ^ 2) * s) :=
    sICF measurableSet_Ioi fun s _ => by ring_nf
  rw [hcomm, h, hpow]
  have hG : Γ (γ / 2) ≠ 0 := ne_of_gt (Real.Gamma_pos_of_pos (by linarith))
  field_simp
lemma p_36 {a c : ℝ} (ha : 0 < a) (hc : 0 < c) :
    ∫ s in Ioi (0 : ℝ), s ^ (-a - 1) * Real.exp (-c / s) = c ^ (-a) * Γ a := by
  have himg : (fun s : ℝ => s⁻¹) '' Ioi (0 : ℝ) = Ioi (0 : ℝ) := by
    ext y; simp only [Set.mem_image, mem_Ioi]
    constructor
    · rintro ⟨s, hs, rfl⟩; exact inv_pos.mpr hs
    · intro hy; exact ⟨y⁻¹, inv_pos.mpr hy, inv_inv y⟩
  have hderiv : ∀ s ∈ Ioi (0 : ℝ),
      HasDerivWithinAt (fun t : ℝ => t⁻¹) (-(s ^ 2)⁻¹) (Ioi 0) s :=
    fun s hs => (hasDerivAt_inv (ne_of_gt hs)).hasDerivWithinAt
  have hinj : Set.InjOn (fun t : ℝ => t⁻¹) (Ioi (0 : ℝ)) :=
    fun _ _ _ _ h => inv_injective h
  have hchg := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hderiv hinj
    (fun t : ℝ => t ^ (-a - 1) * Real.exp (-c / t))
  rw [himg] at hchg
  rw [hchg, ← p_34 ha hc]
  refine sICF measurableSet_Ioi fun s hs => ?_
  rw [smul_eq_mul, abs_neg, abs_of_pos (inv_pos.mpr (sq_pos_of_pos hs)), div_inv_eq_mul,
    Real.inv_rpow hs.le, ← rpow_neg hs.le]
  have hpow : (s ^ 2)⁻¹ * s ^ (-(-a - 1)) = s ^ (a - 1) := by
    rw [← Real.rpow_natCast, ← rpow_neg hs.le, ← rpa hs]
    congr 1; norm_num; ring
  calc (s ^ 2)⁻¹ * (s ^ (-(-a - 1)) * Real.exp (-c * s))
      = ((s ^ 2)⁻¹ * s ^ (-(-a - 1))) * Real.exp (-c * s) := by ring
    _ = s ^ (a - 1) * Real.exp (-c * s) := by rw [hpow]
lemma p_37 {δ : ℝ} (hδ0 : 0 < δ) (hδ2 : δ < 2) :
    IntegrableOn (fun u : ℝ => u ^ (-1 - δ / 2) * (1 - Real.exp (-u))) (Ioi 0) volume := by
  have hmeas : AESM (fun u : ℝ => u ^ (-1 - δ / 2) * (1 - Real.exp (-u)))
      (volume.restrict (Ioi 0)) := by fun_prop
  have h1 : IntegrableOn (fun u : ℝ => u ^ (-1 - δ / 2) * (1 - Real.exp (-u)))
      (Ioc 0 1) volume := by
    have hdom : IntegrableOn (fun u : ℝ => u ^ (-δ / 2)) (Ioc 0 1) volume :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le zL1).mp
        (intervalIntegral.intervalIntegrable_rpow' (by linarith))
    refine hdom.mono' (hmeas.mono_set Set.Ioc_subset_Ioi_self) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    have hnn : 0 ≤ 1 - Real.exp (-u) := by
      linarith [Real.exp_le_one_iff.mpr (by linarith [hu.1] : -u ≤ 0)]
    rw [nON (mNN (rpn hu.1.le _) hnn)]
    have hle : 1 - Real.exp (-u) ≤ u := by linarith [Real.add_one_le_exp (-u)]
    have hpow : u ^ (-1 - δ / 2) * u = u ^ (-δ / 2) := by
      calc u ^ (-1 - δ / 2) * u = u ^ (-1 - δ / 2) * u ^ (1 : ℝ) := by rw [rpow_one]
        _ = u ^ ((-1 - δ / 2) + 1) := (rpa hu.1 _ _).symm
        _ = u ^ (-δ / 2) := by congr 1; ring
    calc u ^ (-1 - δ / 2) * (1 - Real.exp (-u))
        ≤ u ^ (-1 - δ / 2) * u := mlml hle (rpn hu.1.le _)
      _ = u ^ (-δ / 2) := hpow
  have h2 : IntegrableOn (fun u : ℝ => u ^ (-1 - δ / 2) * (1 - Real.exp (-u)))
      (Ioi 1) volume := by
    have hdom : IntegrableOn (fun u : ℝ => u ^ (-1 - δ / 2)) (Ioi 1) volume :=
      integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one
    refine hdom.mono' (hmeas.mono_set (Set.Ioi_subset_Ioi zL1)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu0 : 0 < u := lt_trans zero_lt_one hu
    have hnn : 0 ≤ 1 - Real.exp (-u) := by
      linarith [Real.exp_le_one_iff.mpr (by linarith : -u ≤ 0)]
    rw [nON (mNN (rpn hu0.le _) hnn)]
    have hle1 : 1 - Real.exp (-u) ≤ 1 := by linarith [Real.exp_pos (-u)]
    nlinarith [rpn hu0.le (-1 - δ / 2)]
  rw [← Set.Ioc_union_Ioi_eq_Ioi zL1]
  exact h1.union h2
lemma p_38 {δ : ℝ} (hδ0 : 0 < δ) (hδ2 : δ < 2) :
    ∫ u in Ioi (0 : ℝ), u ^ (-1 - δ / 2) * (1 - Real.exp (-u)) =
      (2 / δ) * Γ (1 - δ / 2) := by
  have hint := p_37 hδ0 hδ2
  have hnn : ∀ u ∈ Ioi (0 : ℝ), 0 ≤ u ^ (-1 - δ / 2) * (1 - Real.exp (-u)) := by
    intro u hu
    have : Real.exp (-u) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [hu.out])
    exact mNN (rpn (le_of_lt hu) _) (by linarith)
  have hgam_int : IntegrableOn (fun r : ℝ => (2 / δ) * (r ^ (-δ / 2) * Real.exp (-r)))
      (Ioi 0) volume := by
    have h1 : IntegrableOn (fun r : ℝ => r ^ (-δ / 2) * Real.exp (-r)) (Ioc 0 1) volume := by
      have hdom : IntegrableOn (fun r : ℝ => r ^ (-δ / 2)) (Ioc 0 1) volume :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le zL1).mp
          (intervalIntegral.intervalIntegrable_rpow' (by linarith))
      refine hdom.mono' (by fun_prop) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
      rw [nON (mNN (rpn hr.1.le _) (Real.exp_pos _).le)]
      nlinarith [Real.exp_le_one_iff.mpr (by linarith [hr.1] : -r ≤ 0),
        rpn hr.1.le (-δ / 2)]
    have h2 : IntegrableOn (fun r : ℝ => r ^ (-δ / 2) * Real.exp (-r)) (Ioi 1) volume := by
      have hdom : IntegrableOn (fun r : ℝ => Real.exp (-r)) (Ioi 1) volume :=
        (integrableOn_exp_neg_Ioi (0 : ℝ)).mono_set (Set.Ioi_subset_Ioi zL1)
      refine hdom.mono' (by fun_prop) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
      have hr0 : 0 < r := lt_trans zero_lt_one hr
      rw [nON (mNN (rpn hr0.le _) (Real.exp_pos _).le)]
      have hrp : r ^ (-δ / 2) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hr.le (by linarith)
      nlinarith [Real.exp_pos (-r)]
    rw [← Set.Ioc_union_Ioi_eq_Ioi zL1]
    exact (h1.union h2).const_mul (2 / δ)
  have hgam_eq : ∫ r in Ioi (0 : ℝ), (2 / δ) * (r ^ (-δ / 2) * Real.exp (-r)) =
      (2 / δ) * Γ (1 - δ / 2) := by
    rw [icm, Real.Gamma_eq_integral (by linarith)]
    congr 1
    refine sICF measurableSet_Ioi fun r _ => ?_
    rw [mul_comm]; congr 1; ring_nf
  rw [← hgam_eq]
  have hlhs_nn : 0 ≤ ∫ u in Ioi (0 : ℝ), u ^ (-1 - δ / 2) * (1 - Real.exp (-u)) :=
    sINN measurableSet_Ioi hnn
  have hrhs_nn : 0 ≤ ∫ r in Ioi (0 : ℝ), (2 / δ) * (r ^ (-δ / 2) * Real.exp (-r)) :=
    sINN measurableSet_Ioi fun r hr => by have : 0 < r := hr; positivity
  apply (ENNReal.ofReal_eq_ofReal_iff hlhs_nn hrhs_nn).mp
  rw [ofReal_integral_eq_lintegral_ofReal hint (ae_restrict_of_forall_mem measurableSet_Ioi hnn),
    ofReal_integral_eq_lintegral_ofReal hgam_int
      (ae_restrict_of_forall_mem measurableSet_Ioi fun r hr => by have : 0 < r := hr; positivity)]
  have h1sub : ∀ u ∈ Ioi (0 : ℝ),
      eOR (u ^ (-1 - δ / 2) * (1 - Real.exp (-u))) =
      ∫⁻ r in Ioi (0 : ℝ),
        if r < u then eOR (u ^ (-1 - δ / 2) * Real.exp (-r)) else 0 := by
    intro u hu
    have hu0 : 0 < u := hu
    have hftc : 1 - Real.exp (-u) = ∫ r in Ioo 0 u, Real.exp (-r) := by
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hu0.le]
      have hd : ∀ r ∈ uIcc (0 : ℝ) u,
          HasDerivAt (fun x : ℝ => -Real.exp (-x)) (Real.exp (-r)) r := by
        intro r _
        have h := ((hasDerivAt_neg r).exp).neg
        simpa [Pi.neg_def] using h
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        (Continuous.intervalIntegrable (by fun_prop) 0 u)]
      simp; ring
    have hint_r : IntegrableOn (fun r : ℝ => u ^ (-1 - δ / 2) * Real.exp (-r))
        (Ioo 0 u) volume :=
      (Continuous.integrableOn_Icc (by fun_prop)).mono_set Set.Ioo_subset_Icc_self
    calc eOR (u ^ (-1 - δ / 2) * (1 - Real.exp (-u)))
        = eOR (∫ r in Ioo 0 u, u ^ (-1 - δ / 2) * Real.exp (-r)) := by
          rw [icm, ← hftc]
      _ = ∫⁻ r in Ioo 0 u, eOR (u ^ (-1 - δ / 2) * Real.exp (-r)) :=
          ofReal_integral_eq_lintegral_ofReal hint_r
            (ae_restrict_of_forall_mem mIoo fun _ _ =>
              mNN (rpn hu0.le _) (Real.exp_pos _).le)
      _ = ∫⁻ r in Ioi (0 : ℝ),
            if r < u then eOR (u ^ (-1 - δ / 2) * Real.exp (-r)) else 0 := by
          rw [← lintegral_indicator mIoo, ← lintegral_indicator measurableSet_Ioi]
          refine lintegral_congr fun r => ?_
          by_cases hr0 : 0 < r
          · by_cases hru : r < u
            · rw [iom (show r ∈ Ioo 0 u from ⟨hr0, hru⟩),
                iom (show r ∈ Ioi (0 : ℝ) from hr0), if_pos hru]
            · rw [ion (show r ∉ Ioo 0 u from fun h => hru h.2),
                iom (show r ∈ Ioi (0 : ℝ) from hr0), if_neg hru]
          · rw [ion (show r ∉ Ioo 0 u from fun h => hr0 h.1),
              ion (show r ∉ Ioi (0 : ℝ) from hr0)]
  rw [setLIntegral_congr_fun measurableSet_Ioi h1sub]
  rw [lintegral_lintegral_swap (by
    have hm1 : MeasurableSet {p : ℝ × ℝ | p.2 < p.1} :=
      measurableSet_lt ms mf
    exact (Measurable.ite hm1 (by measurability) mc).aemeasurable)]
  refine setLIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
  have hr0 : 0 < r := hr
  have hswap : ∫⁻ u in Ioi (0 : ℝ),
      (if r < u then eOR (u ^ (-1 - δ / 2) * Real.exp (-r)) else 0) =
      ∫⁻ u in Ioi r, eOR (u ^ (-1 - δ / 2) * Real.exp (-r)) := by
    rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioi]
    refine lintegral_congr fun u => ?_
    by_cases hru : r < u
    · rw [iom (show u ∈ Ioi (0 : ℝ) from lt_trans hr0 hru), if_pos hru,
        iom (show u ∈ Ioi r from hru)]
    · by_cases hu0 : 0 < u
      · rw [iom (show u ∈ Ioi (0 : ℝ) from hu0), if_neg hru,
          ion (show u ∉ Ioi r from hru)]
      · rw [ion (show u ∉ Ioi (0 : ℝ) from hu0),
          ion (show u ∉ Ioi r from hru)]
  rw [hswap]
  have hint_u : IntegrableOn (fun u : ℝ => u ^ (-1 - δ / 2) * Real.exp (-r))
      (Ioi r) volume :=
    (integrableOn_Ioi_rpow_of_lt (by linarith) hr0).mul_const _
  rw [← ofReal_integral_eq_lintegral_ofReal hint_u
    (ae_restrict_of_forall_mem measurableSet_Ioi fun u hu =>
      mNN (rpn (lt_trans hr0 hu).le _) (Real.exp_pos _).le)]
  congr 1
  rw [integral_mul_const, integral_Ioi_rpow_of_lt (by linarith) hr0]
  have h1 : -1 - δ / 2 + 1 = -δ / 2 := by ring
  rw [h1]
  field_simp
lemma p_39 {δ x : ℝ} (hδ0 : 0 < δ) (hδ2 : δ < 2) :
    |x| ^ δ =
      (δ / (2 * Γ (1 - δ / 2))) *
        ∫ s in Ioi (0 : ℝ), s ^ (-1 - δ / 2) * (1 - Real.exp (-s * x ^ 2)) := by
  by_cases hx : x = 0
  · subst hx
    simp [zero_rpow hδ0.ne']
  · have hx2 : 0 < x ^ 2 := sq_pos_of_ne_zero hx
    have hsub := integral_comp_mul_right_Ioi
      (fun u : ℝ => u ^ (-1 - δ / 2) * (1 - Real.exp (-u))) 0 hx2
    rw [zM, smul_eq_mul, p_38 hδ0 hδ2] at hsub
    have hcongr : ∫ s in Ioi (0 : ℝ),
        (s * x ^ 2) ^ (-1 - δ / 2) * (1 - Real.exp (-(s * x ^ 2))) =
        (x ^ 2) ^ (-1 - δ / 2) *
          ∫ s in Ioi (0 : ℝ), s ^ (-1 - δ / 2) * (1 - Real.exp (-s * x ^ 2)) := by
      rw [← icm]
      refine sICF measurableSet_Ioi fun s hs => ?_
      rw [Real.mul_rpow hs.le hx2.le]; ring_nf
    rw [hcongr] at hsub
    have hpow_ne : (x ^ 2) ^ (-1 - δ / 2) ≠ 0 := ne_of_gt (rpp hx2 _)
    have hpow_eq : ((x ^ 2) ^ (-1 - δ / 2))⁻¹ * (x ^ 2)⁻¹ = |x| ^ δ := by
      rw [← rpow_neg hx2.le, ← Real.rpow_neg_one, ← rpa hx2,
        ← sq_abs, ← Real.rpow_natCast, ← rpow_mul (aNN x)]
      congr 1; norm_num; ring
    have hInt : ∫ s in Ioi (0 : ℝ), s ^ (-1 - δ / 2) * (1 - Real.exp (-s * x ^ 2)) =
        |x| ^ δ * ((2 / δ) * Γ (1 - δ / 2)) := by
      calc ∫ s in Ioi (0 : ℝ), s ^ (-1 - δ / 2) * (1 - Real.exp (-s * x ^ 2))
          = ((x ^ 2) ^ (-1 - δ / 2))⁻¹ * ((x ^ 2) ^ (-1 - δ / 2) *
              ∫ s in Ioi (0 : ℝ), s ^ (-1 - δ / 2) * (1 - Real.exp (-s * x ^ 2))) := by
            rw [inv_mul_cancel_left₀ hpow_ne]
        _ = ((x ^ 2) ^ (-1 - δ / 2))⁻¹ * ((x ^ 2)⁻¹ * ((2 / δ) * Γ (1 - δ / 2))) := by
            rw [hsub]
        _ = |x| ^ δ * ((2 / δ) * Γ (1 - δ / 2)) := by rw [← mul_assoc, hpow_eq]
    rw [hInt]
    have hG : Γ (1 - δ / 2) ≠ 0 := ne_of_gt (Real.Gamma_pos_of_pos (by linarith))
    have hfrac : Γ (1 - δ / 2) / (2 * Γ (1 - δ / 2)) = 1 / 2 := by
      rw [mul_comm 2, div_mul_eq_div_div, div_self hG]
    have h1 : (δ / (2 * Γ (1 - δ / 2))) * (|x| ^ δ * ((2 / δ) * Γ (1 - δ / 2))) =
        |x| ^ δ * ((δ * (2 / δ)) * (Γ (1 - δ / 2) / (2 * Γ (1 - δ / 2)))) := by
      ring
    rw [h1, mul_div_cancel₀ _ hδ0.ne', hfrac]
    ring
lemma p_40 {s : ℝ} (hs : 0 < s) {ψ : ℝ → ℂ} (hψ : Integrable ψ volume) :
    ∫ x : ℝ, ((Real.exp (-s * x ^ 2) : ℝ) : ℂ) *
        (∫ w : ℝ, cE (-cI * (x : ℂ) * (w : ℂ)) * ψ w) =
      ∫ w : ℝ, ((Real.sqrt (π / s) * Real.exp (-(w ^ 2) / (4 * s)) : ℝ) : ℂ) * ψ w := by
  have hint_prod : Integrable (fun p : ℝ × ℝ =>
      ((Real.exp (-s * p.1 ^ 2) : ℝ) : ℂ) *
        (cE (-cI * (p.1 : ℂ) * (p.2 : ℂ)) * ψ p.2)) (volume.prod volume) := by
    have h1 : Integrable (fun x : ℝ => Real.exp (-s * x ^ 2)) volume :=
      integrable_exp_neg_mul_sq hs
    have hdom : Integrable (fun p : ℝ × ℝ => Real.exp (-s * p.1 ^ 2) * ‖ψ p.2‖)
        (volume.prod volume) := h1.mul_prod hψ.norm
    refine hdom.mono' ?_ (eo fun ⟨x, w⟩ => ?_)
    · have hm1 : AESM (fun p : ℝ × ℝ =>
          ((Real.exp (-s * p.1 ^ 2) : ℝ) : ℂ)) (volume.prod volume) := by fun_prop
      have hm2 : AESM (fun p : ℝ × ℝ =>
          cE (-cI * (p.1 : ℂ) * (p.2 : ℂ))) (volume.prod volume) := by fun_prop
      have hm3 : AESM (fun p : ℝ × ℝ => ψ p.2) (volume.prod volume) :=
        hψ.aestronglyMeasurable.comp_snd
      exact hm1.mul (hm2.mul hm3)
    · rw [nM, nM, cnr, nON (Real.exp_pos _).le]
      have hne : ‖cE (-cI * (x : ℂ) * (w : ℂ))‖ = 1 := by
        have : -cI * (x : ℂ) * (w : ℂ) = ((-(x * w) : ℝ) : ℂ) * cI := by
          push_cast; ring
        rw [this, Complex.norm_exp_ofReal_mul_I]
      rw [hne, one_mul]
  have h1 : ∫ x : ℝ, ((Real.exp (-s * x ^ 2) : ℝ) : ℂ) *
        (∫ w : ℝ, cE (-cI * (x : ℂ) * (w : ℂ)) * ψ w) =
      ∫ x : ℝ, ∫ w : ℝ, ((Real.exp (-s * x ^ 2) : ℝ) : ℂ) *
        (cE (-cI * (x : ℂ) * (w : ℂ)) * ψ w) := by
    refine ica (eo fun x => ?_)
    dsimp only; rw [icm]
  rw [h1, iIS hint_prod]
  refine ica (eo fun w => ?_)
  dsimp only
  have h2 : ∫ x : ℝ, ((Real.exp (-s * x ^ 2) : ℝ) : ℂ) *
        (cE (-cI * (x : ℂ) * (w : ℂ)) * ψ w) =
      (∫ x : ℝ, cE (cI * (-(w : ℂ)) * (x : ℂ)) *
        cE (-(s : ℂ) * (x : ℂ) ^ 2)) * ψ w := by
    rw [← integral_mul_const]
    refine ica (eo fun x => ?_)
    dsimp only; rw [Complex.ofReal_exp]; push_cast; ring_nf
  rw [h2, fourierIntegral_gaussian (by simpa using hs) (-(w : ℂ))]
  congr 1
  rw [ofReal_mul, Complex.ofReal_exp, Real.sqrt_eq_rpow,
    Complex.ofReal_cpow (by positivity : (0 : ℝ) ≤ π / s)]
  push_cast; ring_nf
lemma p_41 {γ w : ℝ} (_hγ1 : -1 < γ) (hγ2 : γ < 1) (hw : w ≠ 0) :
    ∫ s in Ioi (0 : ℝ),
        s ^ (γ / 2 - 1) * (Real.sqrt (π / s) * Real.exp (-(w ^ 2) / (4 * s))) =
      Real.sqrt π * (2 : ℝ) ^ (1 - γ) * Γ ((1 - γ) / 2) * |w| ^ (γ - 1) := by
  have ha : 0 < (1 - γ) / 2 := by linarith
  have hc : 0 < w ^ 2 / 4 := by positivity
  have h := p_36 ha hc
  have hcongr : ∫ s in Ioi (0 : ℝ),
        s ^ (γ / 2 - 1) * (Real.sqrt (π / s) * Real.exp (-(w ^ 2) / (4 * s))) =
      Real.sqrt π *
        ∫ s in Ioi (0 : ℝ), s ^ (-((1 - γ) / 2) - 1) * Real.exp (-(w ^ 2 / 4) / s) := by
    rw [← icm]
    refine sICF measurableSet_Ioi fun s hs => ?_
    rw [Real.sqrt_div Real.pi_pos.le, Real.sqrt_eq_rpow s]
    have hspow : s ^ (γ / 2 - 1) * (s ^ (1 / 2 : ℝ))⁻¹ = s ^ (-((1 - γ) / 2) - 1) := by
      rw [← rpow_neg hs.le, ← rpa hs]; congr 1; ring
    have hexp : -(w ^ 2) / (4 * s) = -(w ^ 2 / 4) / s := by ring
    rw [hexp, ← hspow]; ring
  rw [hcongr, h]
  have hwpow : (w ^ 2 / 4) ^ (-((1 - γ) / 2)) = (2 : ℝ) ^ (1 - γ) * |w| ^ (γ - 1) := by
    have h4 : (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
    rw [Real.div_rpow (sq_nonneg w) (by norm_num), ← sq_abs, ← Real.rpow_natCast,
      ← rpow_mul (aNN w), h4, ← Real.rpow_natCast, ← rpow_mul (by norm_num),
      div_eq_mul_inv, ← rpow_neg (by norm_num)]
    norm_num
    have e1 : -(2 * ((1 - γ) / 2)) = γ - 1 := by ring
    have e2 : 2 * ((1 - γ) / 2) = 1 - γ := by ring
    rw [e1, e2, mul_comm]
  rw [hwpow]; ring
lemma p_42 {γ w : ℝ} (hγ1 : -1 < γ) (hγ2 : γ < 1) (hw : w ≠ 0) :
    IntegrableOn (fun s : ℝ =>
        s ^ (γ / 2 - 1) * (Real.sqrt (π / s) * Real.exp (-(w ^ 2) / (4 * s))))
      (Ioi 0) volume := by
  have hm : Measurable (fun s : ℝ =>
      s ^ (γ / 2 - 1) * (Real.sqrt (π / s) * Real.exp (-(w ^ 2) / (4 * s)))) := by
    measurability
  have h1 : IntegrableOn (fun s : ℝ =>
      s ^ (γ / 2 - 1) * (Real.sqrt (π / s) * Real.exp (-(w ^ 2) / (4 * s))))
      (Ioc 0 1) volume := by
    have hw2 : 0 < w ^ 2 / 4 := by positivity
    refine (iOC (hs := measure_Ioc_lt_top.ne)
      (C := Real.sqrt π * (2 / (w ^ 2 / 4) ^ 2))).mono' hm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    have hs0 : 0 < s := hs.1
    rw [nON (by positivity), Real.sqrt_div Real.pi_pos.le, Real.sqrt_eq_rpow s]
    have hexp_ge : (w ^ 2 / 4 / s) ^ 2 / 2 ≤ Real.exp (w ^ 2 / 4 / s) := by
      have hnn : 0 ≤ w ^ 2 / 4 / s := by positivity
      have := Real.sum_le_exp_of_nonneg hnn 3
      simp [Finset.sum_range_succ, Nat.factorial] at this; linarith
    have hexp_le : Real.exp (-(w ^ 2) / (4 * s)) ≤ (2 / (w ^ 2 / 4) ^ 2) * s ^ 2 := by
      have hinv : Real.exp (-(w ^ 2) / (4 * s)) = (Real.exp (w ^ 2 / 4 / s))⁻¹ := by
        rw [← Real.exp_neg]; congr 1; ring
      rw [hinv]
      refine (inv_anti₀ (by positivity : 0 < (w ^ 2 / 4 / s) ^ 2 / 2) hexp_ge).trans_eq ?_
      field_simp
    have hpow_le : s ^ (γ / 2 - 1) * (s ^ (1 / 2 : ℝ))⁻¹ * s ^ 2 ≤ 1 := by
      have hcombine : s ^ (γ / 2 - 1) * (s ^ (1 / 2 : ℝ))⁻¹ * s ^ 2 = s ^ ((γ + 1) / 2) := by
        rw [← rpow_neg hs0.le, ← Real.rpow_natCast, ← rpa hs0,
          ← rpa hs0]; congr 1; norm_num; ring
      rw [hcombine]
      exact Real.rpow_le_one hs0.le hs.2 (by linarith)
    calc s ^ (γ / 2 - 1) * (Real.sqrt π / s ^ (1 / 2 : ℝ) * Real.exp (-(w ^ 2) / (4 * s)))
        ≤ s ^ (γ / 2 - 1) * (Real.sqrt π / s ^ (1 / 2 : ℝ) *
            ((2 / (w ^ 2 / 4) ^ 2) * s ^ 2)) := by gcongr
      _ = Real.sqrt π * (2 / (w ^ 2 / 4) ^ 2) *
            (s ^ (γ / 2 - 1) * (s ^ (1 / 2 : ℝ))⁻¹ * s ^ 2) := by ring
      _ ≤ Real.sqrt π * (2 / (w ^ 2 / 4) ^ 2) * 1 := by gcongr
      _ = Real.sqrt π * (2 / (w ^ 2 / 4) ^ 2) := mul_one _
  have h2 : IntegrableOn (fun s : ℝ =>
      s ^ (γ / 2 - 1) * (Real.sqrt (π / s) * Real.exp (-(w ^ 2) / (4 * s))))
      (Ioi 1) volume := by
    have hdom := (integrableOn_Ioi_rpow_of_lt (a := γ / 2 - 3 / 2) (by linarith)
      zero_lt_one).const_mul (Real.sqrt π)
    refine hdom.mono' hm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have hs0 : 0 < s := lt_trans zero_lt_one hs
    rw [nON (by positivity), Real.sqrt_div Real.pi_pos.le, Real.sqrt_eq_rpow s]
    have hexp1 : Real.exp (-(w ^ 2) / (4 * s)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by nlinarith [sq_nonneg w])
        (by positivity))
    have hpow : s ^ (γ / 2 - 1) * (s ^ (1 / 2 : ℝ))⁻¹ = s ^ (γ / 2 - 3 / 2) := by
      rw [← rpow_neg hs0.le, ← rpa hs0]; congr 1; ring
    calc s ^ (γ / 2 - 1) * (Real.sqrt π / s ^ (1 / 2 : ℝ) * Real.exp (-(w ^ 2) / (4 * s)))
        ≤ s ^ (γ / 2 - 1) * (Real.sqrt π / s ^ (1 / 2 : ℝ) * 1) := by gcongr
      _ = Real.sqrt π * (s ^ (γ / 2 - 1) * (s ^ (1 / 2 : ℝ))⁻¹) := by ring
      _ = Real.sqrt π * s ^ (γ / 2 - 3 / 2) := by rw [hpow]
  rw [← Set.Ioc_union_Ioi_eq_Ioi zL1]; exact h1.union h2
lemma p_43 {ψ : ℝ → ℂ} (hψ : Integrable ψ volume)
    (hψ_cont : ContinuousAt ψ 0)
    (hψhat : Integrable (fun x : ℝ => ∫ w : ℝ, cE (-cI * (x : ℂ) * (w : ℂ)) * ψ w)
      volume) :
    ∫ x : ℝ, (∫ w : ℝ, cE (-cI * (x : ℂ) * (w : ℂ)) * ψ w) =
      ((2 * π : ℝ) : ℂ) * ψ 0 := by
  have hrel : ∀ x : ℝ, (∫ w : ℝ, cE (-cI * (x : ℂ) * (w : ℂ)) * ψ w) =
      (𝓕 ψ) (x / (2 * π)) := by
    intro x
    rw [Real.fourier_real_eq_integral_exp_smul]
    refine ica (eo fun w => ?_)
    dsimp only; rw [smul_eq_mul]; congr 2
    have hpi : (2 * π : ℝ) ≠ 0 := by positivity
    have harg : -2 * π * w * (x / (2 * π)) = -(x * w) := by field_simp
    rw [harg]; push_cast; ring
  have hF_int : Integrable (𝓕 ψ) volume := by
    have hmp := hψhat.comp_mul_left' (show (2 * π : ℝ) ≠ 0 by positivity)
    refine hmp.congr (eo fun u => ?_)
    dsimp only [Function.comp_apply]
    rw [hrel (2 * π * u), mul_div_cancel_left₀ u (by positivity)]
  have hinv := hψ.fourierInv_fourier_eq hF_int hψ_cont
  rw [Real.fourierInv_eq] at hinv
  simp only [inner_zero_right, AddChar.map_zero_eq_one, one_smul] at hinv
  have hsub : ∫ x : ℝ, (∫ w : ℝ, cE (-cI * (x : ℂ) * (w : ℂ)) * ψ w) =
      ∫ x : ℝ, (𝓕 ψ) ((2 * π)⁻¹ * x) := by
    refine ica (eo fun x => ?_)
    dsimp only; rw [hrel, div_eq_inv_mul]
  rw [hsub, Measure.integral_comp_mul_left (𝓕 ψ) (2 * π)⁻¹, inv_inv,
    abs_of_pos (by positivity : (0 : ℝ) < 2 * π), hinv, Complex.real_smul]
lemma p_44 {γ M : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) {ψ : ℝ → ℂ}
    (hψ : Integrable ψ volume) (hψM : ∀ w : ℝ, ‖ψ w‖ ≤ M)
    (hhat : Integrable (fun x : ℝ => |x| ^ (-γ) *
      ‖∫ w : ℝ, cE (-cI * (x : ℂ) * (w : ℂ)) * ψ w‖) volume) :
    ∫ x : ℝ, ((|x| ^ (-γ) : ℝ) : ℂ) *
        (∫ w : ℝ, cE (-cI * (x : ℂ) * (w : ℂ)) * ψ w) =
      (rieszConst γ : ℂ) * ∫ w : ℝ, ((|w| ^ (γ - 1) : ℝ) : ℂ) * ψ w := by
  set ψhat : ℝ → ℂ := fun x => ∫ w : ℝ, cE (-cI * (x : ℂ) * (w : ℂ)) * ψ w
  have hψhat_meas : AESM ψhat volume := by
    have hm : AESM (fun p : ℝ × ℝ =>
        cE (-cI * (p.1 : ℂ) * (p.2 : ℂ)) * ψ p.2) (volume.prod volume) :=
      (by fun_prop : AESM (fun p : ℝ × ℝ =>
        cE (-cI * (p.1 : ℂ) * (p.2 : ℂ))) _).mul hψ.aestronglyMeasurable.comp_snd
    exact hm.integral_prod_right'
  have hGpos : 0 < Γ (γ / 2) := Real.Gamma_pos_of_pos (by linarith)
  have hStep1 : ∫ x : ℝ, ((|x| ^ (-γ) : ℝ) : ℂ) * ψhat x =
      ((Γ (γ / 2))⁻¹ : ℂ) *
        ∫ s in Ioi (0 : ℝ), ((s ^ (γ / 2 - 1) : ℝ) : ℂ) *
          (∫ x : ℝ, ((Real.exp (-s * x ^ 2) : ℝ) : ℂ) * ψhat x) := by
    have hprod1 : Integrable (fun p : ℝ × ℝ =>
        ((p.2 ^ (γ / 2 - 1) * Real.exp (-p.2 * p.1 ^ 2) : ℝ) : ℂ) * ψhat p.1)
        (volume.prod (volume.restrict (Ioi (0 : ℝ)))) := by
      rw [iPI]
      · refine ⟨?_, ?_⟩
        · filter_upwards [p_32] with x hx
          have hx2 : 0 < x ^ 2 := sq_pos_of_ne_zero hx
          have hs_int : IntegrableOn (fun s : ℝ => s ^ (γ / 2 - 1) * Real.exp (-s * x ^ 2))
              (Ioi 0) volume := by
            have h1 : IntegrableOn (fun s : ℝ => s ^ (γ / 2 - 1) * Real.exp (-s * x ^ 2))
                (Ioc 0 1) volume := by
              refine ((intervalIntegrable_iff_integrableOn_Ioc_of_le zL1).mp
                (intervalIntegral.intervalIntegrable_rpow' (r := γ / 2 - 1) (by linarith))).mono'
                (Measurable.aestronglyMeasurable (by measurability)) ?_
              filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
              rw [nON (mNN (rpn hs.1.le _) (Real.exp_pos _).le)]
              nlinarith [Real.exp_le_one_iff.mpr (by nlinarith [hs.1] : -s * x ^ 2 ≤ 0),
                rpn hs.1.le (γ / 2 - 1)]
            have h2 : IntegrableOn (fun s : ℝ => s ^ (γ / 2 - 1) * Real.exp (-s * x ^ 2))
                (Ioi 1) volume := by
              refine ((integrableOn_Ioi_rpow_of_lt (a := -2) (by norm_num) zero_lt_one).const_mul
                (2 / (x ^ 2) ^ 2)).mono' (Measurable.aestronglyMeasurable (by measurability)) ?_
              filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
              have hs0 : 0 < s := lt_trans zero_lt_one hs
              rw [nON (mNN (rpn hs0.le _) (Real.exp_pos _).le)]
              have hs1 : s ^ (γ / 2 -
                1) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hs.le (by linarith)
              have hexp_ge : (x ^ 2 * s) ^ 2 / 2 ≤ Real.exp (x ^ 2 * s) := by
                have hnn : 0 ≤ x ^ 2 * s := by positivity
                have := Real.sum_le_exp_of_nonneg hnn 3
                simp [Finset.sum_range_succ, Nat.factorial] at this; linarith
              have hexp_le : Real.exp (-s * x ^ 2) ≤ 2 / (x ^ 2) ^ 2 * s ^ (-2 : ℝ) := by
                have hinv : Real.exp (-s * x ^ 2) = (Real.exp (x ^ 2 * s))⁻¹ := by
                  rw [← Real.exp_neg]; congr 1; ring
                rw [hinv, rpow_neg hs0.le, Real.rpow_two]
                refine (inv_anti₀ (by positivity : 0 < (x ^ 2 * s) ^ 2 / 2) hexp_ge).trans_eq ?_
                field_simp
              calc s ^ (γ / 2 - 1) * Real.exp (-s * x ^ 2)
                  ≤ 1 * Real.exp (-s * x ^ 2) := mlmr hs1 (Real.exp_pos _).le
                _ = Real.exp (-s * x ^ 2) := one_mul _
                _ ≤ 2 / (x ^ 2) ^ 2 * s ^ (-2 : ℝ) := hexp_le
            rw [← Set.Ioc_union_Ioi_eq_Ioi zL1]; exact h1.union h2
          exact (hs_int.ofReal).mul_const (ψhat x)
        · have hval : (fun x : ℝ => ∫ s in Ioi (0 : ℝ),
              ‖((s ^ (γ / 2 - 1) * Real.exp (-s * x ^ 2) : ℝ) : ℂ) * ψhat x‖) =ᵐ[volume]
              (fun x : ℝ => Γ (γ / 2) * (|x| ^ (-γ) * ‖ψhat x‖)) := by
            filter_upwards [p_32] with x hx
            have hcongr : ∫ s in Ioi (0 : ℝ),
                ‖((s ^ (γ / 2 - 1) * Real.exp (-s * x ^ 2) : ℝ) : ℂ) * ψhat x‖ =
                (∫ s in Ioi (0 : ℝ), s ^ (γ / 2 - 1) * Real.exp (-s * x ^ 2)) * ‖ψhat x‖ := by
              rw [← integral_mul_const]
              refine sICF measurableSet_Ioi fun s hs => ?_
              rw [nM, cnr,
                nON (mNN (rpn hs.le _) (Real.exp_pos _).le)]
            rw [hcongr, show ∫ s in Ioi (0 : ℝ), s ^ (γ / 2 - 1) * Real.exp (-s * x ^ 2) =
              Γ (γ / 2) * |x| ^ (-γ) by
                rw [p_35 hγ0 hx, mul_inv_cancel_left₀ hGpos.ne']]
            ring
          exact (hhat.const_mul (Γ (γ / 2))).congr hval.symm
      · exact ((Measurable.aestronglyMeasurable (by measurability)).mul hψhat_meas.comp_fst)
    have hlhs : ∫ x : ℝ, ((|x| ^ (-γ) : ℝ) : ℂ) * ψhat x =
        ((Γ (γ / 2))⁻¹ : ℂ) *
          ∫ x : ℝ, ∫ s in Ioi (0 : ℝ),
            ((s ^ (γ / 2 - 1) * Real.exp (-s * x ^ 2) : ℝ) : ℂ) * ψhat x := by
      rw [← icm]
      refine ica ?_
      filter_upwards [p_32] with x hx
      rw [p_35 hγ0 hx, ofReal_mul, Complex.ofReal_inv, mul_assoc]
      congr 1
      rw [integral_mul_const]
      exact congrArg (· * ψhat x)
        (integral_ofReal (f := fun s : ℝ => s ^ (γ / 2 - 1) * Real.exp (-s * x ^ 2))).symm
    rw [hlhs, iIS hprod1]
    congr 1
    refine sICF measurableSet_Ioi fun s _ => ?_
    rw [← icm]
    refine ica (eo fun x => ?_)
    dsimp only; push_cast; ring
  rw [hStep1]
  have hStep2 : ∫ s in Ioi (0 : ℝ), ((s ^ (γ / 2 - 1) : ℝ) : ℂ) *
        (∫ x : ℝ, ((Real.exp (-s * x ^ 2) : ℝ) : ℂ) * ψhat x) =
      ∫ s in Ioi (0 : ℝ), ∫ w : ℝ,
        ((s ^ (γ / 2 - 1) * (Real.sqrt (π / s) * Real.exp (-(w ^ 2) / (4 * s))) : ℝ) : ℂ) *
          ψ w := by
    refine sICF measurableSet_Ioi fun s hs => ?_
    rw [p_40 hs hψ, ← icm]
    refine ica (eo fun w => ?_)
    dsimp only; push_cast; ring
  rw [hStep2]
  have hprod2 : Integrable (fun p : ℝ × ℝ =>
      ((p.1 ^ (γ / 2 - 1) * (Real.sqrt (π / p.1) * Real.exp (-(p.2 ^ 2) / (4 * p.1))) : ℝ) : ℂ) *
        ψ p.2) ((volume.restrict (Ioi (0 : ℝ))).prod volume) := by
    rw [integrable_prod_iff']
    · refine ⟨?_, ?_⟩
      · filter_upwards [p_32] with w hw
        exact ((p_42 (by linarith) hγ1 hw).ofReal).mul_const (ψ w)
      · have hval : (fun w : ℝ => ∫ s in Ioi (0 : ℝ),
            ‖((s ^ (γ / 2 - 1) * (Real.sqrt (π / s) * Real.exp (-(w ^ 2) / (4 * s))) : ℝ) : ℂ) *
              ψ w‖) =ᵐ[volume]
            (fun w : ℝ => (Real.sqrt π * (2 : ℝ) ^ (1 - γ) * Γ ((1 - γ) / 2)) *
              (|w| ^ (γ - 1) * ‖ψ w‖)) := by
          filter_upwards [p_32] with w hw
          have hcongr : ∫ s in Ioi (0 : ℝ),
              ‖((s ^ (γ / 2 - 1) * (Real.sqrt (π / s) * Real.exp (-(w ^ 2) / (4 * s))) : ℝ) : ℂ) *
                ψ w‖ =
              (∫ s in Ioi (0 : ℝ),
                s ^ (γ / 2 - 1) * (Real.sqrt (π / s) * Real.exp (-(w ^ 2) / (4 * s)))) *
                ‖ψ w‖ := by
            rw [← integral_mul_const]
            refine sICF measurableSet_Ioi fun s hs => ?_
            have hs0 : 0 < s := hs
            rw [nM, cnr, nON (by positivity)]
          rw [hcongr, p_41 (by linarith) hγ1 hw]; ring
        have hint_w : Integrable (fun w : ℝ => |w| ^ (γ - 1) * ‖ψ w‖) volume := by
          have hm : AESM (fun w : ℝ => |w| ^ (γ - 1) * ‖ψ w‖) volume :=
            (Measurable.aestronglyMeasurable (by measurability)).mul hψ.norm.aestronglyMeasurable
          have h1 : IntegrableOn (fun w : ℝ => |w| ^ (γ - 1) * ‖ψ w‖) (Icc (-1) 1) volume := by
            refine ((p_10 (p := γ - 1) (by linarith) zL1).mul_const M).mono'
              hm.restrict ?_
            filter_upwards [ae_restrict_mem mIcc] with w _
            rw [nON (by positivity)]
            exact mlml (hψM w) (by positivity)
          have h2 : IntegrableOn (fun w : ℝ => |w| ^ (γ - 1) * ‖ψ w‖) (Icc (-1) 1)ᶜ volume := by
            refine hψ.norm.integrableOn.mono' hm.restrict ?_
            filter_upwards [ae_restrict_mem mIcc.compl] with w hw
            rw [nON (by positivity)]
            have hgt : 1 ≤ |w| := by
              rw [Set.mem_compl_iff, mem_Icc] at hw
              by_contra hlt; push Not at hlt; exact hw (abs_le.mp hlt.le)
            nlinarith [Real.rpow_le_one_of_one_le_of_nonpos hgt (by linarith : γ - 1 ≤ 0),
              nNN (ψ w)]
          rw [← integrableOn_univ, ← Set.union_compl_self (Icc (-1 : ℝ) 1)]
          exact h1.union h2
        exact (hint_w.const_mul _).congr hval.symm
    · exact ((Measurable.aestronglyMeasurable (by measurability)).mul
        hψ.aestronglyMeasurable.comp_snd)
  rw [iIS hprod2, ← icm, ← icm]
  refine ica ?_
  filter_upwards [p_32] with w hw
  have hof : (∫ s in Ioi (0 : ℝ),
      ((s ^ (γ / 2 - 1) * (Real.sqrt (π / s) * Real.exp (-(w ^ 2) / (4 * s))) : ℝ) : ℂ)) =
      ((∫ s in Ioi (0 : ℝ),
        s ^ (γ / 2 - 1) * (Real.sqrt (π / s) * Real.exp (-(w ^ 2) / (4 * s))) : ℝ) : ℂ) :=
    integral_ofReal
  rw [integral_mul_const, hof, p_41 (by linarith) hγ1 hw,
    p_5 (by linarith) hγ1 hγ0.ne']
  push_cast; ring
lemma p_45 {s : ℝ} (hs : 0 < s) :
    ∫ w : ℝ, Real.sqrt (π / s) * Real.exp (-(w ^ 2) / (4 * s)) = 2 * π := by
  rw [icm]
  have hrew : ∫ w : ℝ, Real.exp (-(w ^ 2) / (4 * s)) =
      ∫ w : ℝ, Real.exp (-(1 / (4 * s)) * w ^ 2) :=
    ica (eo fun w => by dsimp only; congr 1; ring)
  rw [hrew, integral_gaussian (1 / (4 * s))]
  have h1 : π / (1 / (4 * s)) = 4 * π * s := by field_simp
  rw [h1, ← Real.sqrt_mul (by positivity : 0 ≤ π / s)]
  have h2 : π / s * (4 * π * s) = (2 * π) ^ 2 := by field_simp; ring
  rw [h2, Real.sqrt_sq (by positivity)]
lemma p_46 {γ M L : ℝ} (hγ1 : -1 < γ) (hγ0 : γ < 0) {ψ : ℝ → ℂ}
    (hψ : Integrable ψ volume) (hψM : ∀ w : ℝ, ‖ψ w‖ ≤ M)
    (hψL : ∀ w : ℝ, ‖ψ w - ψ 0‖ ≤ L * |w|)
    (hψhat_int : Integrable (fun x : ℝ => ∫ w : ℝ, cE (-cI * (x : ℂ) * (w : ℂ)) * ψ w) volume)
    (hhat : Integrable (fun x : ℝ => |x| ^ (-γ) *
      ‖∫ w : ℝ, cE (-cI * (x : ℂ) * (w : ℂ)) * ψ w‖) volume) :
    ∫ x : ℝ, ((|x| ^ (-γ) : ℝ) : ℂ) *
        (∫ w : ℝ, cE (-cI * (x : ℂ) * (w : ℂ)) * ψ w) =
      (rieszConst γ : ℂ) * ∫ w : ℝ, ((|w| ^ (γ - 1) : ℝ) : ℂ) * (ψ w - ψ 0) := by
  set δ := -γ with hδdef
  have hδ0 : 0 < δ := by linarith
  have hδ1 : δ < 1 := by linarith
  have hδ2 : δ < 2 := by linarith
  have hGpos : 0 < Γ (1 - δ / 2) := Real.Gamma_pos_of_pos (by linarith)
  set ψhat : ℝ → ℂ := fun x => ∫ w : ℝ, cE (-cI * (x : ℂ) * (w : ℂ)) * ψ w
  have hψ_cont : ContinuousAt ψ 0 := by
    rw [Metric.continuousAt_iff]
    intro ε hε
    refine ⟨ε / (max L 1), by positivity, fun w hw => ?_⟩
    rw [Real.dist_eq, sub_zero] at hw
    rw [dist_eq_norm]
    calc ‖ψ w - ψ 0‖ ≤ L * |w| := hψL w
      _ ≤ max L 1 * |w| := mlmr (le_max_left _ _) (aNN w)
      _ < max L 1 * (ε / max L 1) := mul_lt_mul_of_pos_left hw (by positivity)
      _ = ε := mul_div_cancel₀ _ (by positivity)
  have hStep1 : ∫ x : ℝ, ((|x| ^ (-γ) : ℝ) : ℂ) * ψhat x =
      ((δ / (2 * Γ (1 - δ / 2)) : ℝ) : ℂ) *
        ∫ s in Ioi (0 : ℝ), ((s ^ (-1 - δ / 2) : ℝ) : ℂ) *
          (∫ x : ℝ, ((1 - Real.exp (-s * x ^ 2) : ℝ) : ℂ) * ψhat x) := by
    have hprod1 : Integrable (fun p : ℝ × ℝ =>
        ((p.2 ^ (-1 - δ / 2) * (1 - Real.exp (-p.2 * p.1 ^ 2)) : ℝ) : ℂ) * ψhat p.1)
        (volume.prod (volume.restrict (Ioi (0 : ℝ)))) := by
      rw [iPI]
      · refine ⟨?_, ?_⟩
        · filter_upwards [p_32] with x hx
          have hx2 : 0 < x ^ 2 := sq_pos_of_ne_zero hx
          have hs_int : IntegrableOn (fun s : ℝ => s ^ (-1 - δ / 2) * (1 - Real.exp (-s * x ^ 2)))
              (Ioi 0) volume := by
            have hsub := (p_37 hδ0 hδ2).integrable_indicator measurableSet_Ioi
            have hcomp := hsub.comp_mul_right' hx2.ne'
            have hdom : IntegrableOn (fun s : ℝ => (x ^ 2) ^ (-1 - δ / 2) *
                (s ^ (-1 - δ / 2) * (1 - Real.exp (-s * x ^ 2)))) (Ioi 0) volume := by
              rw [← iII measurableSet_Ioi]
              refine hcomp.congr (eo fun s => ?_)
              dsimp only [Function.comp_apply]
              by_cases hs : 0 < s
              · rw [iom (show s * x ^ 2 ∈ Ioi (0 : ℝ) from mul_pos hs hx2),
                  iom (show s ∈ Ioi (0 : ℝ) from hs),
                  Real.mul_rpow hs.le hx2.le]; ring_nf
              · rw [ion (show s * x ^ 2 ∉ Ioi (0 : ℝ) from fun h =>
                  hs (pos_of_mul_pos_left h hx2.le)),
                  ion (show s ∉ Ioi (0 : ℝ) from hs)]
            have hne : (x ^ 2) ^ (-1 - δ / 2) ≠ 0 := ne_of_gt (rpp hx2 _)
            refine (hdom.const_mul ((x ^ 2) ^ (-1 - δ / 2))⁻¹).congr (eo fun s => ?_)
            dsimp only; rw [inv_mul_cancel_left₀ hne]
          exact (hs_int.ofReal).mul_const (ψhat x)
        · have hval : (fun x : ℝ => ∫ s in Ioi (0 : ℝ),
              ‖((s ^ (-1 - δ / 2) * (1 - Real.exp (-s * x ^ 2)) : ℝ) : ℂ) * ψhat x‖) =ᵐ[volume]
              (fun x : ℝ => ((2 / δ) * Γ (1 - δ / 2)) * (|x| ^ (-γ) * ‖ψhat x‖)) := by
            filter_upwards with x
            have hcongr : ∫ s in Ioi (0 : ℝ),
                ‖((s ^ (-1 - δ / 2) * (1 - Real.exp (-s * x ^ 2)) : ℝ) : ℂ) * ψhat x‖ =
                (∫ s in Ioi (0 : ℝ), s ^ (-1 - δ / 2) * (1 - Real.exp (-s * x ^ 2))) *
                  ‖ψhat x‖ := by
              rw [← integral_mul_const]
              refine sICF measurableSet_Ioi fun s hs => ?_
              have hnn : 0 ≤ 1 - Real.exp (-s * x ^ 2) := by
                have hle0 : -s * x ^ 2 ≤ 0 := by nlinarith [hs.out, sq_nonneg x]
                linarith [Real.exp_le_one_iff.mpr hle0]
              rw [nM, cnr,
                nON (mNN (rpn hs.le _) hnn)]
            rw [hcongr, show ∫ s in Ioi (0 : ℝ), s ^ (-1 - δ / 2) * (1 - Real.exp (-s * x ^ 2)) =
              ((2 / δ) * Γ (1 - δ / 2)) * |x| ^ (-γ) by
                have := p_39 (x := x) hδ0 hδ2
                have hGne : Γ (1 - δ / 2) ≠ 0 := hGpos.ne'
                rw [← hδdef, this]
                have hfrac : Γ (1 - δ / 2) / (2 * Γ (1 - δ / 2)) = 1 / 2 := by
                  rw [mul_comm 2, div_mul_eq_div_div, div_self hGne]
                calc ∫ s in Ioi (0 : ℝ), s ^ (-1 - δ / 2) * (1 - Real.exp (-s * x ^ 2))
                    = ((2 / δ * δ) * (Γ (1 - δ / 2) / (2 * Γ (1 - δ / 2)))) *
                        ∫ s in Ioi (0 : ℝ), s ^ (-1 - δ / 2) * (1 - Real.exp (-s * x ^ 2)) := by
                      rw [div_mul_cancel₀ _ hδ0.ne', hfrac]; ring
                  _ = (2 / δ) * Γ (1 - δ / 2) *
                        (δ / (2 * Γ (1 - δ / 2)) *
                          ∫ s in Ioi (0 : ℝ), s ^ (-1 - δ / 2) * (1 - Real.exp (-s * x ^ 2))) := by
                      ring]
            ring
          exact (hhat.const_mul _).congr hval.symm
      · exact ((Measurable.aestronglyMeasurable (by measurability)).mul
          hψhat_int.aestronglyMeasurable.comp_fst)
    have hlhs : ∫ x : ℝ, ((|x| ^ (-γ) : ℝ) : ℂ) * ψhat x =
        ((δ / (2 * Γ (1 - δ / 2)) : ℝ) : ℂ) *
          ∫ x : ℝ, ∫ s in Ioi (0 : ℝ),
            ((s ^ (-1 - δ / 2) * (1 - Real.exp (-s * x ^ 2)) : ℝ) : ℂ) * ψhat x := by
      rw [← icm]
      refine ica (eo fun x => ?_)
      dsimp only
      rw [show -γ = δ from rfl, p_39 hδ0 hδ2, ofReal_mul, mul_assoc]
      congr 1
      rw [integral_mul_const]
      exact congrArg (· * ψhat x)
        (integral_ofReal (f := fun s : ℝ => s ^ (-1 - δ / 2) * (1 - Real.exp (-s * x ^ 2)))).symm
    rw [hlhs, iIS hprod1]
    congr 1
    refine sICF measurableSet_Ioi fun s _ => ?_
    rw [← icm]
    refine ica (eo fun x => ?_)
    dsimp only; push_cast; ring
  rw [hStep1]
  have hStep2 : ∫ s in Ioi (0 : ℝ), ((s ^ (-1 - δ / 2) : ℝ) : ℂ) *
        (∫ x : ℝ, ((1 - Real.exp (-s * x ^ 2) : ℝ) : ℂ) * ψhat x) =
      ∫ s in Ioi (0 : ℝ), ∫ w : ℝ,
        ((s ^ (γ / 2 - 1) * (Real.sqrt (π / s) * Real.exp (-(w ^ 2) / (4 * s))) : ℝ) : ℂ) *
          (ψ 0 - ψ w) := by
    refine sICF measurableSet_Ioi fun s hs => ?_
    have hs0 : 0 < s := hs
    have hexp_int : Integrable (fun x : ℝ =>
      ((Real.exp (-s * x ^ 2) : ℝ) : ℂ) * ψhat x) volume := by
      refine hψhat_int.norm.mono' ((by fun_prop : AESM (fun x : ℝ =>
        ((Real.exp (-s * x ^ 2) : ℝ) : ℂ)) _).mul hψhat_int.aestronglyMeasurable)
        (eo fun x => ?_)
      rw [nM, cnr, nON (Real.exp_pos _).le]
      nlinarith [Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg x] : -s * x ^ 2 ≤ 0),
        nNN (ψhat x)]
    have hdiff_x : ∫ x : ℝ, ((1 - Real.exp (-s * x ^ 2) : ℝ) : ℂ) * ψhat x =
        ((2 * π : ℝ) : ℂ) * ψ 0 -
          ∫ w : ℝ, ((Real.sqrt (π / s) * Real.exp (-(w ^ 2) / (4 * s)) : ℝ) : ℂ) * ψ w := by
      have hsub : (fun x : ℝ => ((1 - Real.exp (-s * x ^ 2) : ℝ) : ℂ) * ψhat x) =
          (fun x : ℝ => ψhat x - ((Real.exp (-s * x ^ 2) : ℝ) : ℂ) * ψhat x) := by
        ext x; push_cast; ring
      rw [hsub, integral_sub hψhat_int hexp_int,
        p_43 hψ hψ_cont hψhat_int, p_40 hs0 hψ]
    have hg_int : Integrable (fun w : ℝ =>
        Real.sqrt (π / s) * Real.exp (-(w ^ 2) / (4 * s))) volume := by
      have h1 : Integrable (fun w : ℝ => Real.exp (-(1 / (4 * s)) * w ^ 2)) volume :=
        integrable_exp_neg_mul_sq (by positivity)
      exact (h1.congr (eo fun w => by dsimp only; congr 1; ring)).const_mul _
    have hg_psi : Integrable (fun w : ℝ =>
        ((Real.sqrt (π / s) * Real.exp (-(w ^ 2) / (4 * s)) : ℝ) : ℂ) * ψ w) volume := by
      refine (hψ.norm.const_mul (Real.sqrt (π / s))).mono'
        ((by fun_prop : AESM (fun w : ℝ =>
          ((Real.sqrt (π / s) * Real.exp (-(w ^ 2) / (4 * s)) : ℝ) : ℂ)) _).mul
          hψ.aestronglyMeasurable) (eo fun w => ?_)
      rw [nM, cnr, nON (by positivity)]
      have hexp1 : Real.exp (-(w ^ 2) / (4 * s)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by nlinarith [sq_nonneg w])
          (by positivity))
      have hmul1 : Real.sqrt (π / s) * Real.exp (-(w ^ 2) / (4 * s)) ≤
          Real.sqrt (π / s) := by
        nlinarith [Real.sqrt_nonneg (π / s)]
      exact mlmr hmul1 (nNN (ψ w))
    have hdiff_w : ((2 * π : ℝ) : ℂ) * ψ 0 -
          ∫ w : ℝ, ((Real.sqrt (π / s) * Real.exp (-(w ^ 2) / (4 * s)) : ℝ) : ℂ) * ψ w =
        ∫ w : ℝ, ((Real.sqrt (π / s) * Real.exp (-(w ^ 2) / (4 * s)) : ℝ) : ℂ) *
          (ψ 0 - ψ w) := by
      have hof : (∫ w : ℝ, ((Real.sqrt (π / s) * Real.exp (-(w ^ 2) / (4 * s)) : ℝ) : ℂ)) =
          ((∫ w : ℝ, Real.sqrt (π / s) * Real.exp (-(w ^ 2) / (4 * s)) : ℝ) : ℂ) :=
        integral_ofReal
      have hg_c0 : Integrable (fun w : ℝ =>
          ((Real.sqrt (π / s) * Real.exp (-(w ^ 2) / (4 * s)) : ℝ) : ℂ) * ψ 0) volume :=
        (oCLM.integrable_comp hg_int).mul_const (ψ 0)
      rw [← p_45 hs0, ← hof, ← integral_mul_const, ← integral_sub hg_c0 hg_psi]
      refine ica (eo fun w => ?_)
      dsimp only; ring
    rw [hdiff_x, hdiff_w, ← icm]
    refine ica (eo fun w => ?_)
    dsimp only
    rw [show -1 - δ / 2 = γ / 2 - 1 by rw [hδdef]; ring]
    push_cast; ring
  rw [hStep2]
  have hprod2 : Integrable (fun p : ℝ × ℝ =>
      ((p.1 ^ (γ / 2 - 1) * (Real.sqrt (π / p.1) * Real.exp (-(p.2 ^ 2) / (4 * p.1))) : ℝ) : ℂ) *
        (ψ 0 - ψ p.2)) ((volume.restrict (Ioi (0 : ℝ))).prod volume) := by
    rw [integrable_prod_iff']
    · refine ⟨?_, ?_⟩
      · filter_upwards [p_32] with w hw
        exact ((p_42 hγ1 (by linarith) hw).ofReal).mul_const (ψ 0 - ψ w)
      · have hval : (fun w : ℝ => ∫ s in Ioi (0 : ℝ),
            ‖((s ^ (γ / 2 - 1) * (Real.sqrt (π / s) * Real.exp (-(w ^ 2) / (4 * s))) : ℝ) : ℂ) *
              (ψ 0 - ψ w)‖) =ᵐ[volume]
            (fun w : ℝ => (Real.sqrt π * (2 : ℝ) ^ (1 - γ) * Γ ((1 - γ) / 2)) *
              (|w| ^ (γ - 1) * ‖ψ 0 - ψ w‖)) := by
          filter_upwards [p_32] with w hw
          have hcongr : ∫ s in Ioi (0 : ℝ),
              ‖((s ^ (γ / 2 - 1) * (Real.sqrt (π / s) * Real.exp (-(w ^ 2) / (4 * s))) : ℝ) : ℂ) *
                (ψ 0 - ψ w)‖ =
              (∫ s in Ioi (0 : ℝ),
                s ^ (γ / 2 - 1) * (Real.sqrt (π / s) * Real.exp (-(w ^ 2) / (4 * s)))) *
                ‖ψ 0 - ψ w‖ := by
            rw [← integral_mul_const]
            refine sICF measurableSet_Ioi fun s hs => ?_
            have hs0 : 0 < s := hs
            rw [nM, cnr, nON (by positivity)]
          rw [hcongr, p_41 hγ1 (by linarith) hw]; ring
        have hint_w : Integrable (fun w : ℝ => |w| ^ (γ - 1) * ‖ψ 0 - ψ w‖) volume := by
          have hm : AESM (fun w : ℝ => |w| ^ (γ - 1) * ‖ψ 0 - ψ w‖) volume :=
            (Measurable.aestronglyMeasurable (by measurability)).mul
              (aestronglyMeasurable_const.sub hψ.aestronglyMeasurable).norm
          have h1 : IntegrableOn (fun w : ℝ => |w| ^ (γ - 1) * ‖ψ 0 - ψ w‖)
              (Icc (-1) 1) volume := by
            refine ((p_10 (p := γ) hγ1 zL1).const_mul (max L 0)).mono'
              hm.restrict ?_
            filter_upwards [ae_restrict_mem mIcc, ae_restrict_of_ae p_32] with w _ hw
            rw [nON (by positivity), norm_sub_rev]
            have hpow : |w| ^ (γ - 1) * |w| = |w| ^ γ := by
              calc |w| ^ (γ - 1) * |w| = |w| ^ (γ - 1) * |w| ^ (1 : ℝ) := by rw [rpow_one]
                _ = |w| ^ ((γ - 1) + 1) := (rpa (abs_pos.mpr hw) _ _).symm
                _ = |w| ^ γ := by congr 1; ring
            calc |w| ^ (γ - 1) * ‖ψ w - ψ 0‖
                ≤ |w| ^ (γ - 1) * (L * |w|) := mlml (hψL w) (by positivity)
              _ ≤ |w| ^ (γ - 1) * (max L 0 * |w|) := by
                  gcongr; exact le_max_left _ _
              _ = max L 0 * (|w| ^ (γ - 1) * |w|) := by ring
              _ = max L 0 * |w| ^ γ := by rw [hpow]
          have h2 : IntegrableOn (fun w : ℝ => |w| ^ (γ - 1) * ‖ψ 0 - ψ w‖)
              (Icc (-1) 1)ᶜ volume := by
            refine ((p_33 (p := γ - 1) (by linarith)).mul_const
              (2 * max M 0)).mono' hm.restrict ?_
            filter_upwards [ae_restrict_mem mIcc.compl] with w _
            rw [nON (by positivity)]
            have hsub : ‖ψ 0 - ψ w‖ ≤ 2 * max M 0 := by
              calc ‖ψ 0 - ψ w‖ ≤ ‖ψ 0‖ + ‖ψ w‖ := norm_sub_le _ _
                _ ≤ M + M := add_le_add (hψM 0) (hψM w)
                _ ≤ max M 0 + max M 0 := add_le_add (le_max_left _ _) (le_max_left _ _)
                _ = 2 * max M 0 := by ring
            exact mlml hsub (by positivity)
          rw [← integrableOn_univ, ← Set.union_compl_self (Icc (-1 : ℝ) 1)]
          exact h1.union h2
        exact (hint_w.const_mul _).congr hval.symm
    · exact (Measurable.aestronglyMeasurable (by measurability)).mul
        (aestronglyMeasurable_const.sub hψ.aestronglyMeasurable.comp_snd)
  rw [iIS hprod2, ← icm, ← icm]
  refine ica ?_
  filter_upwards [p_32] with w hw
  have hof : (∫ s in Ioi (0 : ℝ),
      ((s ^ (γ / 2 - 1) * (Real.sqrt (π / s) * Real.exp (-(w ^ 2) / (4 * s))) : ℝ) : ℂ)) =
      ((∫ s in Ioi (0 : ℝ),
        s ^ (γ / 2 - 1) * (Real.sqrt (π / s) * Real.exp (-(w ^ 2) / (4 * s))) : ℝ) : ℂ) :=
    integral_ofReal
  rw [integral_mul_const, hof, p_41 hγ1 (by linarith) hw,
    p_5 hγ1 (by linarith) hγ0.ne]
  have hGrel : Γ (1 - δ / 2) = (γ / 2) * Γ (γ / 2) := by
    have := Real.Gamma_add_one (s := γ / 2) (by linarith)
    rw [show γ / 2 + 1 = 1 - δ / 2 by rw [hδdef]; ring] at this
    exact this
  have hGne : Γ (1 - δ / 2) ≠ 0 := hGpos.ne'
  have hG0ne : Γ (γ / 2) ≠ 0 := by
    intro hz; rw [hz, mZ] at hGrel; exact hGne hGrel
  have hcoef : (δ / (2 * Γ (1 - δ / 2))) *
      (Real.sqrt π * (2 : ℝ) ^ (1 - γ) * Γ ((1 - γ) / 2)) =
      -(Real.sqrt π * (2 : ℝ) ^ (1 - γ) * Γ ((1 - γ) / 2) / Γ (γ / 2)) := by
    rw [hGrel, hδdef]
    field_simp [hG0ne, hγ0.ne]
  have hsub : ψ 0 - ψ w = -(ψ w - ψ 0) := by ring
  rw [hsub]
  calc ((δ / (2 * Γ (1 - δ / 2)) : ℝ) : ℂ) *
        (((Real.sqrt π * (2 : ℝ) ^ (1 - γ) * Γ ((1 - γ) / 2) * |w| ^ (γ - 1) : ℝ) : ℂ) *
          -(ψ w - ψ 0))
      = -((((δ / (2 * Γ (1 - δ / 2))) *
            (Real.sqrt π * (2 : ℝ) ^ (1 - γ) * Γ ((1 - γ) / 2)) : ℝ) : ℂ)) *
          (((|w| ^ (γ - 1) : ℝ) : ℂ) * (ψ w - ψ 0)) := by push_cast; ring
    _ = ((Real.sqrt π * (2 : ℝ) ^ (1 - γ) * Γ ((1 - γ) / 2) / Γ (γ / 2) : ℝ) : ℂ) *
          (((|w| ^ (γ - 1) : ℝ) : ℂ) * (ψ w - ψ 0)) := by rw [hcoef]; push_cast; ring
noncomputable def p_47 (φ : E2 → ℝ) (w1 w2 : ℝ) : ℂ :=
  (φ (p_1.symm (w1, w2)) : ℂ)
noncomputable def p_48 (φ : E2 → ℝ) (x1 x2 : ℝ) : ℂ :=
  ∫ w1 : ℝ, ∫ w2 : ℝ,
    cE (-cI * (x1 : ℂ) * (w1 : ℂ)) *
    cE (-cI * (x2 : ℂ) * (w2 : ℂ)) * p_47 φ w1 w2
noncomputable def p_49 (α : ℝ) (φ : E2 → ℝ) (s1 s2 : ℝ) : ℂ :=
  ∫ x1 : ℝ, ∫ x2 : ℝ,
    ((|x1| ^ (-α / 2) * |x2| ^ (-α / 2) : ℝ) : ℂ) *
    (cE (cI * (s1 : ℂ) * (x1 : ℂ)) *
     cE (cI * (s2 : ℂ) * (x2 : ℂ)) * p_48 φ x1 x2)
noncomputable def p_50 (t α : ℝ) (φ : E2 → ℝ) (ξ : ℝ) : ℂ :=
  ∫ v : ℝ,
    (Ioo 0 t).indicator (fun _ => (1 : ℂ)) (v + ξ) *
    (Ioo 0 t).indicator (fun _ => (1 : ℂ)) v * p_49 α φ (v + ξ) v
lemma p_51 (x1 x2 w1 w2 : ℝ) :
    inner ℝ (p_1.symm (x1, x2)) (p_1.symm (w1, w2)) = x1 * w1 + x2 * w2 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct, Fin.sum_univ_two, p_1, mul_comm]
lemma p_52 {φ : E2 → ℝ} (hφ_sm : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hφ_cpt : HCS φ) (x1 x2 : ℝ) :
    p_48 φ x1 x2 =
      ∫ w : E2, cE (-cI * (inner ℝ (p_1.symm (x1, x2)) w : ℂ)) * (φ w : ℂ) := by
  have hint_E2 : Integrable (fun w : E2 =>
      cE (-cI * (inner ℝ (p_1.symm (x1, x2)) w : ℂ)) * (φ w : ℂ)) volume := by
    have hcpt : HCS (fun w : E2 =>
        cE (-cI * (inner ℝ (p_1.symm (x1, x2)) w : ℂ)) * (φ w : ℂ)) :=
      (hφ_cpt.comp_left oZ).mul_left
    exact Continuous.integrable_of_hasCompactSupport (by fun_prop) hcpt
  have hmp := p_4.symm
  rw [← hmp.integral_comp p_1.symm.measurableEmbedding]
  have hint_prod : Integrable (fun p : ℝ × ℝ =>
      cE (-cI * (inner ℝ (p_1.symm (x1, x2)) (p_1.symm p) : ℂ)) *
        (φ (p_1.symm p) : ℂ)) (volume.prod volume) :=
    (hmp.integrable_comp_emb p_1.symm.measurableEmbedding).mpr hint_E2
  rw [Measure.volume_eq_prod, integral_prod _ hint_prod]
  refine ica (eo fun w1 => ?_)
  refine ica (eo fun w2 => ?_)
  dsimp only [p_47]
  rw [p_51, ← Complex.exp_add]
  congr 2; push_cast; ring
lemma p_53 {φ : E2 → ℝ} (hφ_sm : ContDiff ℝ (⊤ : ℕ∞) φ) (hφ_cpt : HCS φ)
    (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ x1 x2 : ℝ,
      ‖p_48 φ x1 x2‖ ≤ C * (1 + |x1|) ^ (-(k : ℝ)) * (1 + |x2|) ^ (-(k : ℝ)) := by
  have hc : (0 : ℝ) < 2 * π := by positivity
  let φC : 𝓢(E2, ℂ) := (hφ_cpt.comp_left oZ).toSchwartzMap
    (oCLM.contDiff.comp hφ_sm)
  let Fφ : 𝓢(E2, ℂ) := 𝓕 φC
  have hrel : ∀ x1 x2 : ℝ, p_48 φ x1 x2 = Fφ ((2 * π)⁻¹ • p_1.symm (x1, x2)) := by
    intro x1 x2
    rw [p_52 hφ_sm hφ_cpt]
    dsimp only [Fφ]
    rw [SchwartzMap.fourier_coe, Real.fourier_eq]
    refine ica (eo fun w => ?_)
    dsimp only [φC, HCS.toSchwartzMap]
    rw [Circle.smul_def, Real.fourierChar_apply, smul_eq_mul]
    congr 2
    rw [inner_smul_right, real_inner_comm]
    have hpiC : (2 * (π : ℂ)) ≠ 0 := by exact_mod_cast hc.ne'
    push_cast; field_simp [hpiC]
  obtain ⟨C0, hC0⟩ := Fφ.decay' 0 0
  obtain ⟨Ck, hCk⟩ := Fφ.decay' (2 * k) 0
  have hnorm0 : ∀ y : E2, ‖Fφ y‖ ≤ max C0 0 := fun y => by
    have := hC0 y
    simp only [pow_zero, one_mul, norm_iteratedFDeriv_zero] at this
    exact this.trans (le_max_left _ _)
  have hnormk : ∀ y : E2, ‖y‖ ^ (2 * k) * ‖Fφ y‖ ≤ max Ck 0 := fun y => by
    have := hCk y
    simp only [norm_iteratedFDeriv_zero] at this
    exact this.trans (le_max_left _ _)
  set M : ℝ := (4 * (2 * π + 1) ^ 2) ^ k * (max C0 0 + max Ck 0 + 1)
  refine ⟨M, by positivity, fun x1 x2 => ?_⟩
  rw [hrel]
  set y : E2 := (2 * π)⁻¹ • p_1.symm (x1, x2)
  have hx1_le : |x1| ≤ 2 * π * ‖y‖ := by
    have h0 : |x1| ≤ ‖p_1.symm (x1, x2)‖ := by
      simpa [p_1] using PiLp.norm_apply_le (p_1.symm (x1, x2)) (0 : Fin 2)
    have hy : ‖y‖ = (2 * π)⁻¹ * ‖p_1.symm (x1, x2)‖ := by
      dsimp only [y]; rw [norm_smul, nON (inv_nonneg.mpr hc.le)]
    rw [hy, ← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul]; exact h0
  have hx2_le : |x2| ≤ 2 * π * ‖y‖ := by
    have h1 : |x2| ≤ ‖p_1.symm (x1, x2)‖ := by
      simpa [p_1] using PiLp.norm_apply_le (p_1.symm (x1, x2)) (1 : Fin 2)
    have hy : ‖y‖ = (2 * π)⁻¹ * ‖p_1.symm (x1, x2)‖ := by
      dsimp only [y]; rw [norm_smul, nON (inv_nonneg.mpr hc.le)]
    rw [hy, ← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul]; exact h1
  have hprod_le : (1 + |x1|) * (1 + |x2|) ≤ 4 * (2 * π + 1) ^ 2 * max 1 (‖y‖ ^ 2) := by
    have h1 : 1 + |x1| ≤ (2 * π + 1) * max 1 ‖y‖ := by
      have : 1 ≤ max 1 ‖y‖ := le_max_left _ _
      have : ‖y‖ ≤ max 1 ‖y‖ := le_max_right _ _
      nlinarith [Real.pi_pos]
    have h2 : 1 + |x2| ≤ (2 * π + 1) * max 1 ‖y‖ := by
      have : 1 ≤ max 1 ‖y‖ := le_max_left _ _
      have : ‖y‖ ≤ max 1 ‖y‖ := le_max_right _ _
      nlinarith [Real.pi_pos]
    have hsq : (max 1 ‖y‖) ^ 2 = max 1 (‖y‖ ^ 2) := by
      rcases le_total 1 ‖y‖ with h | h
      · rw [max_eq_right h, max_eq_right (by nlinarith)]
      · rw [max_eq_left h, one_pow, max_eq_left (by nlinarith [nNN y])]
    have hm := mul_le_mul h1 h2 (by positivity) (by positivity)
    have : ((2 * π + 1) * max 1 ‖y‖) * ((2 * π + 1) * max 1 ‖y‖) =
        (2 * π + 1) ^ 2 * max 1 (‖y‖ ^ 2) := by rw [← hsq]; ring
    nlinarith [le_max_left (1 : ℝ) (‖y‖ ^ 2)]
  have hpow_le : ((1 + |x1|) * (1 + |x2|)) ^ k * ‖Fφ y‖ ≤ M := by
    have hp := pow_le_pow_left₀ (by positivity) hprod_le k
    rw [mul_pow (4 * (2 * π + 1) ^ 2)] at hp
    have hmaxk : (max 1 (‖y‖ ^ 2)) ^ k * ‖Fφ y‖ ≤ max C0 0 + max Ck 0 + 1 := by
      rcases le_total 1 (‖y‖ ^ 2) with h | h
      · rw [max_eq_right h, ← pow_mul]
        linarith [hnormk y, le_max_right C0 0]
      · rw [max_eq_left h, one_pow, one_mul]
        linarith [hnorm0 y, le_max_right Ck 0]
    calc ((1 + |x1|) * (1 + |x2|)) ^ k * ‖Fφ y‖
        ≤ ((4 * (2 * π + 1) ^ 2) ^ k * (max 1 (‖y‖ ^ 2)) ^ k) * ‖Fφ y‖ :=
          mlmr hp (nNN _)
      _ = (4 * (2 * π + 1) ^ 2) ^ k * ((max 1 (‖y‖ ^ 2)) ^ k * ‖Fφ y‖) := by ring
      _ ≤ (4 * (2 * π + 1) ^ 2) ^ k * (max C0 0 + max Ck 0 + 1) :=
          mlml hmaxk (by positivity)
      _ = M := rfl
  have hrpow : (1 + |x1|) ^ (-(k : ℝ)) * (1 + |x2|) ^ (-(k : ℝ)) =
      (((1 + |x1|) * (1 + |x2|)) ^ k)⁻¹ := by
    rw [rpow_neg (by positivity), rpow_neg (by positivity),
      Real.rpow_natCast, Real.rpow_natCast, ← mul_inv, mul_pow]
  rw [mul_assoc, hrpow, ← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_comm]
  exact hpow_le
lemma p_54 (x s1 s2 : ℝ) :
    ‖cE (cI * (s1 : ℂ) * (x : ℂ)) -
      cE (cI * (s2 : ℂ) * (x : ℂ))‖ ≤ |x| * |s1 - s2| := by
  have hd : ∀ s : ℝ, HasDerivAt (fun r : ℝ => cE (cI * (r : ℂ) * (x : ℂ)))
      (cE (cI * (s : ℂ) * (x : ℂ)) * (cI * (x : ℂ))) s := by
    intro s
    have h1 : HasDerivAt (fun r : ℝ => cI * (r : ℂ) * (x : ℂ)) (cI * (x : ℂ)) s := by
      have h0 : HasDerivAt (fun r : ℝ => (r : ℂ)) (1 : ℂ) s := oCLM.hasDerivAt
      simpa only [mul_one] using (h0.const_mul cI).mul_const (x : ℂ)
    exact h1.cexp
  have hbd : ∀ s : ℝ, ‖deriv (fun r : ℝ => cE (cI * (r : ℂ) * (x : ℂ))) s‖ ≤ |x| := by
    intro s
    rw [(hd s).deriv, nM, nM, Complex.norm_I, one_mul, cnr,
      nea]
    have hne : ‖cE (cI * (s : ℂ) * (x : ℂ))‖ = 1 := by
      have : cI * (s : ℂ) * (x : ℂ) = ((s * x : ℝ) : ℂ) * cI := by push_cast; ring
      rw [this, Complex.norm_exp_ofReal_mul_I]
    rw [hne, one_mul]
  have hmv := Convex.norm_image_sub_le_of_norm_deriv_le (fun s _ => (hd s).differentiableAt)
    (fun s _ => hbd s) convex_univ (Set.mem_univ s2) (Set.mem_univ s1)
  simpa [nea] using hmv
noncomputable def p_55 : ℝ × ℝ →L[ℝ] E2 :=
  LinearMap.toContinuousLinearMap
    { toFun := fun p => p_1.symm p
      map_add' := fun p q => by ext i; fin_cases i <;> rfl
      map_smul' := fun r p => by ext i; fin_cases i <;> rfl }
lemma p_56 {φ : E2 → ℝ} (hφ_sm : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hφ_cpt : HCS φ) :
    (∃ R : ℝ, 0 < R ∧ ∀ w1 w2 : ℝ, R < |w1| ∨ R < |w2| → p_47 φ w1 w2 = 0) ∧
    (∃ M : ℝ, 0 ≤ M ∧ ∀ w1 w2 : ℝ, ‖p_47 φ w1 w2‖ ≤ M) ∧
    (∃ L1 : ℝ, 0 ≤ L1 ∧
      (∀ w1 w1' w2 : ℝ, ‖p_47 φ w1' w2 - p_47 φ w1 w2‖ ≤ L1 * |w1' - w1|) ∧
      (∀ w1 w2 w2' : ℝ, ‖p_47 φ w1 w2' - p_47 φ w1 w2‖ ≤ L1 * |w2' - w2|)) ∧
    (∃ L2 : ℝ, 0 ≤ L2 ∧ ∀ w1 w1' w2 w2' : ℝ,
      ‖p_47 φ w1' w2' - p_47 φ w1 w2' - p_47 φ w1' w2 + p_47 φ w1 w2‖ ≤
        L2 * |w1' - w1| * |w2' - w2|) := by
  have hcomp_sm : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => φ (p_1.symm p)) :=
    hφ_sm.comp p_55.contDiff
  have hcomp_cpt : HCS (fun p : ℝ × ℝ => φ (p_1.symm p)) := by
    let hm : (ℝ × ℝ) ≃ₜ E2 :=
      { toFun := fun p => p_1.symm p
        invFun := fun x => p_1 x
        left_inv := fun p => by ext <;> rfl
        right_inv := fun x => by ext i; fin_cases i <;> rfl
        continuous_toFun := p_55.continuous
        continuous_invFun := Continuous.prodMk
          (EuclideanSpace.proj (0 : Fin 2)).continuous
          (EuclideanSpace.proj (1 : Fin 2)).continuous }
    exact hφ_cpt.comp_homeomorph hm
  have hR : ∃ R : ℝ, 0 < R ∧ ∀ w1 w2 : ℝ, R < |w1| ∨ R < |w2| → p_47 φ w1 w2 = 0 := by
    obtain ⟨R, hR⟩ := hcomp_cpt.isBounded.subset_closedBall (0 : ℝ × ℝ)
    refine ⟨max R 1, by positivity, fun w1 w2 h => ?_⟩
    have hnot : (w1, w2) ∉ tsupport (fun p : ℝ × ℝ => φ (p_1.symm p)) := by
      intro hm
      have hb := hR hm
      rw [Metric.mem_closedBall, dist_zero_right] at hb
      have h1 : |w1| ≤ ‖(w1, w2)‖ := norm_fst_le (w1, w2)
      have h2 : |w2| ≤ ‖(w1, w2)‖ := norm_snd_le (w1, w2)
      rcases h with hlt | hlt
      · linarith [le_max_left R 1]
      · linarith [le_max_left R 1]
    dsimp only [p_47]
    rw [image_eq_zero_of_notMem_tsupport hnot, oZ]
  have hM : ∃ M : ℝ, 0 ≤ M ∧ ∀ w1 w2 : ℝ, ‖p_47 φ w1 w2‖ ≤ M := by
    obtain ⟨M, hM⟩ := hφ_cpt.exists_bound_of_continuous hφ_sm.continuous
    refine ⟨max M 0, le_max_right _ _, fun w1 w2 => ?_⟩
    dsimp only [p_47]; rw [cnr]
    exact (hM _).trans (le_max_left _ _)
  have hL1 : ∃ L1 : ℝ, 0 ≤ L1 ∧
      (∀ w1 w1' w2 : ℝ, ‖p_47 φ w1' w2 - p_47 φ w1 w2‖ ≤ L1 * |w1' - w1|) ∧
      (∀ w1 w2 w2' : ℝ, ‖p_47 φ w1 w2' - p_47 φ w1 w2‖ ≤ L1 * |w2' - w2|) := by
    have hfd_cont : Continuous (fun p : ℝ × ℝ => fderiv ℝ (fun q : ℝ × ℝ => φ (p_1.symm q)) p) :=
      hcomp_sm.continuous_fderiv (by simp)
    have hfd_cpt : HCS (fun p : ℝ × ℝ => fderiv ℝ (fun q : ℝ × ℝ => φ (p_1.symm q)) p) :=
      hcomp_cpt.fderiv ℝ
    obtain ⟨L, hL⟩ := hfd_cpt.exists_bound_of_continuous hfd_cont
    refine ⟨max L 0, le_max_right _ _, fun w1 w1' w2 => ?_, fun w1 w2 w2' => ?_⟩
    · dsimp only [p_47]
      rw [← ofReal_sub, cnr]
      have hmv := Convex.norm_image_sub_le_of_norm_fderiv_le
        (fun p _ => hcomp_sm.differentiable (by simp) p)
        (fun p _ => (hL p).trans (le_max_left L 0)) convex_univ
        (Set.mem_univ (w1, w2)) (Set.mem_univ (w1', w2))
      refine hmv.trans ?_
      have hnd : ‖((w1', w2) : ℝ × ℝ) - (w1, w2)‖ = |w1' - w1| := by
        simp [Prod.norm_def, nea]
      rw [hnd]
    · dsimp only [p_47]
      rw [← ofReal_sub, cnr]
      have hmv := Convex.norm_image_sub_le_of_norm_fderiv_le
        (fun p _ => hcomp_sm.differentiable (by simp) p)
        (fun p _ => (hL p).trans (le_max_left L 0)) convex_univ
        (Set.mem_univ (w1, w2)) (Set.mem_univ (w1, w2'))
      refine hmv.trans ?_
      have hnd : ‖((w1, w2') : ℝ × ℝ) - (w1, w2)‖ = |w2' - w2| := by
        simp [Prod.norm_def, nea]
      rw [hnd]
  have hL2 : ∃ L2 : ℝ, 0 ≤ L2 ∧ ∀ w1 w1' w2 w2' : ℝ,
      ‖p_47 φ w1' w2' - p_47 φ w1 w2' - p_47 φ w1' w2 + p_47 φ w1 w2‖ ≤
        L2 * |w1' - w1| * |w2' - w2| := by
    let g : ℝ × ℝ → ℝ := fun p => φ (p_1.symm p)
    let g1 : ℝ × ℝ → ℝ := fun p => fderiv ℝ g p (1, 0)
    have hg1_sm : ContDiff ℝ (⊤ : ℕ∞) g1 := by
      have hfd : ContDiff ℝ (⊤ : ℕ∞) (fderiv ℝ g) := hcomp_sm.fderiv_right (by simp)
      exact (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).contDiff.comp hfd
    have hg1_cpt : HCS g1 :=
      (hcomp_cpt.fderiv ℝ).comp_left (g := fun T : ℝ × ℝ →L[ℝ] ℝ => T ((1 : ℝ), (0 : ℝ))) rfl
    have hg1_fd_cont : Continuous (fderiv ℝ g1) := hg1_sm.continuous_fderiv (by simp)
    have hg1_fd_cpt : HCS (fderiv ℝ g1) := hg1_cpt.fderiv ℝ
    obtain ⟨L2, hL2⟩ := hg1_fd_cpt.exists_bound_of_continuous hg1_fd_cont
    refine ⟨max L2 0, le_max_right _ _, fun w1 w1' w2 w2' => ?_⟩
    dsimp only [p_47]
    have hreal : (φ (p_1.symm (w1', w2')) : ℂ) - (φ (p_1.symm (w1, w2')) : ℂ) -
        (φ (p_1.symm (w1', w2)) : ℂ) + (φ (p_1.symm (w1, w2)) : ℂ) =
        (((g (w1', w2') - g (w1, w2')) - (g (w1', w2) - g (w1, w2)) : ℝ) : ℂ) := by
      dsimp only [g]; push_cast; ring
    rw [hreal, cnr]
    have hc1 : ∀ y : ℝ, IntervalIntegrable (fun s : ℝ => g1 (s, y)) volume w1 w1' := fun y =>
      (hg1_sm.continuous.comp (continuous_id.prodMk continuous_const)).intervalIntegrable w1 w1'
    have hftc : ∀ y : ℝ, g (w1', y) - g (w1, y) = ∫ s in w1..w1', g1 (s, y) := by
      intro y
      have hd : ∀ s ∈ uIcc w1 w1', HasDerivAt (fun r : ℝ => g (r, y)) (g1 (s, y)) s := by
        intro s _
        have h1 : HasDerivAt (fun r : ℝ => (r, y)) ((1 : ℝ), (0 : ℝ)) s :=
          (hasDerivAt_id s).prodMk (hasDerivAt_const s y)
        exact ((hcomp_sm.differentiable (by simp) (s, y)).hasFDerivAt.comp_hasDerivAt s h1)
      exact (intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc1 y)).symm
    rw [hftc w2', hftc w2, ← intervalIntegral.integral_sub (hc1 w2') (hc1 w2)]
    have hbd : ∀ s ∈ Set.uIoc w1 w1', ‖g1 (s, w2') - g1 (s, w2)‖ ≤ max L2 0 * |w2' - w2| := by
      intro s _
      have hmv := Convex.norm_image_sub_le_of_norm_fderiv_le
        (fun p _ => hg1_sm.differentiable (by simp) p)
        (fun p _ => (hL2 p).trans (le_max_left L2 0)) convex_univ
        (Set.mem_univ (s, w2)) (Set.mem_univ (s, w2'))
      refine hmv.trans ?_
      have hnd : ‖((s, w2') : ℝ × ℝ) - (s, w2)‖ = |w2' - w2| := by
        simp [Prod.norm_def, nea]
      rw [hnd]
    calc ‖∫ s in w1..w1', (g1 (s, w2') - g1 (s, w2))‖
        ≤ (max L2 0 * |w2' - w2|) * |w1' - w1| :=
          intervalIntegral.norm_integral_le_of_norm_le_const hbd
      _ = max L2 0 * |w1' - w1| * |w2' - w2| := by ring
  exact ⟨hR, hM, hL1, hL2⟩
def p_57 (t : ℝ) : Set E2 :=
  {w : E2 | w 0 ≠ w 1 ∧ w 0 ≠ 0 ∧ w 0 ≠ t ∧ w 1 ≠ 0 ∧ w 1 ≠ t}
lemma p_58 {t : ℝ} {K : Set E2}
    (hK : IsCompact K) (hsub : K ⊆ p_57 t) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ w ∈ K,
      δ ≤ |w 0 - w 1| ∧ δ ≤ |w 0| ∧ δ ≤ |w 0 - t| ∧ δ ≤ |w 1| ∧ δ ≤ |w 1 - t| := by
  by_cases hne : K.Nonempty
  · let d : E2 → ℝ := fun w =>
      min |w 0 - w 1| (min |w 0| (min |w 0 - t| (min |w 1| |w 1 - t|)))
    have hd_cont : Continuous d := by
      have h0 : Continuous (fun w : E2 => w 0) := (EuclideanSpace.proj (0 : Fin 2)).continuous
      have h1 : Continuous (fun w : E2 => w 1) := (EuclideanSpace.proj (1 : Fin 2)).continuous
      exact (h0.sub h1).abs.min (h0.abs.min ((h0.sub continuous_const).abs.min
        (h1.abs.min (h1.sub continuous_const).abs)))
    obtain ⟨w0, hw0K, hw0_min⟩ := hK.exists_isMinOn hne hd_cont.continuousOn
    have hw0 := hsub hw0K
    have hd_pos : 0 < d w0 := by
      dsimp only [d]
      refine lt_min (abs_pos.mpr (sub_ne_zero.mpr hw0.1))
        (lt_min (abs_pos.mpr hw0.2.1) (lt_min (abs_pos.mpr (sub_ne_zero.mpr hw0.2.2.1))
          (lt_min (abs_pos.mpr hw0.2.2.2.1) (abs_pos.mpr (sub_ne_zero.mpr hw0.2.2.2.2)))))
    refine ⟨d w0, hd_pos, fun w hw => ?_⟩
    have hle : d w0 ≤ d w := hw0_min hw
    dsimp only [d] at hle
    exact ⟨hle.trans (min_le_left _ _),
      hle.trans ((min_le_right _ _).trans (min_le_left _ _)),
      hle.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))),
      hle.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans (min_le_left _ _)))),
      hle.trans ((min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans (min_le_right _ _))))⟩
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    exact ⟨1, zero_lt_one, fun _ hw => by simp [hne] at hw⟩
lemma p_59 {p r a b : ℝ} (hp : p < 0) (hr : 0 < r)
    (ha : r ≤ |a|) (hb : r ≤ |b|) :
    abs (|a| ^ p - |b| ^ p) ≤ |p| * r ^ (p - 1) * |a - b| := by
  have hd : ∀ x ∈ Ici r, HasDerivAt (fun t : ℝ => t ^ p) (p * x ^ (p - 1)) x := by
    intro x hx
    exact Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt (lt_of_lt_of_le hr hx)))
  have hbd : ∀ x ∈ Ici r, ‖deriv (fun t : ℝ => t ^ p) x‖ ≤ |p| * r ^ (p - 1) := by
    intro x hx
    rw [(hd x hx).deriv, nea, abs_mul,
      abs_of_nonneg (rpn (le_trans hr.le hx) _)]
    exact mlml
      (rpl hr hx (by linarith)) (aNN p)
  have hmv := Convex.norm_image_sub_le_of_norm_deriv_le
    (fun x hx => (hd x hx).differentiableAt) hbd (convex_Ici r) hb ha
  rw [nea, nea] at hmv
  exact hmv.trans (mlml (abs_abs_sub_abs_le_abs_sub a b) (by positivity))
lemma p_60 {p r u w0 v w1 : ℝ} (hp : p < 0) (hr : 0 < r)
    (hsep : ∀ s ∈ uIcc w0 u, ∀ y ∈ uIcc w1 v, r ≤ |s - y|) :
    abs (|u - v| ^ p - |w0 - v| ^ p - |u - w1| ^ p + |w0 - w1| ^ p) ≤
      |p * (p - 1)| * r ^ (p - 2) * |u - w0| * |v - w1| := by
  have hsign : (∀ s ∈ uIcc w0 u, ∀ y ∈ uIcc w1 v, r ≤ s - y) ∨
      (∀ s ∈ uIcc w0 u, ∀ y ∈ uIcc w1 v, r ≤ y - s) := by
    have h0 : r ≤ |w0 - w1| := hsep w0 Set.left_mem_uIcc w1 Set.left_mem_uIcc
    by_cases hpos : 0 < w0 - w1
    · left
      intro s hs y hy
      by_contra hlt; push Not at hlt
      have hneg : s - y ≤ -r := by
        have hsy := hsep s hs y hy
        rcases le_or_gt 0 (s - y) with h | h
        · rw [abs_of_nonneg h] at hsy; linarith
        · rw [abs_of_neg h] at hsy; linarith
      have hc : ContinuousOn (fun t : ℝ => ((1 - t) * w0 + t * s) - ((1 - t) * w1 + t * y))
          (Icc 0 1) := by fun_prop
      have h0_mem : (0 : ℝ) ∈ Icc (s - y) (w0 - w1) := ⟨by linarith, hpos.le⟩
      have hivt := intermediate_value_Icc' (by norm_num : (0 : ℝ) ≤ 1) hc
      have h0_in : (0 : ℝ) ∈ (fun t : ℝ => ((1 - t) * w0 + t * s) - ((1 - t) * w1 + t * y)) ''
          Icc 0 1 := by
        apply hivt; simp [h0_mem.1, h0_mem.2]
      rcases h0_in with ⟨t, ht, htz⟩
      have hsm : (1 - t) * w0 + t * s ∈ uIcc w0 u :=
        (convex_uIcc w0 u) Set.left_mem_uIcc hs (by linarith [ht.2]) ht.1 (by ring)
      have hym : (1 - t) * w1 + t * y ∈ uIcc w1 v :=
        (convex_uIcc w1 v) Set.left_mem_uIcc hy (by linarith [ht.2]) ht.1 (by ring)
      have hcontra := hsep _ hsm _ hym
      dsimp only at htz; rw [htz, abs_zero] at hcontra; linarith
    · right
      push Not at hpos
      have hneg0 : w0 - w1 < 0 := by
        rcases lt_or_eq_of_le hpos with hl | heq
        · exact hl
        · rw [heq, abs_zero] at h0; linarith
      intro s hs y hy
      by_contra hlt; push Not at hlt
      have hpos_sy : r ≤ s - y := by
        have hsy := hsep s hs y hy
        rcases le_or_gt 0 (s - y) with h | h
        · rw [abs_of_nonneg h] at hsy; exact hsy
        · rw [abs_of_neg h] at hsy; linarith
      have hc : ContinuousOn (fun t : ℝ => ((1 - t) * w0 + t * s) - ((1 - t) * w1 + t * y))
          (Icc 0 1) := by fun_prop
      have h0_mem : (0 : ℝ) ∈ Icc (w0 - w1) (s - y) := ⟨hneg0.le, by linarith⟩
      have hivt := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1) hc
      have h0_in : (0 : ℝ) ∈ (fun t : ℝ => ((1 - t) * w0 + t * s) - ((1 - t) * w1 + t * y)) ''
          Icc 0 1 := by
        apply hivt; simp [h0_mem.1, h0_mem.2]
      rcases h0_in with ⟨t, ht, htz⟩
      have hsm : (1 - t) * w0 + t * s ∈ uIcc w0 u :=
        (convex_uIcc w0 u) Set.left_mem_uIcc hs (by linarith [ht.2]) ht.1 (by ring)
      have hym : (1 - t) * w1 + t * y ∈ uIcc w1 v :=
        (convex_uIcc w1 v) Set.left_mem_uIcc hy (by linarith [ht.2]) ht.1 (by ring)
      have hcontra := hsep _ hsm _ hym
      dsimp only at htz; rw [htz, abs_zero] at hcontra; linarith
  have hftc_common : ∀ σ : ℝ, σ = 1 ∨ σ = -1 →
      (∀ s ∈ uIcc w0 u, ∀ y ∈ uIcc w1 v, r ≤ σ * (s - y)) →
      abs (|u - v| ^ p - |w0 - v| ^ p - |u - w1| ^ p + |w0 - w1| ^ p) ≤
        |p * (p - 1)| * r ^ (p - 2) * |u - w0| * |v - w1| := by
    intro σ hσ hσ_ge
    have hσ_abs : ∀ s ∈ uIcc w0 u, ∀ y ∈ uIcc w1 v, |s - y| = σ * (s - y) := by
      intro s hs y hy
      have hge := hσ_ge s hs y hy
      rcases hσ with rfl | rfl
      · rw [one_mul] at hge ⊢; exact abs_of_pos (lt_of_lt_of_le hr hge)
      · rw [neg_one_mul] at hge ⊢; rw [abs_of_neg (by linarith)]
    have hftc : ∀ y ∈ uIcc w1 v,
        |u - y| ^ p - |w0 - y| ^ p = ∫ s in w0..u, σ * p * (σ * (s - y)) ^ (p - 1) := by
      intro y hy
      rw [hσ_abs u Set.right_mem_uIcc y hy, hσ_abs w0 Set.left_mem_uIcc y hy]
      have hd : ∀ s ∈ uIcc w0 u,
          HasDerivAt (fun x : ℝ => (σ * (x - y)) ^ p) (σ * p * (σ * (s - y)) ^ (p - 1)) s := by
        intro s hs
        have hpos : 0 < σ * (s - y) := lt_of_lt_of_le hr (hσ_ge s hs y hy)
        have h1 : HasDerivAt (fun x : ℝ => σ * (x - y)) σ s := by
          simpa using ((hasDerivAt_id s).sub_const y).const_mul σ
        have h2 := h1.rpow_const (p := p) (Or.inl hpos.ne')
        simpa [mul_assoc, mul_left_comm, mul_comm] using h2
      have hc : ContinuousOn (fun s : ℝ => σ * p * (σ * (s - y)) ^ (p - 1)) (uIcc w0 u) := by
        refine ContinuousOn.mul continuousOn_const ?_
        refine ContinuousOn.rpow_const (by fun_prop) fun s hs => Or.inl ?_
        exact ne_of_gt (lt_of_lt_of_le hr (hσ_ge s hs y hy))
      exact (intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable).symm
    have hrew : |u - v| ^ p - |w0 - v| ^ p - |u - w1| ^ p + |w0 - w1| ^ p =
        (|u - v| ^ p - |w0 - v| ^ p) - (|u - w1| ^ p - |w0 - w1| ^ p) := by ring
    rw [hrew, hftc v Set.right_mem_uIcc, hftc w1 Set.left_mem_uIcc]
    have hc_v : ContinuousOn (fun s : ℝ => σ * p * (σ * (s - v)) ^ (p - 1)) (uIcc w0 u) := by
      refine ContinuousOn.mul continuousOn_const (ContinuousOn.rpow_const (by fun_prop) fun s hs =>
        Or.inl (ne_of_gt (lt_of_lt_of_le hr (hσ_ge s hs v Set.right_mem_uIcc))))
    have hc_w1 : ContinuousOn (fun s : ℝ => σ * p * (σ * (s - w1)) ^ (p - 1)) (uIcc w0 u) := by
      refine ContinuousOn.mul continuousOn_const (ContinuousOn.rpow_const (by fun_prop) fun s hs =>
        Or.inl (ne_of_gt (lt_of_lt_of_le hr (hσ_ge s hs w1 Set.left_mem_uIcc))))
    rw [← intervalIntegral.integral_sub hc_v.intervalIntegrable hc_w1.intervalIntegrable]
    have hbd : ∀ s ∈ Set.uIoc w0 u,
        ‖σ * p * (σ * (s - v)) ^ (p - 1) - σ * p * (σ * (s - w1)) ^ (p - 1)‖ ≤
          |p * (p - 1)| * r ^ (p - 2) * |v - w1| := by
      intro s hs
      have hsm : s ∈ uIcc w0 u := Set.uIoc_subset_uIcc hs
      rw [← mul_sub, nea, abs_mul, abs_mul]
      have hσ1 : |σ| = 1 := by rcases hσ with rfl | rfl <;> simp
      rw [hσ1, one_mul, ← hσ_abs s hsm v Set.right_mem_uIcc, ← hσ_abs s hsm w1 Set.left_mem_uIcc]
      have hsub := p_59 (p := p - 1) (r := r) (by linarith) hr
        (hsep s hsm v Set.right_mem_uIcc) (hsep s hsm w1 Set.left_mem_uIcc)
      have hdiff : |(s - v) - (s - w1)| = |v - w1| := by
        rw [show (s - v) - (s - w1) = -(v - w1) by ring, abs_neg]
      rw [hdiff, show p - 1 - 1 = p - 2 by ring] at hsub
      calc |p| * abs (|s - v| ^ (p - 1) - |s - w1| ^ (p - 1))
          ≤ |p| * (|p - 1| * r ^ (p - 2) * |v - w1|) :=
            mlml hsub (aNN p)
        _ = |p * (p - 1)| * r ^ (p - 2) * |v - w1| := by rw [abs_mul]; ring
    calc |∫ s in w0..u, (σ * p * (σ * (s - v)) ^ (p - 1) - σ * p * (σ * (s - w1)) ^ (p - 1))|
        = ‖∫ s in w0..u, (σ * p * (σ * (s - v)) ^ (p - 1) - σ * p * (σ * (s - w1)) ^ (p - 1))‖ :=
          (nea _).symm
      _ ≤ (|p * (p - 1)| * r ^ (p - 2) * |v - w1|) * |u - w0| :=
          intervalIntegral.norm_integral_le_of_norm_le_const hbd
      _ = |p * (p - 1)| * r ^ (p - 2) * |u - w0| * |v - w1| := by ring
  rcases hsign with h | h
  · exact hftc_common 1 (Or.inl rfl) (fun s hs y hy => by simpa using h s hs y hy)
  · exact hftc_common (-1) (Or.inr rfl) (fun s hs y hy => by
      have := h s hs y hy; linarith)
lemma p_61 {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) :
    Integrable (fun y : ℝ => abs (|y - 1| ^ (β - 1) - |y| ^ (β - 1))) volume := by
  have hm : AESM (fun y : ℝ => abs (|y - 1| ^ (β - 1) - |y| ^ (β - 1))) volume :=
    Measurable.aestronglyMeasurable (by measurability)
  have h1 : IntegrableOn (fun y : ℝ => abs (|y - 1| ^ (β - 1) - |y| ^ (β - 1)))
      (Icc (-2) 2) volume := by
    have ha : IntegrableOn (fun y : ℝ => |y| ^ (β - 1)) (Icc (-3) 3) volume := by
      have hp : IntegrableOn (fun x : ℝ => |x| ^ (β - 1)) (Ioc 0 3) volume :=
        ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (0 : ℝ) ≤ 3)).mp
          (intervalIntegral.intervalIntegrable_rpow' (r := β - 1) (by linarith))).congr_fun
          (fun x hx => by rw [abs_of_pos hx.1]) measurableSet_Ioc
      have hn : IntegrableOn (fun x : ℝ => |x| ^ (β - 1)) (Ico (-3) 0) volume := by
        have hmp := Measure.measurePreserving_neg (volume : Measure ℝ)
        have hpre : (fun x : ℝ => -x) ⁻¹' Ioc (0 : ℝ) 3 = Ico (-3) 0 := by
          ext x; simp [mem_Ico]
        rw [← hpre]
        exact ((hmp.integrableOn_comp_preimage (MeasurableEquiv.neg ℝ).measurableEmbedding
          (f := fun x : ℝ => |x| ^ (β - 1)) (s := Ioc 0 3)).mpr hp).congr_fun
          (fun _ _ => by simp) (by rw [hpre]; exact measurableSet_Ico)
      have hae : (Icc (-3 : ℝ) 3 : Set ℝ) =ᵐ[volume]
          (Ico (-3 : ℝ) 0 ∪ Ioc 0 3 : Set ℝ) := by
        have hd : Icc (-3 : ℝ) 3 \ (Ico (-3 : ℝ) 0 ∪ Ioc 0 3) ⊆ ({0} : Set ℝ) := by
          intro x ⟨hx1, hx2⟩; simp only [Set.mem_union, mem_Ico, mem_Ioc, not_or] at hx2
          simp only [Set.mem_singleton_iff]; by_contra h0
          rcases lt_or_gt_of_ne h0 with hl | hg
          · exact hx2.1 ⟨hx1.1, hl⟩
          · exact hx2.2 ⟨hg, hx1.2⟩
        have hs : (Ico (-3 : ℝ) 0 ∪ Ioc 0 3 : Set ℝ) ⊆ Icc (-3 : ℝ) 3 := by
          intro x hx; rcases hx with ⟨a, b⟩ | ⟨a, b⟩ <;> exact ⟨by linarith, by linarith⟩
        exact ae_eq_set.mpr ⟨measure_mono_null hd (measure_singleton 0),
          by rw [Set.sdiff_eq_empty.mpr hs, measure_empty]⟩
      exact (hn.union hp).congr_set_ae hae
    have ha_shift : IntegrableOn (fun y : ℝ => |y - 1| ^ (β - 1)) (Icc (-2) 2) volume := by
      have h1 := (ha.integrable_indicator mIcc).comp_sub_right (1 : ℝ)
      rw [← iII mIcc]
      refine h1.mono' (Measurable.aestronglyMeasurable (by measurability)) (eo fun y => ?_)
      by_cases hy : y ∈ Icc (-2 : ℝ) 2
      · rw [iom hy,
          iom (show y - 1 ∈ Icc (-3 : ℝ) 3 from ⟨by linarith [hy.1], by linarith [hy.2]⟩),
          nON (by positivity)]
      · rw [ion hy, nZ]
        exact inn (fun _ _ => by positivity) _
    have hdom := ha_shift.add (ha.mono_set (Set.Icc_subset_Icc (by norm_num) (by norm_num)))
    refine hdom.mono' hm.restrict ?_
    filter_upwards with y
    rw [nON (aNN _)]
    calc abs (|y - 1| ^ (β - 1) - |y| ^ (β - 1))
        ≤ abs (|y - 1| ^ (β - 1)) + abs (|y| ^ (β - 1)) :=
          abs_sub (|y - 1| ^ (β - 1)) (|y| ^ (β - 1))
      _ = |y - 1| ^ (β - 1) + |y| ^ (β - 1) := by
          rw [abs_of_nonneg (rpn (aNN _) _),
            abs_of_nonneg (rpn (aNN _) _)]
  have h2 : IntegrableOn (fun y : ℝ => abs (|y - 1| ^ (β - 1) - |y| ^ (β - 1)))
      (Icc (-2) 2)ᶜ volume := by
    have hpos : IntegrableOn (fun y : ℝ => |y| ^ (β - 2)) (Ioi 2) volume :=
      (integrableOn_Ioi_rpow_of_lt (a := β - 2) (by linarith) (by norm_num : (0 : ℝ) < 2)).congr_fun
        (fun x hx => by rw [abs_of_pos (lt_trans (by norm_num) hx)]) measurableSet_Ioi
    have hneg : IntegrableOn (fun y : ℝ => |y| ^ (β - 2)) (Iio (-2)) volume := by
      have hmp := Measure.measurePreserving_neg (volume : Measure ℝ)
      have hpre : (fun x : ℝ => -x) ⁻¹' Ioi (2 : ℝ) = Iio (-2) := by ext x; simp
      rw [← hpre]
      exact ((hmp.integrableOn_comp_preimage (MeasurableEquiv.neg ℝ).measurableEmbedding
        (f := fun x : ℝ => |x| ^ (β - 2)) (s := Ioi 2)).mpr hpos).congr_fun
        (fun _ _ => by simp) (by rw [hpre]; exact measurableSet_Iio)
    have hcompl : (Icc (-2 : ℝ) 2)ᶜ = Iio (-2) ∪ Ioi 2 := by
      ext x; simp [mem_Icc, Set.mem_Iio, mem_Ioi]; constructor
      · intro h; by_cases hx : x < -2
        · exact Or.inl hx
        · push Not at hx; exact Or.inr (h hx)
      · rintro (h | h) hle <;> linarith
    have hdom : IntegrableOn (fun y : ℝ => (|β - 1| * (2 : ℝ) ^ (2 - β)) * |y| ^ (β - 2))
        (Icc (-2) 2)ᶜ volume := by
      rw [hcompl]; exact (hneg.union hpos).const_mul _
    refine hdom.mono' hm.restrict ?_
    filter_upwards [ae_restrict_mem mIcc.compl] with y hy
    rw [nON (aNN _)]
    have hy2 : 2 < |y| := by
      rw [Set.mem_compl_iff, mem_Icc] at hy
      by_contra hle; push Not at hle; exact hy (abs_le.mp hle)
    have hy1 : |y| / 2 ≤ |y - 1| := by
      have := abs_sub (y - 1) (-1); simp at this; linarith
    have hsub := p_59 (p := β - 1) (r := |y| / 2) (a := y - 1) (b := y)
      (by linarith) (by linarith) hy1 (by linarith)
    rw [show (y - 1) - y = -1 by ring, abs_neg, abs_one, mul_one,
      show β - 1 - 1 = β - 2 by ring, Real.div_rpow (aNN y) (by norm_num),
      div_eq_mul_inv, show β - 2 = -(2 - β) by ring, rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
      inv_inv, show -(2 - β) = β - 2 by ring] at hsub
    linarith
  rw [← integrableOn_univ, ← Set.union_compl_self (Icc (-2 : ℝ) 2)]
  exact h1.union h2
lemma p_62 {β : ℝ} (hβ0 : 0 < β) (_hβ1 : β < 1) (w0 u : ℝ) :
    ∫ v : ℝ, abs (|u - v| ^ (β - 1) - |w0 - v| ^ (β - 1)) =
      (∫ y : ℝ, abs (|y - 1| ^ (β - 1) - |y| ^ (β - 1))) * |u - w0| ^ β := by
  by_cases h : u = w0
  · subst h; simp [zero_rpow hβ0.ne']
  · set d := u - w0
    have hd : d ≠ 0 := sub_ne_zero.mpr h
    have hshift : ∫ v : ℝ, abs (|u - v| ^ (β - 1) - |w0 - v| ^ (β - 1)) =
        ∫ z : ℝ, abs (|z - d| ^ (β - 1) - |z| ^ (β - 1)) := by
      rw [← integral_add_right_eq_self (fun z : ℝ => abs (|z - d| ^ (β - 1) - |z| ^ (β - 1))) (-w0)]
      refine ica (eo fun v => ?_)
      dsimp only [d]
      have h1 : |v + -w0 - (u - w0)| = |u - v| := by
        rw [← abs_neg (u - v)]; congr 1; ring
      have h2 : |v + -w0| = |w0 - v| := by
        rw [← abs_neg (w0 - v)]; congr 1; ring
      rw [h1, h2]
    rw [hshift]
    have hchg := Measure.integral_comp_mul_left
      (fun z : ℝ => abs (|z - d| ^ (β - 1) - |z| ^ (β - 1))) d
    have hcongr : ∫ y : ℝ, abs (|d * y - d| ^ (β - 1) - |d * y| ^ (β - 1)) =
        |d| ^ (β - 1) * ∫ y : ℝ, abs (|y - 1| ^ (β - 1) - |y| ^ (β - 1)) := by
      rw [← icm]
      refine ica (eo fun y => ?_)
      dsimp only
      rw [show d * y - d = d * (y - 1) by ring, abs_mul, abs_mul,
        Real.mul_rpow (aNN d) (aNN (y - 1)),
        Real.mul_rpow (aNN d) (aNN y), ← mul_sub, abs_mul,
        abs_of_nonneg (rpn (aNN d) _)]
    rw [hcongr, smul_eq_mul, abs_inv] at hchg
    have hd_pos : 0 < |d| := abs_pos.mpr hd
    have hpow : |d| * |d| ^ (β - 1) = |d| ^ β := by
      calc |d| * |d| ^ (β - 1) = |d| ^ (1 : ℝ) * |d| ^ (β - 1) := by rw [rpow_one]
        _ = |d| ^ (1 + (β - 1)) := (rpa hd_pos _ _).symm
        _ = |d| ^ β := by congr 1; ring
    calc ∫ z : ℝ, abs (|z - d| ^ (β - 1) - |z| ^ (β - 1))
        = |d| * (|d|⁻¹ * ∫ z : ℝ, abs (|z - d| ^ (β - 1) - |z| ^ (β - 1))) := by
          rw [mul_inv_cancel_left₀ hd_pos.ne']
      _ = |d| * (|d| ^ (β - 1) * ∫ y : ℝ, abs (|y - 1| ^ (β - 1) - |y| ^ (β - 1))) := by rw [← hchg]
      _ = (|d| * |d| ^ (β - 1)) * ∫ y : ℝ, abs (|y - 1| ^ (β - 1) - |y| ^ (β - 1)) := by ring
      _ = (∫ y : ℝ, abs (|y - 1| ^ (β - 1) - |y| ^ (β - 1))) * |d| ^ β := by rw [hpow, mul_comm]
noncomputable def p_63 (t y : ℝ) : ℂ :=
  ∫ s in Ioo 0 t, cE (cI * (s : ℂ) * (y : ℂ))
lemma p_64 (c : ℝ) : ∀ᵐ x : ℝ ∂volume, x ≠ c := by
  rw [ae_iff]; simp
lemma p_65 (s x : ℝ) :
    ‖cE (cI * (s : ℂ) * (x : ℂ))‖ = 1 := by
  have : cI * (s : ℂ) * (x : ℂ) = ((s * x : ℝ) : ℂ) * cI := by push_cast; ring
  rw [this, Complex.norm_exp_ofReal_mul_I]
lemma p_66 (x w : ℝ) :
    ‖cE (-cI * (x : ℂ) * (w : ℂ))‖ = 1 := by
  have : -cI * (x : ℂ) * (w : ℂ) = ((-(x * w) : ℝ) : ℂ) * cI := by push_cast; ring
  rw [this, Complex.norm_exp_ofReal_mul_I]
lemma p_67 (a b : ℝ) : 1 + |b| ≤ (1 + |a|) * (1 + |a + b|) := by
  have htri : |b| ≤ |a| + |a + b| := by
    have := abs_sub (a + b) a; simp at this; linarith
  nlinarith [aNN a, aNN (a + b)]
lemma p_68 (a b : ℝ) : 1 + |b| ≤ (1 + |a|) * (1 + |a - b|) := by
  have h := p_67 a (-b)
  rw [abs_neg, show a + -b = a - b by ring] at h
  exact h
lemma p_69 (x1 x2 u : ℝ) :
    (1 + |x1 + u|)⁻¹ * (1 + |x2 - u|)⁻¹ ≤ (1 + |x1|) * (1 + |x2|) * (1 + |u|) ^ (-2 : ℝ) := by
  have hu : 0 < 1 + |u| := by positivity
  have h1 : 0 < 1 + |x1 + u| := by positivity
  have h2 : 0 < 1 + |x2 - u| := by positivity
  have ha : (1 + |x1 + u|)⁻¹ ≤ (1 + |x1|) * (1 + |u|)⁻¹ := by
    have := p_67 x1 u
    rw [inv_le_iff_one_le_mul₀ h1]
    have hdiv : (1 + |u|) * (1 + |u|)⁻¹ = 1 := mul_inv_cancel₀ hu.ne'
    calc (1 : ℝ) = (1 + |u|) * (1 + |u|)⁻¹ := hdiv.symm
      _ ≤ ((1 + |x1|) * (1 + |x1 + u|)) * (1 + |u|)⁻¹ :=
          mlmr this (inv_nonneg.mpr hu.le)
      _ = (1 + |x1|) * (1 + |u|)⁻¹ * (1 + |x1 + u|) := by ring
  have hb : (1 + |x2 - u|)⁻¹ ≤ (1 + |x2|) * (1 + |u|)⁻¹ := by
    have := p_68 x2 u
    rw [inv_le_iff_one_le_mul₀ h2]
    have hdiv : (1 + |u|) * (1 + |u|)⁻¹ = 1 := mul_inv_cancel₀ hu.ne'
    calc (1 : ℝ) = (1 + |u|) * (1 + |u|)⁻¹ := hdiv.symm
      _ ≤ ((1 + |x2|) * (1 + |x2 - u|)) * (1 + |u|)⁻¹ :=
          mlmr this (inv_nonneg.mpr hu.le)
      _ = (1 + |x2|) * (1 + |u|)⁻¹ * (1 + |x2 - u|) := by ring
  calc (1 + |x1 + u|)⁻¹ * (1 + |x2 - u|)⁻¹
      ≤ ((1 + |x1|) * (1 + |u|)⁻¹) * ((1 + |x2|) * (1 + |u|)⁻¹) :=
        mul_le_mul ha hb (inv_nonneg.mpr h2.le) (by positivity)
    _ = (1 + |x1|) * (1 + |x2|) * ((1 + |u|) ^ (2 : ℝ))⁻¹ := by
        rw [Real.rpow_two, ← inv_pow]; ring
    _ = (1 + |x1|) * (1 + |x2|) * (1 + |u|) ^ (-2 : ℝ) := by
        rw [rpow_neg hu.le]
lemma p_70 {φ : E2 → ℝ} (hφ_sm : ContDiff ℝ (⊤ : ℕ∞) φ) :
    Measurable (fun p : ℝ × ℝ => p_47 φ p.1 p.2) := by
  dsimp only [p_47]
  exact cM.comp
    (hφ_sm.continuous.measurable.comp p_1.symm.measurable)
lemma p_71 {ψ : ℝ → ℂ} (hψ : AESM ψ volume) :
    AESM (fun x : ℝ =>
      ∫ w : ℝ, cE (-cI * (x : ℂ) * (w : ℂ)) * ψ w) volume :=
  ((by fun_prop : Continuous (fun q : ℝ × ℝ =>
    cE (-cI * (q.1 : ℂ) * (q.2 : ℂ)))).aestronglyMeasurable.mul
    hψ.comp_snd).integral_prod_right'
lemma p_72 {φ : E2 → ℝ} (hφ_sm : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hφ_cpt : HCS φ) :
    AESM (fun p : ℝ × ℝ => p_48 φ p.1 p.2) (volume.prod volume) := by
  have hm : Continuous (fun p : ℝ × ℝ => p_48 φ p.1 p.2) := by
    have heq : (fun p : ℝ × ℝ => p_48 φ p.1 p.2) =
        fun p : ℝ × ℝ => ∫ w : E2,
          cE (-cI * (inner ℝ (p_1.symm p) w : ℂ)) * (φ w : ℂ) := by
      ext ⟨x1, x2⟩; exact p_52 hφ_sm hφ_cpt x1 x2
    rw [heq]
    have hcont_symm : Continuous (fun p : ℝ × ℝ => p_1.symm p) := by
      let clm : ℝ × ℝ →L[ℝ] E2 := LinearMap.toContinuousLinearMap
        { toFun := fun p => p_1.symm p
          map_add' := fun p q => by ext i; fin_cases i <;> rfl
          map_smul' := fun r p => by ext i; fin_cases i <;> rfl }
      exact clm.continuous
    refine continuous_of_dominated (bound := fun w : E2 => ‖(φ w : ℂ)‖) ?_ ?_ ?_ ?_
    · intro p
      have hc : Continuous (fun w : E2 =>
          cE (-cI * (inner ℝ (p_1.symm p) w : ℂ)) * (φ w : ℂ)) := by
        fun_prop
      exact hc.aestronglyMeasurable
    · intro p; filter_upwards with w
      rw [nM]
      have h1 : ‖cE (-cI * (inner ℝ (p_1.symm p) w : ℂ))‖ = 1 := by
        have : -cI * (inner ℝ (p_1.symm p) w : ℂ) =
            ((-inner ℝ (p_1.symm p) w : ℝ) : ℂ) * cI := by push_cast; ring
        rw [this, Complex.norm_exp_ofReal_mul_I]
      rw [h1, one_mul]
    · exact (Continuous.integrable_of_hasCompactSupport (by fun_prop)
        (hφ_cpt.comp_left oZ)).norm
    · filter_upwards with w
      have h1 : Continuous (fun p : ℝ × ℝ => inner ℝ (p_1.symm p) w) :=
        (continuous_inner.comp (hcont_symm.prodMk continuous_const))
      fun_prop
  exact hm.aestronglyMeasurable
lemma p_73 {α : ℝ} {φ : E2 → ℝ} (hα1 : -1 / 2 < α) (hα2 : α < 1)
    (hφ_sm : ContDiff ℝ (⊤ : ℕ∞) φ) (hφ_cpt : HCS φ) :
    Integrable (fun p : ℝ × ℝ =>
      |p.1| ^ (-α / 2) * |p.2| ^ (-α / 2) * ‖p_48 φ p.1 p.2‖) (volume.prod volume) := by
  obtain ⟨C, hC, hdec⟩ := p_53 hφ_sm hφ_cpt 2
  have h1 : Integrable (fun x : ℝ => |x| ^ (-α / 2) * (1 + |x|) ^ (-2 : ℝ)) volume :=
    p_13 (by linarith) (by linarith)
  have hdom : Integrable (fun p : ℝ × ℝ =>
      C * ((|p.1| ^ (-α / 2) * (1 + |p.1|) ^ (-2 : ℝ)) *
        (|p.2| ^ (-α / 2) * (1 + |p.2|) ^ (-2 : ℝ)))) (volume.prod volume) :=
    (h1.mul_prod h1).const_mul C
  have hm : AESM (fun p : ℝ × ℝ =>
      |p.1| ^ (-α / 2) * |p.2| ^ (-α / 2) * ‖p_48 φ p.1 p.2‖) (volume.prod volume) :=
    (Measurable.aestronglyMeasurable (by measurability)).mul
      (p_72 hφ_sm hφ_cpt).norm
  refine hdom.mono' hm (eo fun p => ?_)
  rw [nON (by positivity)]
  have hd := hdec p.1 p.2
  simp only [Nat.cast_ofNat] at hd
  calc |p.1| ^ (-α / 2) * |p.2| ^ (-α / 2) * ‖p_48 φ p.1 p.2‖
      ≤ |p.1| ^ (-α / 2) * |p.2| ^ (-α / 2) *
          (C * (1 + |p.1|) ^ (-2 : ℝ) * (1 + |p.2|) ^ (-2 : ℝ)) := by gcongr
    _ = C * ((|p.1| ^ (-α / 2) * (1 + |p.1|) ^ (-2 : ℝ)) *
          (|p.2| ^ (-α / 2) * (1 + |p.2|) ^ (-2 : ℝ))) := by ring
lemma p_74 {α : ℝ} {φ : E2 → ℝ} (hα1 : -1 / 2 < α) (hα2 : α < 1)
    (hφ_sm : ContDiff ℝ (⊤ : ℕ∞) φ) (hφ_cpt : HCS φ) :
    Continuous (fun s : ℝ × ℝ => p_49 α φ s.1 s.2) := by
  have hint := p_73 hα1 hα2 hφ_sm hφ_cpt
  have hprod : ∀ s : ℝ × ℝ, p_49 α φ s.1 s.2 =
      ∫ p : ℝ × ℝ, ((|p.1| ^ (-α / 2) * |p.2| ^ (-α / 2) : ℝ) : ℂ) *
        (cE (cI * (s.1 : ℂ) * (p.1 : ℂ)) *
         cE (cI * (s.2 : ℂ) * (p.2 : ℂ)) * p_48 φ p.1 p.2) := by
    intro s
    have hI : Integrable (fun p : ℝ × ℝ =>
        ((|p.1| ^ (-α / 2) * |p.2| ^ (-α / 2) : ℝ) : ℂ) *
        (cE (cI * (s.1 : ℂ) * (p.1 : ℂ)) *
         cE (cI * (s.2 : ℂ) * (p.2 : ℂ)) * p_48 φ p.1 p.2))
        (volume.prod volume) := by
      refine hint.mono' ?_ (eo fun p => ?_)
      · exact (Measurable.aestronglyMeasurable (by measurability)).mul
          ((Measurable.aestronglyMeasurable (by measurability)).mul
            (p_72 hφ_sm hφ_cpt))
      · rw [nM, nM, nM, cnr, nON (by positivity),
          p_65, p_65, one_mul, one_mul]
    rw [p_49, ← integral_prod _ hI, ← Measure.volume_eq_prod]
  have heq : (fun s : ℝ × ℝ => p_49 α φ s.1 s.2) =
      fun s : ℝ × ℝ => ∫ p : ℝ × ℝ,
        ((|p.1| ^ (-α / 2) * |p.2| ^ (-α / 2) : ℝ) : ℂ) *
        (cE (cI * (s.1 : ℂ) * (p.1 : ℂ)) *
         cE (cI * (s.2 : ℂ) * (p.2 : ℂ)) * p_48 φ p.1 p.2) := by
    ext s; exact hprod s
  rw [heq]
  refine continuous_of_dominated (bound := fun p : ℝ × ℝ =>
      |p.1| ^ (-α / 2) * |p.2| ^ (-α / 2) * ‖p_48 φ p.1 p.2‖) ?_ ?_ hint ?_
  · intro s
    exact (Measurable.aestronglyMeasurable (by measurability)).mul
      ((Measurable.aestronglyMeasurable (by measurability)).mul
        (p_72 hφ_sm hφ_cpt))
  · intro s; filter_upwards with p
    rw [nM, nM, nM, cnr, nON (by positivity),
      p_65, p_65, one_mul, one_mul]
  · filter_upwards with p; fun_prop
lemma p_75 {α : ℝ} {φ : E2 → ℝ} (hα1 : -1 / 2 < α) (hα2 : α < 1)
    (hφ_sm : ContDiff ℝ (⊤ : ℕ∞) φ) (hφ_cpt : HCS φ) :
    (∃ K0 : ℝ, 0 ≤ K0 ∧ ∀ s1 s2 : ℝ, ‖p_49 α φ s1 s2‖ ≤ K0) ∧
    (∃ K1 : ℝ, 0 ≤ K1 ∧ ∀ s1 s1' s2 : ℝ,
      ‖p_49 α φ s1' s2 - p_49 α φ s1 s2‖ ≤ K1 * |s1' - s1|) := by
  have hint := p_73 hα1 hα2 hφ_sm hφ_cpt
  have hK0 : ∃ K0 : ℝ, 0 ≤ K0 ∧ ∀ s1 s2 : ℝ, ‖p_49 α φ s1 s2‖ ≤ K0 := by
    refine ⟨∫ p : ℝ × ℝ, |p.1| ^ (-α / 2) * |p.2| ^ (-α / 2) * ‖p_48 φ p.1 p.2‖,
      iNN (fun p => by positivity), fun s1 s2 => ?_⟩
    have hI : Integrable (fun p : ℝ × ℝ =>
        ((|p.1| ^ (-α / 2) * |p.2| ^ (-α / 2) : ℝ) : ℂ) *
        (cE (cI * (s1 : ℂ) * (p.1 : ℂ)) *
         cE (cI * (s2 : ℂ) * (p.2 : ℂ)) * p_48 φ p.1 p.2))
        (volume.prod volume) := by
      refine hint.mono' ((Measurable.aestronglyMeasurable (by measurability)).mul
        ((Measurable.aestronglyMeasurable (by measurability)).mul
          (p_72 hφ_sm hφ_cpt))) (eo fun p => ?_)
      rw [nM, nM, nM, cnr, nON (by positivity),
        p_65, p_65, one_mul, one_mul]
    rw [p_49, ← integral_prod _ hI, ← Measure.volume_eq_prod]
    refine (norm_integral_le_integral_norm _).trans_eq ?_
    refine ica (eo fun p => ?_)
    dsimp only
    rw [nM, nM, nM, cnr, nON (by positivity),
      p_65, p_65, one_mul, one_mul]
  have hK1 : ∃ K1 : ℝ, 0 ≤ K1 ∧ ∀ s1 s1' s2 : ℝ,
      ‖p_49 α φ s1' s2 - p_49 α φ s1 s2‖ ≤ K1 * |s1' - s1| := by
    obtain ⟨C, hC, hdec⟩ := p_53 hφ_sm hφ_cpt 4
    have h1a : Integrable (fun x : ℝ => |x| ^ (1 - α / 2) * (1 + |x|) ^ (-4 : ℝ)) volume :=
      p_13 (by linarith) (by linarith)
    have h1b : Integrable (fun x : ℝ => |x| ^ (-α / 2) * (1 + |x|) ^ (-4 : ℝ)) volume :=
      p_13 (by linarith) (by linarith)
    have hdom : Integrable (fun p : ℝ × ℝ =>
        C * ((|p.1| ^ (1 - α / 2) * (1 + |p.1|) ^ (-4 : ℝ)) *
          (|p.2| ^ (-α / 2) * (1 + |p.2|) ^ (-4 : ℝ)))) (volume.prod volume) :=
      (h1a.mul_prod h1b).const_mul C
    refine ⟨∫ p : ℝ × ℝ, C * ((|p.1| ^ (1 - α / 2) * (1 + |p.1|) ^ (-4 : ℝ)) *
        (|p.2| ^ (-α / 2) * (1 + |p.2|) ^ (-4 : ℝ))),
      iNN (fun p => by positivity), fun s1 s1' s2 => ?_⟩
    have hI : ∀ s : ℝ, Integrable (fun p : ℝ × ℝ =>
        ((|p.1| ^ (-α / 2) * |p.2| ^ (-α / 2) : ℝ) : ℂ) *
        (cE (cI * (s : ℂ) * (p.1 : ℂ)) *
         cE (cI * (s2 : ℂ) * (p.2 : ℂ)) * p_48 φ p.1 p.2))
        (volume.prod volume) := fun s => by
      refine hint.mono' ((Measurable.aestronglyMeasurable (by measurability)).mul
        ((Measurable.aestronglyMeasurable (by measurability)).mul
          (p_72 hφ_sm hφ_cpt))) (eo fun p => ?_)
      rw [nM, nM, nM, cnr, nON (by positivity),
        p_65, p_65, one_mul, one_mul]
    rw [p_49, p_49, ← integral_prod _ (hI s1'), ← integral_prod _ (hI s1),
      ← integral_sub (hI s1') (hI s1)]
    refine (norm_integral_le_integral_norm _).trans ?_
    rw [← integral_mul_const]
    refine iMA ((hI s1').sub (hI s1)).norm (hdom.mul_const _) ?_
    filter_upwards with p
    have hrew : ((|p.1| ^ (-α / 2) * |p.2| ^ (-α / 2) : ℝ) : ℂ) *
          (cE (cI * (s1' : ℂ) * (p.1 : ℂ)) *
           cE (cI * (s2 : ℂ) * (p.2 : ℂ)) * p_48 φ p.1 p.2) -
        ((|p.1| ^ (-α / 2) * |p.2| ^ (-α / 2) : ℝ) : ℂ) *
          (cE (cI * (s1 : ℂ) * (p.1 : ℂ)) *
           cE (cI * (s2 : ℂ) * (p.2 : ℂ)) * p_48 φ p.1 p.2) =
        ((|p.1| ^ (-α / 2) * |p.2| ^ (-α / 2) : ℝ) : ℂ) *
          (cE (cI * (s1' : ℂ) * (p.1 : ℂ)) -
            cE (cI * (s1 : ℂ) * (p.1 : ℂ))) *
          cE (cI * (s2 : ℂ) * (p.2 : ℂ)) * p_48 φ p.1 p.2 := by ring
    rw [hrew, nM, nM, nM, cnr, nON (by positivity),
      p_65, mul_one]
    have hd := hdec p.1 p.2
    simp only [Nat.cast_ofNat] at hd
    have hexp := p_54 p.1 s1' s1
    have hpow : |p.1| ^ (-α / 2) * |p.1| = |p.1| ^ (1 - α / 2) := by
      by_cases hp1 : p.1 = 0
      · rw [hp1, abs_zero, mZ, zero_rpow (by linarith)]
      · calc |p.1| ^ (-α / 2) * |p.1|
            = |p.1| ^ (-α / 2) * |p.1| ^ (1 : ℝ) := by rw [rpow_one]
          _ = |p.1| ^ (-α / 2 + 1) := (rpa (abs_pos.mpr hp1) _ _).symm
          _ = |p.1| ^ (1 - α / 2) := by congr 1; ring
    calc |p.1| ^ (-α / 2) * |p.2| ^ (-α / 2) *
          ‖cE (cI * (s1' : ℂ) * (p.1 : ℂ)) -
            cE (cI * (s1 : ℂ) * (p.1 : ℂ))‖ * ‖p_48 φ p.1 p.2‖
        ≤ |p.1| ^ (-α / 2) * |p.2| ^ (-α / 2) * (|p.1| * |s1' - s1|) *
            (C * (1 + |p.1|) ^ (-4 : ℝ) * (1 + |p.2|) ^ (-4 : ℝ)) := by gcongr
      _ = C * (((|p.1| ^ (-α / 2) * |p.1|) * (1 + |p.1|) ^ (-4 : ℝ)) *
            (|p.2| ^ (-α / 2) * (1 + |p.2|) ^ (-4 : ℝ))) * |s1' - s1| := by ring
      _ = C * ((|p.1| ^ (1 - α / 2) * (1 + |p.1|) ^ (-4 : ℝ)) *
            (|p.2| ^ (-α / 2) * (1 + |p.2|) ^ (-4 : ℝ))) * |s1' - s1| := by rw [hpow]
  exact ⟨hK0, hK1⟩
lemma p_76 {t α : ℝ} {φ : E2 → ℝ} (ht : 0 < t) (hα1 : -1 / 2 < α)
    (hα2 : α < 1) (hφ_sm : ContDiff ℝ (⊤ : ℕ∞) φ) (hφ_cpt : HCS φ) (u : ℝ) :
    ∫ ξ : ℝ, cE (-cI * (u : ℂ) * (ξ : ℂ)) * p_50 t α φ ξ =
      ∫ x1 : ℝ, ∫ x2 : ℝ,
        ((|x1| ^ (-α / 2) * |x2| ^ (-α / 2) : ℝ) : ℂ) *
          (p_6 t (x1 - u) * p_6 t (x2 + u)) * p_48 φ x1 x2 := by
  have hkc := p_74 hα1 hα2 hφ_sm hφ_cpt
  obtain ⟨⟨K0, hK0_nn, hK0⟩, _⟩ := p_75 hα1 hα2 hφ_sm hφ_cpt
  have hprod_ξv : Integrable (fun q : ℝ × ℝ =>
      cE (-cI * (u : ℂ) * (q.1 : ℂ)) *
        ((Ioo 0 t).indicator (fun _ => (1 : ℂ)) (q.2 + q.1) *
         (Ioo 0 t).indicator (fun _ => (1 : ℂ)) q.2 * p_49 α φ (q.2 + q.1) q.2))
      (volume.prod volume) := by
    have hdom : Integrable (fun q : ℝ × ℝ =>
        K0 * ((Ioo (-t) t).indicator (fun _ => (1 : ℝ)) q.1 *
          (Ioo 0 t).indicator (fun _ => (1 : ℝ)) q.2)) (volume.prod volume) := by
      have h1 : Integrable ((Ioo (-t) t).indicator (fun _ => (1 : ℝ))) volume :=
        (iOC (by rw [volume_Ioo]; exact eLT.ne)).integrable_indicator
          mIoo
      have h2 : Integrable ((Ioo 0 t).indicator (fun _ => (1 : ℝ))) volume :=
        (iOC (by rw [volume_Ioo]; exact eLT.ne)).integrable_indicator
          mIoo
      exact (h1.mul_prod h2).const_mul K0
    have hm : AESM (fun q : ℝ × ℝ =>
        cE (-cI * (u : ℂ) * (q.1 : ℂ)) *
          ((Ioo 0 t).indicator (fun _ => (1 : ℂ)) (q.2 + q.1) *
           (Ioo 0 t).indicator (fun _ => (1 : ℂ)) q.2 * p_49 α φ (q.2 + q.1) q.2))
        (volume.prod volume) := by
      refine (Measurable.aestronglyMeasurable (by measurability)).mul ?_
      refine ((Measurable.aestronglyMeasurable ?_).mul
        (Measurable.aestronglyMeasurable ?_)).mul ?_
      · exact (mc.indicator mIoo).comp (ms.add mf)
      · exact (mc.indicator mIoo).comp ms
      · exact (hkc.comp ((continuous_snd.add continuous_fst).prodMk
          continuous_snd)).aestronglyMeasurable
    refine hdom.mono' hm (eo fun ⟨ξ, v⟩ => ?_)
    dsimp only
    by_cases hv : v ∈ Ioo 0 t
    · by_cases hvξ : v + ξ ∈ Ioo 0 t
      · have hξ : ξ ∈ Ioo (-t) t := ⟨by linarith [hv.2, hvξ.1], by linarith [hv.1, hvξ.2]⟩
        rw [iom hvξ, iom hv, iom hξ,
          iom hv, one_mul, one_mul, one_mul, mul_one, nM,
          p_66, one_mul]
        exact hK0 (v + ξ) v
      · rw [ion hvξ, zM, zM, mZ, nZ]
        exact mNN hK0_nn (mNN (inn (fun _ _ => zL1) _)
          (inn (fun _ _ => zL1) _))
    · rw [ion hv, mZ, zM, mZ, nZ]
      exact mNN hK0_nn (mNN (inn (fun _ _ => zL1) _)
        (inn (fun _ _ => zL1) _))
  have hStep1 : ∫ ξ : ℝ, cE (-cI * (u : ℂ) * (ξ : ℂ)) * p_50 t α φ ξ =
      ∫ s1 in Ioo 0 t, ∫ s2 in Ioo 0 t,
        cE (-cI * (u : ℂ) * ((s1 - s2 : ℝ) : ℂ)) * p_49 α φ s1 s2 := by
    have hpull : ∫ ξ : ℝ, cE (-cI * (u : ℂ) * (ξ : ℂ)) * p_50 t α φ ξ =
        ∫ ξ : ℝ, ∫ v : ℝ, cE (-cI * (u : ℂ) * (ξ : ℂ)) *
          ((Ioo 0 t).indicator (fun _ => (1 : ℂ)) (v + ξ) *
           (Ioo 0 t).indicator (fun _ => (1 : ℂ)) v * p_49 α φ (v + ξ) v) := by
      refine ica (eo fun ξ => ?_)
      dsimp only [p_50]; rw [icm]
    rw [hpull, iIS hprod_ξv]
    have hshift : ∀ v : ℝ,
        ∫ ξ : ℝ, cE (-cI * (u : ℂ) * (ξ : ℂ)) *
          ((Ioo 0 t).indicator (fun _ => (1 : ℂ)) (v + ξ) *
           (Ioo 0 t).indicator (fun _ => (1 : ℂ)) v * p_49 α φ (v + ξ) v) =
        (Ioo 0 t).indicator (fun s2 =>
          ∫ s1 in Ioo 0 t,
            cE (-cI * (u : ℂ) * ((s1 - s2 : ℝ) : ℂ)) * p_49 α φ s1 s2) v := by
      intro v
      by_cases hv : v ∈ Ioo 0 t
      · rw [iom hv, iom hv]
        have heq := integral_add_left_eq_self (μ := (volume : Measure ℝ)) (fun s1 : ℝ =>
          (Ioo 0 t).indicator (fun s =>
            cE (-cI * (u : ℂ) * ((s - v : ℝ) : ℂ)) * p_49 α φ s v) s1) v
        rw [iInd mIoo] at heq
        rw [← heq]
        refine ica (eo fun ξ => ?_)
        dsimp only
        by_cases hvξ : v + ξ ∈ Ioo 0 t
        · rw [iom hvξ, iom hvξ,
            mul_one, one_mul, show v + ξ - v = ξ by ring]
        · rw [ion hvξ, ion hvξ, zM, zM, mZ]
      · simp only [ion hv, mZ, zM, iZr]
    simp_rw [hshift]
    rw [iInd mIoo]
    have hprod_s : Integrable (fun q : ℝ × ℝ =>
        cE (-cI * (u : ℂ) * ((q.2 - q.1 : ℝ) : ℂ)) * p_49 α φ q.2 q.1)
        ((volume.restrict (Ioo 0 t)).prod (volume.restrict (Ioo 0 t))) := by
      have : IsFiniteMeasure (volume.restrict (Ioo 0 t)) :=
        ⟨by rw [Measure.restrict_apply_univ, volume_Ioo]; exact eLT⟩
      refine (integrable_const K0).mono' ?_ (eo fun q => ?_)
      · exact ((Measurable.aestronglyMeasurable (by measurability)).mul
          (hkc.comp (continuous_snd.prodMk continuous_fst)).aestronglyMeasurable)
      · rw [nM, p_66, one_mul]; exact hK0 q.2 q.1
    exact iIS hprod_s
  have hint_x := p_73 hα1 hα2 hφ_sm hφ_cpt
  have hprod_sx : Integrable (fun qp : (ℝ × ℝ) × (ℝ × ℝ) =>
      cE (-cI * (u : ℂ) * ((qp.1.1 - qp.1.2 : ℝ) : ℂ)) *
        (((|qp.2.1| ^ (-α / 2) * |qp.2.2| ^ (-α / 2) : ℝ) : ℂ) *
          (cE (cI * (qp.1.1 : ℂ) * (qp.2.1 : ℂ)) *
           cE (cI * (qp.1.2 : ℂ) * (qp.2.2 : ℂ)) * p_48 φ qp.2.1 qp.2.2)))
      (((volume.restrict (Ioo 0 t)).prod (volume.restrict (Ioo 0 t))).prod
        (volume.prod volume)) := by
    have : IsFiniteMeasure (volume.restrict (Ioo 0 t)) :=
      ⟨by rw [Measure.restrict_apply_univ, volume_Ioo]; exact eLT⟩
    have hdom : Integrable (fun qp : (ℝ × ℝ) × (ℝ × ℝ) =>
        (1 : ℝ) * (|qp.2.1| ^ (-α / 2) * |qp.2.2| ^ (-α / 2) * ‖p_48 φ qp.2.1 qp.2.2‖))
        (((volume.restrict (Ioo 0 t)).prod (volume.restrict (Ioo 0 t))).prod
          (volume.prod volume)) :=
      (integrable_const (1 : ℝ)).mul_prod hint_x
    have hm : AESM (fun qp : (ℝ × ℝ) × (ℝ × ℝ) =>
        cE (-cI * (u : ℂ) * ((qp.1.1 - qp.1.2 : ℝ) : ℂ)) *
          (((|qp.2.1| ^ (-α / 2) * |qp.2.2| ^ (-α / 2) : ℝ) : ℂ) *
            (cE (cI * (qp.1.1 : ℂ) * (qp.2.1 : ℂ)) *
             cE (cI * (qp.1.2 : ℂ) * (qp.2.2 : ℂ)) * p_48 φ qp.2.1 qp.2.2)))
        (((volume.restrict (Ioo 0 t)).prod (volume.restrict (Ioo 0 t))).prod
          (volume.prod volume)) := by
      refine (Measurable.aestronglyMeasurable (by measurability)).mul ?_
      refine (Measurable.aestronglyMeasurable (by measurability)).mul ?_
      refine (Measurable.aestronglyMeasurable (by measurability)).mul ?_
      exact (p_72 hφ_sm hφ_cpt).comp_snd
    refine hdom.mono' hm (eo fun ⟨⟨s1, s2⟩, ⟨x1, x2⟩⟩ => ?_)
    dsimp only
    rw [nM, nM, nM, nM, cnr, nON (by positivity),
      p_66, p_65, p_65, one_mul, one_mul, one_mul, one_mul]
  have hStep2 : ∫ s1 in Ioo 0 t, ∫ s2 in Ioo 0 t,
        cE (-cI * (u : ℂ) * ((s1 - s2 : ℝ) : ℂ)) * p_49 α φ s1 s2 =
      ∫ x1 : ℝ, ∫ x2 : ℝ,
        ((|x1| ^ (-α / 2) * |x2| ^ (-α / 2) : ℝ) : ℂ) *
          (p_63 t (x1 - u) * p_63 t (x2 + u)) * p_48 φ x1 x2 := by
    have hL : ∫ s1 in Ioo 0 t, ∫ s2 in Ioo 0 t,
          cE (-cI * (u : ℂ) * ((s1 - s2 : ℝ) : ℂ)) * p_49 α φ s1 s2 =
        ∫ s : ℝ × ℝ, (∫ p : ℝ × ℝ,
          cE (-cI * (u : ℂ) * ((s.1 - s.2 : ℝ) : ℂ)) *
            (((|p.1| ^ (-α / 2) * |p.2| ^ (-α / 2) : ℝ) : ℂ) *
              (cE (cI * (s.1 : ℂ) * (p.1 : ℂ)) *
               cE (cI * (s.2 : ℂ) * (p.2 : ℂ)) * p_48 φ p.1 p.2)) ∂(volume.prod volume))
          ∂((volume.restrict (Ioo 0 t)).prod (volume.restrict (Ioo 0 t))) := by
      have hint_s : Integrable (fun s : ℝ × ℝ =>
          cE (-cI * (u : ℂ) * ((s.1 - s.2 : ℝ) : ℂ)) * p_49 α φ s.1 s.2)
          ((volume.restrict (Ioo 0 t)).prod (volume.restrict (Ioo 0 t))) := by
        have : IsFiniteMeasure (volume.restrict (Ioo 0 t)) :=
          ⟨by rw [Measure.restrict_apply_univ, volume_Ioo]; exact eLT⟩
        refine (integrable_const K0).mono'
          ((Measurable.aestronglyMeasurable (by measurability)).mul hkc.aestronglyMeasurable)
          (eo fun s => ?_)
        rw [nM, p_66, one_mul]; exact hK0 s.1 s.2
      rw [← integral_prod _ hint_s]
      refine ica (eo fun s => ?_)
      rcases s with ⟨s1, s2⟩
      dsimp only [p_49]
      have hIx : Integrable (fun p : ℝ × ℝ =>
          ((|p.1| ^ (-α / 2) * |p.2| ^ (-α / 2) : ℝ) : ℂ) *
          (cE (cI * (s1 : ℂ) * (p.1 : ℂ)) *
           cE (cI * (s2 : ℂ) * (p.2 : ℂ)) * p_48 φ p.1 p.2))
          (volume.prod volume) := by
        refine hint_x.mono' ((Measurable.aestronglyMeasurable (by measurability)).mul
          ((Measurable.aestronglyMeasurable (by measurability)).mul
            (p_72 hφ_sm hφ_cpt))) (eo fun p => ?_)
        rw [nM, nM, nM, cnr, nON (by positivity),
          p_65, p_65, one_mul, one_mul]
      rw [← integral_prod _ hIx, icm]
    rw [hL, iIS hprod_sx]
    have hR_int : Integrable (fun p : ℝ × ℝ =>
        ((|p.1| ^ (-α / 2) * |p.2| ^ (-α / 2) : ℝ) : ℂ) *
          (p_63 t (p.1 - u) * p_63 t (p.2 + u)) * p_48 φ p.1 p.2) (volume.prod volume) := by
      refine (hint_x.const_mul (t * t)).mono' ?_ (eo fun ⟨x1, x2⟩ => ?_)
      · have hsinc_meas : Measurable (fun y : ℝ => p_63 t y) := by
          have hc : Continuous (fun y : ℝ => p_63 t y) := by
            refine continuous_of_dominated (bound := fun _ : ℝ => (1 : ℝ)) ?_ ?_ ?_ ?_
            · intro y; exact (by fun_prop : Continuous (fun s : ℝ =>
                cE (cI * (s : ℂ) * (y : ℂ)))).aestronglyMeasurable
            · intro y; filter_upwards with s; rw [p_65]
            · exact iOC (by rw [volume_Ioo]; exact eLT.ne)
            · filter_upwards with s; fun_prop
          exact hc.measurable
        exact ((Measurable.aestronglyMeasurable (by measurability)).mul
          ((hsinc_meas.comp (mf.sub mc)).mul
            (hsinc_meas.comp (ms.add mc))).aestronglyMeasurable).mul
          (p_72 hφ_sm hφ_cpt)
      · dsimp only
        have hsb : ∀ y : ℝ, ‖p_63 t y‖ ≤ t := fun y => by
          refine (norm_integral_le_integral_norm _).trans ?_
          have h1 : ∫ s in Ioo 0 t, ‖cE (cI * (s : ℂ) * (y : ℂ))‖ =
              ∫ _ in Ioo 0 t, (1 : ℝ) :=
            sICF mIoo fun s _ => p_65 s y
          rw [h1, setIntegral_const, smul_eq_mul, mul_one, Measure.real_def, volume_Ioo,
            sub_zero, eTR ht.le]
        rw [nM, nM, nM, cnr, nON (by positivity)]
        calc |x1| ^ (-α / 2) * |x2| ^ (-α / 2) * (‖p_63 t (x1 - u)‖ * ‖p_63 t (x2 + u)‖) *
              ‖p_48 φ x1 x2‖
            ≤ |x1| ^ (-α / 2) * |x2| ^ (-α / 2) * (t * t) * ‖p_48 φ x1 x2‖ := by
              gcongr; exact hsb _; exact hsb _
          _ = t * t * (|x1| ^ (-α / 2) * |x2| ^ (-α / 2) * ‖p_48 φ x1 x2‖) := by ring
    rw [← integral_prod _ hR_int]
    refine ica (eo fun ⟨x1, x2⟩ => ?_)
    dsimp only
    have hfactor : ∀ s : ℝ × ℝ,
        cE (-cI * (u : ℂ) * ((s.1 - s.2 : ℝ) : ℂ)) *
          (((|x1| ^ (-α / 2) * |x2| ^ (-α / 2) : ℝ) : ℂ) *
            (cE (cI * (s.1 : ℂ) * (x1 : ℂ)) *
             cE (cI * (s.2 : ℂ) * (x2 : ℂ)) * p_48 φ x1 x2)) =
        (((|x1| ^ (-α / 2) * |x2| ^ (-α / 2) : ℝ) : ℂ) * p_48 φ x1 x2) *
          (cE (cI * (s.1 : ℂ) * ((x1 - u : ℝ) : ℂ)) *
           cE (cI * (s.2 : ℂ) * ((x2 + u : ℝ) : ℂ))) := by
      intro ⟨s1, s2⟩
      have he : cE (-cI * (u : ℂ) * ((s1 - s2 : ℝ) : ℂ)) *
          (cE (cI * (s1 : ℂ) * (x1 : ℂ)) *
           cE (cI * (s2 : ℂ) * (x2 : ℂ))) =
          cE (cI * (s1 : ℂ) * ((x1 - u : ℝ) : ℂ)) *
           cE (cI * (s2 : ℂ) * ((x2 + u : ℝ) : ℂ)) := by
        rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
        congr 1; push_cast; ring
      calc cE (-cI * (u : ℂ) * ((s1 - s2 : ℝ) : ℂ)) *
            (((|x1| ^ (-α / 2) * |x2| ^ (-α / 2) : ℝ) : ℂ) *
              (cE (cI * (s1 : ℂ) * (x1 : ℂ)) *
               cE (cI * (s2 : ℂ) * (x2 : ℂ)) * p_48 φ x1 x2))
          = (((|x1| ^ (-α / 2) * |x2| ^ (-α / 2) : ℝ) : ℂ) * p_48 φ x1 x2) *
              (cE (-cI * (u : ℂ) * ((s1 - s2 : ℝ) : ℂ)) *
                (cE (cI * (s1 : ℂ) * (x1 : ℂ)) *
                 cE (cI * (s2 : ℂ) * (x2 : ℂ)))) := by ring
        _ = (((|x1| ^ (-α / 2) * |x2| ^ (-α / 2) : ℝ) : ℂ) * p_48 φ x1 x2) *
              (cE (cI * (s1 : ℂ) * ((x1 - u : ℝ) : ℂ)) *
               cE (cI * (s2 : ℂ) * ((x2 + u : ℝ) : ℂ))) := by rw [he]
    simp_rw [hfactor, icm]
    rw [iPM
      (f := fun s1 : ℝ => cE (cI * (s1 : ℂ) * ((x1 - u : ℝ) : ℂ)))
      (g := fun s2 : ℝ => cE (cI * (s2 : ℂ) * ((x2 + u : ℝ) : ℂ)))]
    dsimp only [p_63]; ring
  rw [hStep1, hStep2]
  refine ica ?_
  filter_upwards [p_64 u] with x1 hx1
  refine ica ?_
  filter_upwards [p_64 (-u)] with x2 hx2
  have h1 : p_6 t (x1 - u) = p_63 t (x1 - u) :=
    p_7 ht (sub_ne_zero.mpr hx1)
  have h2 : p_6 t (x2 + u) = p_63 t (x2 + u) :=
    p_7 ht (fun h => hx2 (by linarith))
  rw [h1, h2]
lemma p_77 {t α : ℝ} {φ : E2 → ℝ} (ht : 0 < t) (hα1 : -1 / 2 < α)
    (hα2 : α < 1) (hφ_sm : ContDiff ℝ (⊤ : ℕ∞) φ) (hφ_cpt : HCS φ) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : ℝ,
      ‖∫ ξ : ℝ, cE (-cI * (u : ℂ) * (ξ : ℂ)) * p_50 t α φ ξ‖ ≤
        C * (1 + |u|) ^ (-2 : ℝ) := by
  obtain ⟨C4, hC4, hdec⟩ := p_53 hφ_sm hφ_cpt 4
  set A := t + 2
  have hA : 0 < A := by linarith
  have h1 : Integrable (fun x : ℝ => |x| ^ (-α / 2) * (1 + |x|) ^ (-3 : ℝ)) volume :=
    p_13 (by linarith) (by linarith)
  set I1 := ∫ x : ℝ, |x| ^ (-α / 2) * (1 + |x|) ^ (-3 : ℝ)
  have hI1_nn : 0 ≤ I1 := iNN (fun x => by positivity)
  refine ⟨C4 * A ^ 2 * I1 ^ 2 + 1, by positivity, fun u => ?_⟩
  rw [p_76 ht hα1 hα2 hφ_sm hφ_cpt u]
  have hdom : Integrable (fun p : ℝ × ℝ =>
      (C4 * A ^ 2 * (1 + |u|) ^ (-2 : ℝ)) *
        ((|p.1| ^ (-α / 2) * (1 + |p.1|) ^ (-3 : ℝ)) *
          (|p.2| ^ (-α / 2) * (1 + |p.2|) ^ (-3 : ℝ)))) (volume.prod volume) :=
    (h1.mul_prod h1).const_mul _
  have hI : Integrable (fun p : ℝ × ℝ =>
      ((|p.1| ^ (-α / 2) * |p.2| ^ (-α / 2) : ℝ) : ℂ) *
        (p_6 t (p.1 - u) * p_6 t (p.2 + u)) * p_48 φ p.1 p.2) (volume.prod volume) := by
    refine hdom.mono' ?_ (eo fun ⟨x1, x2⟩ => ?_)
    · have hrm : Measurable (fun y : ℝ => p_6 t y) := by
        dsimp only [p_6]; measurability
      exact ((Measurable.aestronglyMeasurable (by measurability)).mul
        ((hrm.comp (mf.sub mc)).mul
          (hrm.comp (ms.add mc))).aestronglyMeasurable).mul
        (p_72 hφ_sm hφ_cpt)
    · dsimp only
      rw [nM, nM, nM, cnr, nON (by positivity)]
      have hr1 := p_8 (y := x1 - u) ht
      have hr2 := p_8 (y := x2 + u) ht
      have hd := hdec x1 x2
      simp only [Nat.cast_ofNat] at hd
      have hinv := p_69 x1 x2 (-u)
      rw [abs_neg, show x1 + -u = x1 - u by ring, show x2 - -u = x2 + u by ring] at hinv
      have hpow1 : (1 + |x1|) * (1 + |x1|) ^ (-4 : ℝ) = (1 + |x1|) ^ (-3 : ℝ) := by
        have hp : 0 < 1 + |x1| := by positivity
        calc (1 + |x1|) * (1 + |x1|) ^ (-4 : ℝ)
            = (1 + |x1|) ^ (1 : ℝ) * (1 + |x1|) ^ (-4 : ℝ) := by rw [rpow_one]
          _ = (1 + |x1|) ^ ((1 : ℝ) + (-4 : ℝ)) := (rpa hp _ _).symm
          _ = (1 + |x1|) ^ (-3 : ℝ) := by norm_num
      have hpow2 : (1 + |x2|) * (1 + |x2|) ^ (-4 : ℝ) = (1 + |x2|) ^ (-3 : ℝ) := by
        have hp : 0 < 1 + |x2| := by positivity
        calc (1 + |x2|) * (1 + |x2|) ^ (-4 : ℝ)
            = (1 + |x2|) ^ (1 : ℝ) * (1 + |x2|) ^ (-4 : ℝ) := by rw [rpow_one]
          _ = (1 + |x2|) ^ ((1 : ℝ) + (-4 : ℝ)) := (rpa hp _ _).symm
          _ = (1 + |x2|) ^ (-3 : ℝ) := by norm_num
      calc |x1| ^ (-α / 2) * |x2| ^ (-α / 2) * (‖p_6 t (x1 - u)‖ * ‖p_6 t (x2 + u)‖) *
            ‖p_48 φ x1 x2‖
          ≤ |x1| ^ (-α / 2) * |x2| ^ (-α / 2) * ((A / (1 + |x1 - u|)) * (A / (1 + |x2 + u|))) *
              (C4 * (1 + |x1|) ^ (-4 : ℝ) * (1 + |x2|) ^ (-4 : ℝ)) := by gcongr
        _ = C4 * A ^ 2 * |x1| ^ (-α / 2) * |x2| ^ (-α / 2) *
              ((1 + |x1 - u|)⁻¹ * (1 + |x2 + u|)⁻¹) *
              ((1 + |x1|) ^ (-4 : ℝ) * (1 + |x2|) ^ (-4 : ℝ)) := by
            simp only [div_eq_mul_inv]; ring
        _ ≤ C4 * A ^ 2 * |x1| ^ (-α / 2) * |x2| ^ (-α / 2) *
              ((1 + |x1|) * (1 + |x2|) * (1 + |u|) ^ (-2 : ℝ)) *
              ((1 + |x1|) ^ (-4 : ℝ) * (1 + |x2|) ^ (-4 : ℝ)) := by gcongr
        _ = (C4 * A ^ 2 * (1 + |u|) ^ (-2 : ℝ)) *
              ((|x1| ^ (-α / 2) * ((1 + |x1|) * (1 + |x1|) ^ (-4 : ℝ))) *
                (|x2| ^ (-α / 2) * ((1 + |x2|) * (1 + |x2|) ^ (-4 : ℝ)))) := by ring
        _ = (C4 * A ^ 2 * (1 + |u|) ^ (-2 : ℝ)) *
              ((|x1| ^ (-α / 2) * (1 + |x1|) ^ (-3 : ℝ)) *
                (|x2| ^ (-α / 2) * (1 + |x2|) ^ (-3 : ℝ))) := by rw [hpow1, hpow2]
  rw [← integral_prod _ hI]
  have hle : ‖∫ p : ℝ × ℝ,
        ((|p.1| ^ (-α / 2) * |p.2| ^ (-α / 2) : ℝ) : ℂ) *
          (p_6 t (p.1 - u) * p_6 t (p.2 + u)) * p_48 φ p.1 p.2 ∂(volume.prod volume)‖ ≤
      ∫ p : ℝ × ℝ, (C4 * A ^ 2 * (1 + |u|) ^ (-2 : ℝ)) *
        ((|p.1| ^ (-α / 2) * (1 + |p.1|) ^ (-3 : ℝ)) *
          (|p.2| ^ (-α / 2) * (1 + |p.2|) ^ (-3 : ℝ))) ∂(volume.prod volume) := by
    refine (norm_integral_le_integral_norm _).trans (iMA hI.norm hdom ?_)
    filter_upwards with ⟨x1, x2⟩
    dsimp only
    rw [nM, nM, nM, cnr, nON (by positivity)]
    have hr1 := p_8 (y := x1 - u) ht
    have hr2 := p_8 (y := x2 + u) ht
    have hd := hdec x1 x2
    simp only [Nat.cast_ofNat] at hd
    have hinv := p_69 x1 x2 (-u)
    rw [abs_neg, show x1 + -u = x1 - u by ring, show x2 - -u = x2 + u by ring] at hinv
    have hpow1 : (1 + |x1|) * (1 + |x1|) ^ (-4 : ℝ) = (1 + |x1|) ^ (-3 : ℝ) := by
      have hp : 0 < 1 + |x1| := by positivity
      calc (1 + |x1|) * (1 + |x1|) ^ (-4 : ℝ)
          = (1 + |x1|) ^ (1 : ℝ) * (1 + |x1|) ^ (-4 : ℝ) := by rw [rpow_one]
        _ = (1 + |x1|) ^ ((1 : ℝ) + (-4 : ℝ)) := (rpa hp _ _).symm
        _ = (1 + |x1|) ^ (-3 : ℝ) := by norm_num
    have hpow2 : (1 + |x2|) * (1 + |x2|) ^ (-4 : ℝ) = (1 + |x2|) ^ (-3 : ℝ) := by
      have hp : 0 < 1 + |x2| := by positivity
      calc (1 + |x2|) * (1 + |x2|) ^ (-4 : ℝ)
          = (1 + |x2|) ^ (1 : ℝ) * (1 + |x2|) ^ (-4 : ℝ) := by rw [rpow_one]
        _ = (1 + |x2|) ^ ((1 : ℝ) + (-4 : ℝ)) := (rpa hp _ _).symm
        _ = (1 + |x2|) ^ (-3 : ℝ) := by norm_num
    calc |x1| ^ (-α / 2) * |x2| ^ (-α / 2) * (‖p_6 t (x1 - u)‖ * ‖p_6 t (x2 + u)‖) *
          ‖p_48 φ x1 x2‖
        ≤ |x1| ^ (-α / 2) * |x2| ^ (-α / 2) * ((A / (1 + |x1 - u|)) * (A / (1 + |x2 + u|))) *
            (C4 * (1 + |x1|) ^ (-4 : ℝ) * (1 + |x2|) ^ (-4 : ℝ)) := by gcongr
      _ = C4 * A ^ 2 * |x1| ^ (-α / 2) * |x2| ^ (-α / 2) *
            ((1 + |x1 - u|)⁻¹ * (1 + |x2 + u|)⁻¹) *
            ((1 + |x1|) ^ (-4 : ℝ) * (1 + |x2|) ^ (-4 : ℝ)) := by
          simp only [div_eq_mul_inv]; ring
      _ ≤ C4 * A ^ 2 * |x1| ^ (-α / 2) * |x2| ^ (-α / 2) *
            ((1 + |x1|) * (1 + |x2|) * (1 + |u|) ^ (-2 : ℝ)) *
            ((1 + |x1|) ^ (-4 : ℝ) * (1 + |x2|) ^ (-4 : ℝ)) := by gcongr
      _ = (C4 * A ^ 2 * (1 + |u|) ^ (-2 : ℝ)) *
            ((|x1| ^ (-α / 2) * ((1 + |x1|) * (1 + |x1|) ^ (-4 : ℝ))) *
              (|x2| ^ (-α / 2) * ((1 + |x2|) * (1 + |x2|) ^ (-4 : ℝ)))) := by ring
      _ = (C4 * A ^ 2 * (1 + |u|) ^ (-2 : ℝ)) *
            ((|x1| ^ (-α / 2) * (1 + |x1|) ^ (-3 : ℝ)) *
              (|x2| ^ (-α / 2) * (1 + |x2|) ^ (-3 : ℝ))) := by rw [hpow1, hpow2]
  rw [icm,
    iPM (f := fun x : ℝ => |x| ^ (-α / 2) *
    (1 + |x|) ^ (-3 : ℝ)) (g := fun x : ℝ => |x| ^ (-α / 2) * (1 + |x|) ^ (-3 : ℝ))] at hle
  calc ‖∫ p : ℝ × ℝ,
        ((|p.1| ^ (-α / 2) * |p.2| ^ (-α / 2) : ℝ) : ℂ) *
          (p_6 t (p.1 - u) * p_6 t (p.2 + u)) * p_48 φ p.1 p.2 ∂(volume.prod volume)‖
      ≤ C4 * A ^ 2 * (1 + |u|) ^ (-2 : ℝ) * (I1 * I1) := hle
    _ = (C4 * A ^ 2 * I1 ^ 2) * (1 + |u|) ^ (-2 : ℝ) := by ring
    _ ≤ (C4 * A ^ 2 * I1 ^ 2 + 1) * (1 + |u|) ^ (-2 : ℝ) := by
        gcongr; linarith
lemma p_78 {t α β : ℝ} {φ : E2 → ℝ} (ht : 0 < t) (hα1 : -1 / 2 < α) (hα2 : α < 1)
    (hβ1 : -1 / 2 < β) (hβ2 : β < 1) (hφ_sm : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hφ_cpt : HCS φ) :
    ∫ x : E2, targetFn t α β x *
        (∫ w : E2, cE (-cI * (inner ℝ x w : ℂ)) * (φ w : ℂ)) =
      ∫ u : ℝ, ((|u| ^ (-β) : ℝ) : ℂ) *
        (∫ ξ : ℝ, cE (-cI * (u : ℂ) * (ξ : ℂ)) * p_50 t α φ ξ) := by
  have hmp := p_4.symm
  rw [← hmp.integral_comp p_1.symm.measurableEmbedding]
  obtain ⟨C4, hC4, hdec⟩ := p_53 hφ_sm hφ_cpt 4
  set A := t + 2
  have hA : 0 < A := by linarith
  have hx_int : Integrable (fun x : ℝ => |x| ^ (-α / 2) * (1 + |x|) ^ (-3 : ℝ)) volume :=
    p_13 (by linarith) (by linarith)
  have hu_int : Integrable (fun u : ℝ => |u| ^ (-β) * (1 + |u|) ^ (-2 : ℝ)) volume :=
    p_13 (by linarith) (by linarith)
  have hprod : Integrable (fun pu : (ℝ × ℝ) × ℝ =>
      ((|pu.1.1| ^ (-α / 2) * |pu.1.2| ^ (-α / 2) : ℝ) : ℂ) *
        (p_6 t (pu.1.1 + pu.2) * p_6 t (pu.1.2 - pu.2) * ((|pu.2| ^ (-β) : ℝ) : ℂ)) *
        p_48 φ pu.1.1 pu.1.2) ((volume.prod volume).prod volume) := by
    have hdom : Integrable (fun pu : (ℝ × ℝ) × ℝ =>
        C4 * A ^ 2 * (((|pu.1.1| ^ (-α / 2) * (1 + |pu.1.1|) ^ (-3 : ℝ)) *
          (|pu.1.2| ^ (-α / 2) * (1 + |pu.1.2|) ^ (-3 : ℝ))) *
          (|pu.2| ^ (-β) * (1 + |pu.2|) ^ (-2 : ℝ)))) ((volume.prod volume).prod volume) :=
      ((hx_int.mul_prod hx_int).mul_prod hu_int).const_mul (C4 * A ^ 2)
    have hrm : Measurable (fun y : ℝ => p_6 t y) := by dsimp only [p_6]; measurability
    have hm : AESM (fun pu : (ℝ × ℝ) × ℝ =>
        ((|pu.1.1| ^ (-α / 2) * |pu.1.2| ^ (-α / 2) : ℝ) : ℂ) *
          (p_6 t (pu.1.1 + pu.2) * p_6 t (pu.1.2 - pu.2) * ((|pu.2| ^ (-β) : ℝ) : ℂ)) *
          p_48 φ pu.1.1 pu.1.2) ((volume.prod volume).prod volume) := by
      refine ((Measurable.aestronglyMeasurable (by measurability)).mul ?_).mul
        ((p_72 hφ_sm hφ_cpt).comp_fst)
      exact (((hrm.comp ((mf.comp mf).add ms)).mul
        (hrm.comp ((ms.comp mf).sub ms))).mul
        (by measurability)).aestronglyMeasurable
    refine hdom.mono' hm (eo fun ⟨⟨x1, x2⟩, u⟩ => ?_)
    dsimp only
    rw [nM, nM, nM, nM, cnr, cnr,
      nON (by positivity), nON (by positivity)]
    have hr1 := p_8 (y := x1 + u) ht
    have hr2 := p_8 (y := x2 - u) ht
    have hd := hdec x1 x2
    simp only [Nat.cast_ofNat] at hd
    have hinv := p_69 x1 x2 u
    have hpow1 : (1 + |x1|) * (1 + |x1|) ^ (-4 : ℝ) = (1 + |x1|) ^ (-3 : ℝ) := by
      have hp : 0 < 1 + |x1| := by positivity
      calc (1 + |x1|) * (1 + |x1|) ^ (-4 : ℝ)
          = (1 + |x1|) ^ (1 : ℝ) * (1 + |x1|) ^ (-4 : ℝ) := by rw [rpow_one]
        _ = (1 + |x1|) ^ ((1 : ℝ) + (-4 : ℝ)) := (rpa hp _ _).symm
        _ = (1 + |x1|) ^ (-3 : ℝ) := by norm_num
    have hpow2 : (1 + |x2|) * (1 + |x2|) ^ (-4 : ℝ) = (1 + |x2|) ^ (-3 : ℝ) := by
      have hp : 0 < 1 + |x2| := by positivity
      calc (1 + |x2|) * (1 + |x2|) ^ (-4 : ℝ)
          = (1 + |x2|) ^ (1 : ℝ) * (1 + |x2|) ^ (-4 : ℝ) := by rw [rpow_one]
        _ = (1 + |x2|) ^ ((1 : ℝ) + (-4 : ℝ)) := (rpa hp _ _).symm
        _ = (1 + |x2|) ^ (-3 : ℝ) := by norm_num
    calc |x1| ^ (-α / 2) * |x2| ^ (-α / 2) *
          (‖p_6 t (x1 + u)‖ * ‖p_6 t (x2 - u)‖ * |u| ^ (-β)) * ‖p_48 φ x1 x2‖
        ≤ |x1| ^ (-α / 2) * |x2| ^ (-α / 2) *
            ((A / (1 + |x1 + u|)) * (A / (1 + |x2 - u|)) * |u| ^ (-β)) *
            (C4 * (1 + |x1|) ^ (-4 : ℝ) * (1 + |x2|) ^ (-4 : ℝ)) := by gcongr
      _ = C4 * A ^ 2 * |x1| ^ (-α / 2) * |x2| ^ (-α / 2) *
            ((1 + |x1 + u|)⁻¹ * (1 + |x2 - u|)⁻¹) *
            ((1 + |x1|) ^ (-4 : ℝ) * (1 + |x2|) ^ (-4 : ℝ)) * |u| ^ (-β) := by
          simp only [div_eq_mul_inv]; ring
      _ ≤ C4 * A ^ 2 * |x1| ^ (-α / 2) * |x2| ^ (-α / 2) *
            ((1 + |x1|) * (1 + |x2|) * (1 + |u|) ^ (-2 : ℝ)) *
            ((1 + |x1|) ^ (-4 : ℝ) * (1 + |x2|) ^ (-4 : ℝ)) * |u| ^ (-β) := by gcongr
      _ = C4 * A ^ 2 * (((|x1| ^ (-α / 2) * ((1 + |x1|) * (1 + |x1|) ^ (-4 : ℝ))) *
            (|x2| ^ (-α / 2) * ((1 + |x2|) * (1 + |x2|) ^ (-4 : ℝ)))) *
            (|u| ^ (-β) * (1 + |u|) ^ (-2 : ℝ))) := by ring
      _ = C4 * A ^ 2 * (((|x1| ^ (-α / 2) * (1 + |x1|) ^ (-3 : ℝ)) *
            (|x2| ^ (-α / 2) * (1 + |x2|) ^ (-3 : ℝ))) *
            (|u| ^ (-β) * (1 + |u|) ^ (-2 : ℝ))) := by rw [hpow1, hpow2]
  have hLHS : ∫ p : ℝ × ℝ, targetFn t α β (p_1.symm p) *
        (∫ w : E2, cE (-cI * (inner ℝ (p_1.symm p) w : ℂ)) * (φ w : ℂ)) =
      ∫ p : ℝ × ℝ, ∫ u : ℝ,
        ((|p.1| ^ (-α / 2) * |p.2| ^ (-α / 2) : ℝ) : ℂ) *
          (p_6 t (p.1 + u) * p_6 t (p.2 - u) * ((|u| ^ (-β) : ℝ) : ℂ)) *
          p_48 φ p.1 p.2 := by
    refine ica (eo fun ⟨x1, x2⟩ => ?_)
    dsimp only [targetFn, p_6]
    have h0 : (p_1.symm (x1, x2)) 0 = x1 := rfl
    have h1 : (p_1.symm (x1, x2)) 1 = x2 := rfl
    rw [h0, h1, ← p_52 hφ_sm hφ_cpt x1 x2, abs_mul,
      Real.mul_rpow (aNN x1) (aNN x2), ← icm, ← integral_mul_const]
  rw [hLHS, Measure.volume_eq_prod, iIS hprod]
  rw [← integral_neg_eq_self (fun u : ℝ =>
    ∫ p : ℝ × ℝ, ((|p.1| ^ (-α / 2) * |p.2| ^ (-α / 2) : ℝ) : ℂ) *
      (p_6 t (p.1 + u) * p_6 t (p.2 - u) * ((|u| ^ (-β) : ℝ) : ℂ)) *
      p_48 φ p.1 p.2 ∂(volume.prod volume))]
  refine ica ?_
  have hae := ((integrable_prod_iff' hprod.aestronglyMeasurable).mp hprod).1
  filter_upwards [p_64 0,
    (Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving.ae hae] with u hu0
      hu
  rw [p_76 ht hα1 hα2 hφ_sm hφ_cpt u]
  have hu' : Integrable (fun p : ℝ × ℝ =>
      ((|p.1| ^ (-α / 2) * |p.2| ^ (-α / 2) : ℝ) : ℂ) *
        (p_6 t (p.1 - u) * p_6 t (p.2 + u)) * p_48 φ p.1 p.2) (volume.prod volume) := by
    have hrew : (fun p : ℝ × ℝ =>
        ((|p.1| ^ (-α / 2) * |p.2| ^ (-α / 2) : ℝ) : ℂ) *
          (p_6 t (p.1 + -u) * p_6 t (p.2 - -u) * ((|-u| ^ (-β) : ℝ) : ℂ)) *
          p_48 φ p.1 p.2) =
        (fun p : ℝ × ℝ => ((|u| ^ (-β) : ℝ) : ℂ) *
          (((|p.1| ^ (-α / 2) * |p.2| ^ (-α / 2) : ℝ) : ℂ) *
            (p_6 t (p.1 - u) * p_6 t (p.2 + u)) * p_48 φ p.1 p.2)) := by
      ext ⟨x1, x2⟩; rw [abs_neg, show x1 + -u = x1 - u by ring, show x2 - -u = x2 + u by ring]; ring
    have hne : ((|u| ^ (-β) : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (rpp (abs_pos.mpr hu0) (-β)).ne'
    rw [hrew] at hu
    exact (hu.const_mul ((|u| ^ (-β) : ℝ) : ℂ)⁻¹).congr
      (eo fun p => by dsimp only; rw [inv_mul_cancel_left₀ hne])
  rw [← integral_prod _ hu', ← icm]
  refine ica (eo fun ⟨x1, x2⟩ => ?_)
  dsimp only
  rw [abs_neg, show x1 + -u = x1 - u by ring, show x2 - -u = x2 + u by ring]; ring
lemma p_79 {t α : ℝ} {φ : E2 → ℝ} (ht : 0 < t) (hα1 : -1 / 2 < α) (hα2 : α < 1)
    (hφ_sm : ContDiff ℝ (⊤ : ℕ∞) φ) (hφ_cpt : HCS φ) :
    Integrable (p_50 t α φ) volume ∧
    (∃ M : ℝ, 0 ≤ M ∧ ∀ ξ : ℝ, ‖p_50 t α φ ξ‖ ≤ M) ∧
    (∃ L : ℝ, 0 ≤ L ∧ ∀ ξ : ℝ, ‖p_50 t α φ ξ - p_50 t α φ 0‖ ≤ L * |ξ|) := by
  have hkc := p_74 hα1 hα2 hφ_sm hφ_cpt
  obtain ⟨⟨K0, hK0_nn, hK0⟩, ⟨K1, hK1_nn, hK1⟩⟩ :=
    p_75 hα1 hα2 hφ_sm hφ_cpt
  have hsupp : ∀ ξ : ℝ, t ≤ |ξ| → p_50 t α φ ξ = 0 := by
    intro ξ hξ
    dsimp only [p_50]
    have hz : ∀ v : ℝ, (Ioo 0 t).indicator (fun _ => (1 : ℂ)) (v + ξ) *
        (Ioo 0 t).indicator (fun _ => (1 : ℂ)) v * p_49 α φ (v + ξ) v = 0 := by
      intro v
      by_cases hv : v ∈ Ioo 0 t
      · have hnot : v + ξ ∉ Ioo 0 t := by
          intro h; rcases le_abs.mp hξ with h1 | h1
          · linarith [hv.1, h.2]
          · linarith [hv.2, h.1]
        rw [ion hnot, zM, zM]
      · rw [ion hv, mZ, zM]
    simp_rw [hz, iZr]
  have hbd : ∀ ξ : ℝ, ‖p_50 t α φ ξ‖ ≤ t * K0 := by
    intro ξ
    dsimp only [p_50]
    have hI : Integrable (fun v : ℝ => (Ioo 0 t).indicator (fun _ => K0) v) volume :=
      (iOC (by rw [volume_Ioo]; exact eLT.ne)).integrable_indicator
        mIoo
    have hm : AESM (fun v : ℝ =>
        (Ioo 0 t).indicator (fun _ => (1 : ℂ)) (v + ξ) *
        (Ioo 0 t).indicator (fun _ => (1 : ℂ)) v * p_49 α φ (v + ξ) v) volume := by
      refine ((Measurable.aestronglyMeasurable ?_).mul
        (Measurable.aestronglyMeasurable ?_)).mul ?_
      · exact (mc.indicator mIoo).comp (measurable_id.add mc)
      · exact mc.indicator mIoo
      · exact (hkc.comp ((continuous_id.add continuous_const).prodMk
          continuous_id)).aestronglyMeasurable
    have hint_v : Integrable (fun v : ℝ =>
        (Ioo 0 t).indicator (fun _ => (1 : ℂ)) (v + ξ) *
        (Ioo 0 t).indicator (fun _ => (1 : ℂ)) v * p_49 α φ (v + ξ) v) volume := by
      refine hI.mono' hm (eo fun v => ?_)
      by_cases hv : v ∈ Ioo 0 t
      · rw [iom hv, iom hv]
        by_cases hvξ : v + ξ ∈ Ioo 0 t
        · rw [iom hvξ, one_mul, one_mul]; exact hK0 (v + ξ) v
        · rw [ion hvξ, zM, zM, nZ]; exact hK0_nn
      · rw [ion hv, ion hv, mZ, zM, nZ]
    refine (norm_integral_le_integral_norm _).trans ?_
    calc ∫ v : ℝ, ‖(Ioo 0 t).indicator (fun _ => (1 : ℂ)) (v + ξ) *
            (Ioo 0 t).indicator (fun _ => (1 : ℂ)) v * p_49 α φ (v + ξ) v‖
        ≤ ∫ v : ℝ, (Ioo 0 t).indicator (fun _ => K0) v := by
          refine iMA hint_v.norm hI (eo fun v => ?_)
          dsimp only
          by_cases hv : v ∈ Ioo 0 t
          · rw [iom hv, iom hv]
            by_cases hvξ : v + ξ ∈ Ioo 0 t
            · rw [iom hvξ, one_mul, one_mul]; exact hK0 (v + ξ) v
            · rw [ion hvξ, zM, zM, nZ]; exact hK0_nn
          · rw [ion hv, ion hv, mZ, zM, nZ]
      _ = t * K0 := by
          rw [iInd mIoo, setIntegral_const, smul_eq_mul,
            Measure.real_def, volume_Ioo, sub_zero, eTR ht.le]
  have hg_meas : AESM (p_50 t α φ) volume := by
    have hm : AESM (fun q : ℝ × ℝ =>
        (Ioo 0 t).indicator (fun _ => (1 : ℂ)) (q.2 + q.1) *
        (Ioo 0 t).indicator (fun _ => (1 : ℂ)) q.2 * p_49 α φ (q.2 + q.1) q.2)
        (volume.prod volume) := by
      refine ((Measurable.aestronglyMeasurable ?_).mul
        (Measurable.aestronglyMeasurable ?_)).mul ?_
      · exact (mc.indicator mIoo).comp (ms.add mf)
      · exact (mc.indicator mIoo).comp ms
      · exact (hkc.comp ((continuous_snd.add continuous_fst).prodMk
          continuous_snd)).aestronglyMeasurable
    exact hm.integral_prod_right'
  have hg_int : Integrable (p_50 t α φ) volume := by
    have hdom : Integrable ((Icc (-t) t).indicator (fun _ => t * K0)) volume :=
      (iOC (by rw [volume_Icc]; exact eLT.ne)).integrable_indicator
        mIcc
    refine hdom.mono' hg_meas (eo fun ξ => ?_)
    by_cases hξ : ξ ∈ Icc (-t) t
    · rw [iom hξ]; exact hbd ξ
    · rw [ion hξ]
      have hge : t ≤ |ξ| := by
        rw [mem_Icc] at hξ
        by_contra hlt; push Not at hlt; exact hξ (abs_le.mp hlt.le)
      rw [hsupp ξ hge, nZ]
  have hlip : ∀ ξ : ℝ, ‖p_50 t α φ ξ - p_50 t α φ 0‖ ≤ (t * K1 + 2 * K0) * |ξ| := by
    intro ξ
    have hint_f : ∀ r : ℝ, Integrable (fun v : ℝ =>
        (Ioo 0 t).indicator (fun _ => (1 : ℂ)) (v + r) *
        (Ioo 0 t).indicator (fun _ => (1 : ℂ)) v * p_49 α φ (v + r) v) volume := fun r => by
      have hI : Integrable (fun v : ℝ => (Ioo 0 t).indicator (fun _ => K0) v) volume :=
        (iOC (by rw [volume_Ioo]; exact eLT.ne)).integrable_indicator
          mIoo
      have hm : AESM (fun v : ℝ =>
          (Ioo 0 t).indicator (fun _ => (1 : ℂ)) (v + r) *
          (Ioo 0 t).indicator (fun _ => (1 : ℂ)) v * p_49 α φ (v + r) v) volume := by
        refine ((Measurable.aestronglyMeasurable ?_).mul
          (Measurable.aestronglyMeasurable ?_)).mul ?_
        · exact (mc.indicator mIoo).comp (measurable_id.add mc)
        · exact mc.indicator mIoo
        · exact (hkc.comp ((continuous_id.add continuous_const).prodMk
            continuous_id)).aestronglyMeasurable
      refine hI.mono' hm (eo fun v => ?_)
      by_cases hv : v ∈ Ioo 0 t
      · rw [iom hv, iom hv]
        by_cases hvr : v + r ∈ Ioo 0 t
        · rw [iom hvr, one_mul, one_mul]; exact hK0 (v + r) v
        · rw [ion hvr, zM, zM, nZ]; exact hK0_nn
      · rw [ion hv, ion hv, mZ, zM, nZ]
    dsimp only [p_50]
    rw [← integral_sub (hint_f ξ) (hint_f 0)]
    have hdom_v : Integrable (fun v : ℝ =>
        (Ioo 0 t).indicator (fun _ => K1 * |ξ|) v +
        (Icc 0 |ξ|).indicator (fun _ => K0) v +
        (Icc (t - |ξ|) t).indicator (fun _ => K0) v) volume := by
      have h1 : Integrable ((Ioo 0 t).indicator (fun _ => K1 * |ξ|)) volume :=
        (iOC (by rw [volume_Ioo]; exact eLT.ne)).integrable_indicator
          mIoo
      have h2 : Integrable ((Icc 0 |ξ|).indicator (fun _ => K0)) volume :=
        (iOC (by rw [volume_Icc]; exact eLT.ne)).integrable_indicator
          mIcc
      have h3 : Integrable ((Icc (t - |ξ|) t).indicator (fun _ => K0)) volume :=
        (iOC (by rw [volume_Icc]; exact eLT.ne)).integrable_indicator
          mIcc
      exact (h1.add h2).add h3
    refine (norm_integral_le_integral_norm _).trans ?_
    calc ∫ v : ℝ, ‖(Ioo 0 t).indicator (fun _ => (1 : ℂ)) (v + ξ) *
            (Ioo 0 t).indicator (fun _ => (1 : ℂ)) v * p_49 α φ (v + ξ) v -
          (Ioo 0 t).indicator (fun _ => (1 : ℂ)) (v + 0) *
            (Ioo 0 t).indicator (fun _ => (1 : ℂ)) v * p_49 α φ (v + 0) v‖
        ≤ ∫ v : ℝ, ((Ioo 0 t).indicator (fun _ => K1 * |ξ|) v +
            (Icc 0 |ξ|).indicator (fun _ => K0) v +
            (Icc (t - |ξ|) t).indicator (fun _ => K0) v) := by
          refine iMA ((hint_f ξ).sub (hint_f 0)).norm hdom_v (eo fun v => ?_)
          dsimp only
          have hnn1 : 0 ≤ (Ioo 0 t).indicator (fun _ => K1 * |ξ|) v :=
            inn (fun _ _ => mNN hK1_nn (aNN _)) _
          have hnn2 : 0 ≤ (Icc 0 |ξ|).indicator (fun _ => K0) v :=
            inn (fun _ _ => hK0_nn) _
          have hnn3 : 0 ≤ (Icc (t - |ξ|) t).indicator (fun _ => K0) v :=
            inn (fun _ _ => hK0_nn) _
          by_cases hv : v ∈ Ioo 0 t
          · rw [add_zero, iom hv]
            by_cases hvξ : v + ξ ∈ Ioo 0 t
            · rw [iom hvξ, iom hv, one_mul, one_mul, one_mul]
              have hle := hK1 v (v + ξ) v
              rw [show v + ξ - v = ξ by ring] at hle
              linarith
            · rw [ion hvξ, zM, zM, zero_sub, norm_neg, one_mul]
              have hmem : v ∈ Icc 0 |ξ| ∨ v ∈ Icc (t - |ξ|) t := by
                rw [mem_Ioo] at hv hvξ
                by_cases hle0 : v + ξ ≤ 0
                · left; refine ⟨hv.1.le, ?_⟩
                  have : -ξ ≤ |ξ| := neg_le_abs ξ
                  linarith
                · right; push Not at hle0
                  have hge : t ≤ v + ξ := by
                    by_contra hlt; push Not at hlt; exact hvξ ⟨hle0, hlt⟩
                  refine ⟨?_, hv.2.le⟩
                  have : ξ ≤ |ξ| := le_abs_self ξ
                  linarith
              rcases hmem with hm1 | hm2
              · rw [iom hm1, one_mul]; linarith [hK0 v v]
              · rw [iom hm2, one_mul]; linarith [hK0 v v]
          · rw [ion hv, mZ, zM, mZ, zM, sub_self, nZ]
            linarith
      _ = (t * K1 + 2 * K0) * |ξ| := by
          have h1 : Integrable ((Ioo 0 t).indicator (fun _ => K1 * |ξ|)) volume :=
            (iOC (by rw [volume_Ioo]; exact eLT.ne)).integrable_indicator
              mIoo
          have h2 : Integrable ((Icc 0 |ξ|).indicator (fun _ => K0)) volume :=
            (iOC (by rw [volume_Icc]; exact eLT.ne)).integrable_indicator
              mIcc
          have h3 : Integrable ((Icc (t - |ξ|) t).indicator (fun _ => K0)) volume :=
            (iOC (by rw [volume_Icc]; exact eLT.ne)).integrable_indicator
              mIcc
          have h12 : Integrable (fun v : ℝ => (Ioo 0 t).indicator (fun _ => K1 * |ξ|) v +
              (Icc 0 |ξ|).indicator (fun _ => K0) v) volume := h1.add h2
          rw [integral_add h12 h3, integral_add h1 h2,
            iInd mIoo, iInd mIcc,
            iInd mIcc,
            setIntegral_const, setIntegral_const, setIntegral_const,
            smul_eq_mul, smul_eq_mul, smul_eq_mul,
            Measure.real_def, Measure.real_def, Measure.real_def,
            volume_Ioo, volume_Icc, volume_Icc,
            sub_zero, sub_zero, show t - (t - |ξ|) = |ξ| by ring,
            eTR ht.le, eTR (aNN ξ)]
          ring
  exact ⟨hg_int, ⟨t * K0, by positivity, hbd⟩, ⟨t * K1 + 2 * K0, by positivity, hlip⟩⟩
lemma p_80 {t α β : ℝ} {φ : E2 → ℝ} (ht : 0 < t) (hα1 : -1 / 2 < α) (hα2 : α < 1)
    (hβ0 : 0 < β) (hβ1 : β < 1) (hφ_sm : ContDiff ℝ (⊤ : ℕ∞) φ) (hφ_cpt : HCS φ) :
    ∫ u : ℝ, ((|u| ^ (-β) : ℝ) : ℂ) *
        (∫ ξ : ℝ, cE (-cI * (u : ℂ) * (ξ : ℂ)) * p_50 t α φ ξ) =
      (rieszConst β : ℂ) * ∫ ξ : ℝ, ((|ξ| ^ (β - 1) : ℝ) : ℂ) * p_50 t α φ ξ := by
  obtain ⟨hg_int, ⟨Mg, _, hMg⟩, _⟩ := p_79 ht hα1 hα2 hφ_sm hφ_cpt
  obtain ⟨Cg, hCg, hdec⟩ := p_77
    ht hα1 hα2 hφ_sm hφ_cpt
  have hhat : Integrable (fun u : ℝ => |u| ^ (-β) *
      ‖∫ ξ : ℝ, cE (-cI * (u : ℂ) * (ξ : ℂ)) * p_50 t α φ ξ‖) volume := by
    have hdom : Integrable (fun u : ℝ => Cg * (|u| ^ (-β) * (1 + |u|) ^ (-2 : ℝ))) volume :=
      (p_13 (by linarith) (by linarith)).const_mul Cg
    have hm : AESM (fun u : ℝ =>
        ∫ ξ : ℝ, cE (-cI * (u : ℂ) * (ξ : ℂ)) * p_50 t α φ ξ) volume :=
      p_71 hg_int.aestronglyMeasurable
    refine hdom.mono' ((Measurable.aestronglyMeasurable (by measurability)).mul hm.norm)
      (eo fun u => ?_)
    rw [nON (by positivity)]
    calc |u| ^ (-β) * ‖∫ ξ : ℝ, cE (-cI * (u : ℂ) * (ξ : ℂ)) * p_50 t α φ ξ‖
        ≤ |u| ^ (-β) * (Cg * (1 + |u|) ^ (-2 : ℝ)) := by gcongr; exact hdec u
      _ = Cg * (|u| ^ (-β) * (1 + |u|) ^ (-2 : ℝ)) := by ring
  exact p_44 hβ0 hβ1 hg_int hMg hhat
lemma p_81 {t α : ℝ} {φ : E2 → ℝ} (ht : 0 < t) (hα1 : -1 / 2 < α) (hα2 : α < 1)
    (hφ_sm : ContDiff ℝ (⊤ : ℕ∞) φ) (hφ_cpt : HCS φ) :
    ∫ u : ℝ, ((|u| ^ (-(0 : ℝ)) : ℝ) : ℂ) *
        (∫ ξ : ℝ, cE (-cI * (u : ℂ) * (ξ : ℂ)) * p_50 t α φ ξ) =
      ((2 * π : ℝ) : ℂ) * p_50 t α φ 0 := by
  obtain ⟨hg_int, _, ⟨Lg, hLg_nn, hLg⟩⟩ := p_79 ht hα1 hα2 hφ_sm hφ_cpt
  obtain ⟨Cg, hCg, hdec⟩ := p_77
    ht hα1 hα2 hφ_sm hφ_cpt
  have hcont : ContinuousAt (p_50 t α φ) 0 := by
    rw [Metric.continuousAt_iff]
    intro ε hε
    refine ⟨ε / (Lg + 1), by positivity, fun ξ hξ => ?_⟩
    rw [Real.dist_eq, sub_zero] at hξ
    rw [dist_eq_norm]
    calc ‖p_50 t α φ ξ - p_50 t α φ 0‖ ≤ Lg * |ξ| := hLg ξ
      _ ≤ (Lg + 1) * |ξ| := by gcongr; linarith
      _ < (Lg + 1) * (ε / (Lg + 1)) := mul_lt_mul_of_pos_left hξ (by positivity)
      _ = ε := mul_div_cancel₀ _ (by positivity)
  have hhat : Integrable (fun u : ℝ =>
      ∫ ξ : ℝ, cE (-cI * (u : ℂ) * (ξ : ℂ)) * p_50 t α φ ξ) volume := by
    have hm : AESM (fun u : ℝ =>
        ∫ ξ : ℝ, cE (-cI * (u : ℂ) * (ξ : ℂ)) * p_50 t α φ ξ) volume :=
      p_71 hg_int.aestronglyMeasurable
    exact ((p_12 (by norm_num : (-2 : ℝ) < -1)).const_mul Cg).mono' hm
      (eo hdec)
  have hsimp : (fun u : ℝ => ((|u| ^ (-(0 : ℝ)) : ℝ) : ℂ) *
      (∫ ξ : ℝ, cE (-cI * (u : ℂ) * (ξ : ℂ)) * p_50 t α φ ξ)) =
      (fun u : ℝ => ∫ ξ : ℝ, cE (-cI * (u : ℂ) * (ξ : ℂ)) * p_50 t α φ ξ) := by
    ext u; simp
  rw [hsimp]
  exact p_43 hg_int hcont hhat
lemma p_82 {t α β : ℝ} {φ : E2 → ℝ} (ht : 0 < t) (hα1 : -1 / 2 < α) (hα2 : α < 1)
    (hβ1 : -1 / 2 < β) (hβ0 : β < 0) (hφ_sm : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hφ_cpt : HCS φ) :
    ∫ u : ℝ, ((|u| ^ (-β) : ℝ) : ℂ) *
        (∫ ξ : ℝ, cE (-cI * (u : ℂ) * (ξ : ℂ)) * p_50 t α φ ξ) =
      (rieszConst β : ℂ) * ∫ ξ : ℝ, ((|ξ| ^ (β - 1) : ℝ) : ℂ) * (p_50 t α φ ξ - p_50 t α φ 0) := by
  obtain ⟨hg_int, ⟨Mg, _, hMg⟩, ⟨Lg, _, hLg⟩⟩ := p_79 ht hα1 hα2 hφ_sm hφ_cpt
  obtain ⟨Cg, hCg, hdec⟩ := p_77
    ht hα1 hα2 hφ_sm hφ_cpt
  have hm : AESM (fun u : ℝ =>
      ∫ ξ : ℝ, cE (-cI * (u : ℂ) * (ξ : ℂ)) * p_50 t α φ ξ) volume :=
    p_71 hg_int.aestronglyMeasurable
  have hhat0 : Integrable (fun u : ℝ =>
      ∫ ξ : ℝ, cE (-cI * (u : ℂ) * (ξ : ℂ)) * p_50 t α φ ξ) volume :=
    ((p_12 (by norm_num : (-2 : ℝ) < -1)).const_mul Cg).mono' hm
      (eo hdec)
  have hhat : Integrable (fun u : ℝ => |u| ^ (-β) *
      ‖∫ ξ : ℝ, cE (-cI * (u : ℂ) * (ξ : ℂ)) * p_50 t α φ ξ‖) volume := by
    have hdom : Integrable (fun u : ℝ => Cg * (|u| ^ (-β) * (1 + |u|) ^ (-2 : ℝ))) volume :=
      (p_13 (by linarith) (by linarith)).const_mul Cg
    refine hdom.mono' ((Measurable.aestronglyMeasurable (by measurability)).mul hm.norm)
      (eo fun u => ?_)
    rw [nON (by positivity)]
    calc |u| ^ (-β) * ‖∫ ξ : ℝ, cE (-cI * (u : ℂ) * (ξ : ℂ)) * p_50 t α φ ξ‖
        ≤ |u| ^ (-β) * (Cg * (1 + |u|) ^ (-2 : ℝ)) := by gcongr; exact hdec u
      _ = Cg * (|u| ^ (-β) * (1 + |u|) ^ (-2 : ℝ)) := by ring
  exact p_46 (by linarith) hβ0 hg_int hMg hLg hhat0 hhat
lemma p_83 {φ : E2 → ℝ} (hφ_sm : ContDiff ℝ (⊤ : ℕ∞) φ) (hφ_cpt : HCS φ)
    (x1 x2 s2 : ℝ) :
    (∫ y2 : ℝ, cE (-cI * (x2 : ℂ) * (y2 : ℂ)) *
        (∫ w1 : ℝ, cE (-cI * (x1 : ℂ) * (w1 : ℂ)) * p_47 φ w1 (y2 + s2))) =
      cE (cI * (s2 : ℂ) * (x2 : ℂ)) * p_48 φ x1 x2 := by
  obtain ⟨⟨R, hR, hsupp⟩, ⟨M, hM_nn, hM⟩, _, _⟩ := p_56 hφ_sm hφ_cpt
  have hprod : Integrable (fun q : ℝ × ℝ =>
      cE (-cI * (x2 : ℂ) * (q.1 : ℂ)) *
        (cE (-cI * (x1 : ℂ) * (q.2 : ℂ)) * p_47 φ q.2 (q.1 + s2)))
      (volume.prod volume) := by
    have h1 : Integrable ((Icc (-R - |s2|) (R + |s2|)).indicator (fun _ => (1 : ℝ))) volume :=
      (iOC (by rw [volume_Icc]; exact eLT.ne)).integrable_indicator
        mIcc
    have h2 : Integrable ((Icc (-R) R).indicator (fun _ => (1 : ℝ))) volume :=
      (iOC (by rw [volume_Icc]; exact eLT.ne)).integrable_indicator
        mIcc
    have hdom := (h1.mul_prod h2).const_mul M
    have hm : AESM (fun q : ℝ × ℝ =>
        cE (-cI * (x2 : ℂ) * (q.1 : ℂ)) *
          (cE (-cI * (x1 : ℂ) * (q.2 : ℂ)) * p_47 φ q.2 (q.1 + s2)))
        (volume.prod volume) := by
      refine (Measurable.aestronglyMeasurable (by measurability)).mul
        ((Measurable.aestronglyMeasurable (by measurability)).mul ?_)
      exact ((p_70 hφ_sm).comp (ms.prodMk (mf.add mc))).aestronglyMeasurable
    refine hdom.mono' hm (eo fun ⟨y2, w1⟩ => ?_)
    dsimp only
    by_cases hw1 : |w1| ≤ R
    · by_cases hy2 : |y2 + s2| ≤ R
      · have h1m : y2 ∈ Icc (-R - |s2|) (R + |s2|) := by
          have := abs_le.mp hy2; have hs1 := le_abs_self s2; have hs2 := neg_le_abs s2
          exact ⟨by linarith, by linarith⟩
        have h2m : w1 ∈ Icc (-R) R := abs_le.mp hw1
        rw [iom h1m, iom h2m, one_mul, mul_one,
          nM, nM, p_66, p_66, one_mul, one_mul]
        exact hM w1 (y2 + s2)
      · push Not at hy2; rw [hsupp w1 (y2 + s2) (Or.inr hy2), mZ, mZ, nZ]
        exact mNN hM_nn (mNN (inn (fun _ _ => zL1) _)
          (inn (fun _ _ => zL1) _))
    · push Not at hw1; rw [hsupp w1 (y2 + s2) (Or.inl hw1), mZ, mZ, nZ]
      exact mNN hM_nn (mNN (inn (fun _ _ => zL1) _)
        (inn (fun _ _ => zL1) _))
  have hpull : ∀ y2 : ℝ, cE (-cI * (x2 : ℂ) * (y2 : ℂ)) *
        (∫ w1 : ℝ, cE (-cI * (x1 : ℂ) * (w1 : ℂ)) * p_47 φ w1 (y2 + s2)) =
      ∫ w1 : ℝ, cE (-cI * (x2 : ℂ) * (y2 : ℂ)) *
        (cE (-cI * (x1 : ℂ) * (w1 : ℂ)) * p_47 φ w1 (y2 + s2)) := fun y2 => by
    rw [icm]
  simp_rw [hpull]
  rw [iIS hprod]
  dsimp only [p_48]
  rw [← icm]
  refine ica (eo fun w1 => ?_)
  dsimp only
  rw [← icm, ← integral_add_right_eq_self (fun w2 : ℝ =>
    cE (cI * (s2 : ℂ) * (x2 : ℂ)) *
      (cE (-cI * (x1 : ℂ) * (w1 : ℂ)) *
        cE (-cI * (x2 : ℂ) * (w2 : ℂ)) * p_47 φ w1 w2)) s2]
  refine ica (eo fun y2 => ?_)
  dsimp only
  have he : cE (-cI * (x2 : ℂ) * (y2 : ℂ)) =
      cE (cI * (s2 : ℂ) * (x2 : ℂ)) *
        cE (-cI * (x2 : ℂ) * ((y2 + s2 : ℝ) : ℂ)) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [he]; ring
lemma p_84 {φ : E2 → ℝ} (hφ_sm : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hφ_cpt : HCS φ) (s1 s2 : ℝ) :
    p_49 0 φ s1 s2 = (((2 * π) ^ 2 : ℝ) : ℂ) * p_47 φ s1 s2 := by
  obtain ⟨⟨R, hR, hsupp⟩, ⟨M, hM_nn, hM⟩, ⟨L1, hL1_nn, hL1a, hL1b⟩, _⟩ :=
    p_56 hφ_sm hφ_cpt
  obtain ⟨C4, hC4, hdec⟩ := p_53 hφ_sm hφ_cpt 4
  have hinner : ∀ x1 : ℝ,
      ∫ x2 : ℝ, cE (cI * (s2 : ℂ) * (x2 : ℂ)) * p_48 φ x1 x2 =
        ((2 * π : ℝ) : ℂ) *
          ∫ w1 : ℝ, cE (-cI * (x1 : ℂ) * (w1 : ℂ)) * p_47 φ w1 s2 := by
    intro x1
    set ψ2 : ℝ → ℂ := fun y2 =>
      ∫ w1 : ℝ, cE (-cI * (x1 : ℂ) * (w1 : ℂ)) * p_47 φ w1 (y2 + s2)
    have hψ2_bd : ∀ y2 : ℝ, ‖ψ2 y2‖ ≤ 2 * R * M := fun y2 => by
      have hdom : Integrable ((Icc (-R) R).indicator (fun _ => M)) volume :=
        (iOC (by rw [volume_Icc]; exact eLT.ne)).integrable_indicator
          mIcc
      have hm : AESM (fun w1 : ℝ =>
          cE (-cI * (x1 : ℂ) * (w1 : ℂ)) * p_47 φ w1 (y2 + s2)) volume :=
        (Measurable.aestronglyMeasurable (by measurability)).mul
          ((p_70 hφ_sm).comp (measurable_id.prodMk mc)).aestronglyMeasurable
      have hint : Integrable (fun w1 : ℝ =>
          cE (-cI * (x1 : ℂ) * (w1 : ℂ)) * p_47 φ w1 (y2 + s2)) volume := by
        refine hdom.mono' hm (eo fun w1 => ?_)
        by_cases hw : w1 ∈ Icc (-R) R
        · rw [iom hw, nM, p_66, one_mul]; exact hM w1 (y2 + s2)
        · rw [ion hw, hsupp w1 (y2 + s2) (Or.inl (by
            rw [mem_Icc] at hw; by_contra hle; push Not at hle; exact hw (abs_le.mp hle))),
            mZ, nZ]
      refine (norm_integral_le_integral_norm _).trans ?_
      calc ∫ w1 : ℝ, ‖cE (-cI * (x1 : ℂ) * (w1 : ℂ)) * p_47 φ w1 (y2 + s2)‖
          ≤ ∫ w1 : ℝ, (Icc (-R) R).indicator (fun _ => M) w1 := by
            refine iMA hint.norm hdom (eo fun w1 => ?_)
            dsimp only
            by_cases hw : w1 ∈ Icc (-R) R
            · rw [iom hw, nM, p_66, one_mul]; exact hM w1 (y2 + s2)
            · rw [ion hw, hsupp w1 (y2 + s2) (Or.inl (by
                rw [mem_Icc] at hw; by_contra hle; push Not at hle; exact hw (abs_le.mp hle))),
                mZ, nZ]
        _ = 2 * R * M := by
            rw [iInd mIcc, setIntegral_const, smul_eq_mul,
              Measure.real_def, volume_Icc, show R - -R = 2 * R by ring,
              eTR (by positivity)]
    have hψ2_int : Integrable ψ2 volume := by
      have hdom : Integrable ((Icc (-R - |s2|) (R + |s2|)).indicator (fun _ => 2 * R * M)) volume :=
        (iOC (by rw [volume_Icc]; exact eLT.ne)).integrable_indicator
          mIcc
      have hm : AESM ψ2 volume :=
        ((by fun_prop : Continuous (fun q : ℝ × ℝ =>
          cE (-cI * (x1 : ℂ) * (q.2 : ℂ)))).aestronglyMeasurable.mul
          ((p_70 hφ_sm).comp (ms.prodMk (mf.add mc))).aestronglyMeasurable).integral_prod_right'
      refine hdom.mono' hm (eo fun y2 => ?_)
      by_cases hy : y2 ∈ Icc (-R - |s2|) (R + |s2|)
      · rw [iom hy]; exact hψ2_bd y2
      · rw [ion hy]
        have hgt : R < |y2 + s2| := by
          rw [mem_Icc] at hy; by_contra hle; push Not at hle
          have := abs_le.mp hle; have hs1 := le_abs_self s2; have hs2 := neg_le_abs s2
          exact hy ⟨by linarith, by linarith⟩
        have hz : ∀ w1 : ℝ, cE (-cI * (x1 : ℂ) * (w1 : ℂ)) * p_47 φ w1 (y2 + s2) = 0 :=
          fun w1 => by rw [hsupp w1 (y2 + s2) (Or.inr hgt), mZ]
        dsimp only [ψ2]; simp only [hz, iZr, nZ, le_refl]
    have hψ2_cont : ContinuousAt ψ2 0 := by
      have hcont : Continuous ψ2 := by
        refine continuous_of_dominated (bound := (Icc (-R) R).indicator (fun _ => M)) ?_ ?_ ?_ ?_
        · intro y2
          exact (Measurable.aestronglyMeasurable (by measurability)).mul
            ((p_70 hφ_sm).comp (measurable_id.prodMk mc)).aestronglyMeasurable
        · intro y2; filter_upwards with w1
          by_cases hw : w1 ∈ Icc (-R) R
          · rw [iom hw, nM, p_66, one_mul]; exact hM w1 (y2 + s2)
          · rw [ion hw, hsupp w1 (y2 + s2) (Or.inl (by
              rw [mem_Icc] at hw; by_contra hle; push Not at hle; exact hw (abs_le.mp hle))),
              mZ, nZ]
        · exact (iOC (by rw [volume_Icc]; exact eLT.ne)).integrable_indicator
            mIcc
        · filter_upwards with w1
          have hc : Continuous (fun y2 : ℝ => p_47 φ w1 (y2 + s2)) := by
            let clm : ℝ × ℝ →L[ℝ] E2 := LinearMap.toContinuousLinearMap
              { toFun := fun p => p_1.symm p
                map_add' := fun p q => by ext i; fin_cases i <;> rfl
                map_smul' := fun r p => by ext i; fin_cases i <;> rfl }
            exact Complex.continuous_ofReal.comp (hφ_sm.continuous.comp
              (clm.continuous.comp (continuous_const.prodMk (continuous_id.add continuous_const))))
          exact continuous_const.mul hc
      exact hcont.continuousAt
    have hF_eq : (fun x2 : ℝ => ∫ y2 : ℝ, cE (-cI * (x2 : ℂ) * (y2 : ℂ)) * ψ2 y2) =
        (fun x2 : ℝ => cE (cI * (s2 : ℂ) * (x2 : ℂ)) * p_48 φ x1 x2) := by
      ext x2; exact p_83 hφ_sm hφ_cpt x1 x2 s2
    have hhat : Integrable (fun x2 : ℝ =>
        ∫ y2 : ℝ, cE (-cI * (x2 : ℂ) * (y2 : ℂ)) * ψ2 y2) volume := by
      have hm : AESM (fun x2 : ℝ =>
          ∫ y2 : ℝ, cE (-cI * (x2 : ℂ) * (y2 : ℂ)) * ψ2 y2) volume :=
        p_71 hψ2_int.aestronglyMeasurable
      refine ((p_12 (by norm_num : (-4 : ℝ) < -1)).const_mul
        (C4 * (1 + |x1|) ^ (-4 : ℝ))).mono' hm (eo fun x2 => ?_)
      rw [p_83 hφ_sm hφ_cpt x1 x2 s2, nM, p_65, one_mul]
      have hd := hdec x1 x2; simp only [Nat.cast_ofNat] at hd; exact hd
    have hp := p_43 hψ2_int hψ2_cont hhat
    rw [hF_eq] at hp
    simpa [ψ2] using hp
  dsimp only [p_49]
  have h1 : ∀ x1 : ℝ, ∫ x2 : ℝ, ((|x1| ^ (-(0 : ℝ) / 2) * |x2| ^ (-(0 : ℝ) / 2) : ℝ) : ℂ) *
        (cE (cI * (s1 : ℂ) * (x1 : ℂ)) *
         cE (cI * (s2 : ℂ) * (x2 : ℂ)) * p_48 φ x1 x2) =
      ((2 * π : ℝ) : ℂ) *
        ∫ y1 : ℝ, cE (-cI * (x1 : ℂ) * (y1 : ℂ)) * p_47 φ (y1 + s1) s2 := by
    intro x1
    have hsimp : (fun x2 : ℝ => ((|x1| ^ (-(0 : ℝ) / 2) * |x2| ^ (-(0 : ℝ) / 2) : ℝ) : ℂ) *
          (cE (cI * (s1 : ℂ) * (x1 : ℂ)) *
           cE (cI * (s2 : ℂ) * (x2 : ℂ)) * p_48 φ x1 x2)) =
        (fun x2 : ℝ => cE (cI * (s1 : ℂ) * (x1 : ℂ)) *
          (cE (cI * (s2 : ℂ) * (x2 : ℂ)) * p_48 φ x1 x2)) := by
      ext x2; simp [mul_assoc]
    rw [hsimp, icm, hinner x1]
    have hsh : cE (cI * (s1 : ℂ) * (x1 : ℂ)) *
          (((2 * π : ℝ) : ℂ) *
            ∫ w1 : ℝ, cE (-cI * (x1 : ℂ) * (w1 : ℂ)) * p_47 φ w1 s2) =
        ((2 * π : ℝ) : ℂ) *
          ∫ y1 : ℝ, cE (-cI * (x1 : ℂ) * (y1 : ℂ)) * p_47 φ (y1 + s1) s2 := by
      rw [mul_left_comm]; congr 1
      rw [← icm, ← integral_add_right_eq_self (fun w1 : ℝ =>
        cE (cI * (s1 : ℂ) * (x1 : ℂ)) *
          (cE (-cI * (x1 : ℂ) * (w1 : ℂ)) * p_47 φ w1 s2)) s1]
      refine ica (eo fun y1 => ?_)
      dsimp only
      have he : cE (cI * (s1 : ℂ) * (x1 : ℂ)) *
          cE (-cI * (x1 : ℂ) * ((y1 + s1 : ℝ) : ℂ)) =
          cE (-cI * (x1 : ℂ) * (y1 : ℂ)) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      rw [← mul_assoc, he]
    exact hsh
  simp_rw [h1, icm]
  set ψ1 : ℝ → ℂ := fun y1 => p_47 φ (y1 + s1) s2
  have hψ1_cont : Continuous ψ1 := by
    let clm : ℝ × ℝ →L[ℝ] E2 := LinearMap.toContinuousLinearMap
      { toFun := fun p => p_1.symm p
        map_add' := fun p q => by ext i; fin_cases i <;> rfl
        map_smul' := fun r p => by ext i; fin_cases i <;> rfl }
    exact Complex.continuous_ofReal.comp (hφ_sm.continuous.comp
      (clm.continuous.comp ((continuous_id.add continuous_const).prodMk continuous_const)))
  have hψ1_int : Integrable ψ1 volume := by
    have hdom : Integrable ((Icc (-R - |s1|) (R + |s1|)).indicator (fun _ => M)) volume :=
      (iOC (by rw [volume_Icc]; exact eLT.ne)).integrable_indicator
        mIcc
    refine hdom.mono' hψ1_cont.aestronglyMeasurable (eo fun y1 => ?_)
    by_cases hy : y1 ∈ Icc (-R - |s1|) (R + |s1|)
    · rw [iom hy]; exact hM (y1 + s1) s2
    · rw [ion hy]
      have hgt : R < |y1 + s1| := by
        rw [mem_Icc] at hy; by_contra hle; push Not at hle
        have := abs_le.mp hle; have hs1 := le_abs_self s1; have hs2 := neg_le_abs s1
        exact hy ⟨by linarith, by linarith⟩
      dsimp only [ψ1]; rw [hsupp (y1 + s1) s2 (Or.inl hgt), nZ]
  have hhat1 : Integrable (fun x1 : ℝ =>
      ∫ y1 : ℝ, cE (-cI * (x1 : ℂ) * (y1 : ℂ)) * ψ1 y1) volume := by
    have hm : AESM (fun x1 : ℝ =>
        ∫ y1 : ℝ, cE (-cI * (x1 : ℂ) * (y1 : ℂ)) * ψ1 y1) volume :=
      p_71 hψ1_int.aestronglyMeasurable
    have hbd1 : ∀ x1 : ℝ, ‖∫ y1 : ℝ, cE (-cI * (x1 : ℂ) * (y1 : ℂ)) * ψ1 y1‖ ≤
        ((2 * π)⁻¹ * C4 * ∫ x2 : ℝ, (1 + |x2|) ^ (-4 : ℝ)) * (1 + |x1|) ^ (-4 : ℝ) := by
      intro x1
      have hrel : ((2 * π : ℝ) : ℂ) *
            (∫ y1 : ℝ, cE (-cI * (x1 : ℂ) * (y1 : ℂ)) * ψ1 y1) =
          cE (cI * (s1 : ℂ) * (x1 : ℂ)) *
            ∫ x2 : ℝ, cE (cI * (s2 : ℂ) * (x2 : ℂ)) * p_48 φ x1 x2 := by
        have := h1 x1
        have hsimp : (fun x2 : ℝ => ((|x1| ^ (-(0 : ℝ) / 2) * |x2| ^ (-(0 : ℝ) / 2) : ℝ) : ℂ) *
              (cE (cI * (s1 : ℂ) * (x1 : ℂ)) *
               cE (cI * (s2 : ℂ) * (x2 : ℂ)) * p_48 φ x1 x2)) =
            (fun x2 : ℝ => cE (cI * (s1 : ℂ) * (x1 : ℂ)) *
              (cE (cI * (s2 : ℂ) * (x2 : ℂ)) * p_48 φ x1 x2)) := by
          ext x2; simp [mul_assoc]
        rw [hsimp, icm] at this
        exact this.symm
      have hnorm_eq : (2 * π) *
            ‖∫ y1 : ℝ, cE (-cI * (x1 : ℂ) * (y1 : ℂ)) * ψ1 y1‖ =
          ‖∫ x2 : ℝ, cE (cI * (s2 : ℂ) * (x2 : ℂ)) * p_48 φ x1 x2‖ := by
        have := congrArg norm hrel
        rw [nM, nM, cnr, nON (by positivity),
          p_65, one_mul] at this
        exact this
      have hdom2 : Integrable (fun x2 : ℝ =>
        C4 * (1 + |x1|) ^ (-4 : ℝ) * (1 + |x2|) ^ (-4 : ℝ)) volume :=
        (p_12 (by norm_num : (-4 : ℝ) < -1)).const_mul _
      have hint2 : Integrable (fun x2 : ℝ =>
          cE (cI * (s2 : ℂ) * (x2 : ℂ)) * p_48 φ x1 x2) volume := by
        have hm2 : AESM (fun x2 : ℝ =>
            cE (cI * (s2 : ℂ) * (x2 : ℂ)) * p_48 φ x1 x2) volume := by
          have heq : (fun x2 : ℝ => cE (cI * (s2 : ℂ) * (x2 : ℂ)) * p_48 φ x1 x2) =
              (fun x2 : ℝ => ∫ y2 : ℝ, cE (-cI * (x2 : ℂ) * (y2 : ℂ)) *
                (∫ w1 : ℝ, cE (-cI * (x1 : ℂ) * (w1 : ℂ)) * p_47 φ w1 (y2 + s2))) := by
            ext x2; exact (p_83 hφ_sm hφ_cpt x1 x2 s2).symm
          rw [heq]
          exact p_71
            (((by fun_prop : Continuous (fun q : ℝ × ℝ =>
              cE (-cI * (x1 : ℂ) * (q.2 : ℂ)))).aestronglyMeasurable.mul
              ((p_70 hφ_sm).comp (ms.prodMk (mf.add
                mc))).aestronglyMeasurable).integral_prod_right')
        refine hdom2.mono' hm2 (eo fun x2 => ?_)
        rw [nM, p_65, one_mul]
        have hd := hdec x1 x2; simp only [Nat.cast_ofNat] at hd; exact hd
      have hle2 : ‖∫ x2 : ℝ, cE (cI * (s2 : ℂ) * (x2 : ℂ)) * p_48 φ x1 x2‖ ≤
          C4 * (1 + |x1|) ^ (-4 : ℝ) * ∫ x2 : ℝ, (1 + |x2|) ^ (-4 : ℝ) := by
        refine (norm_integral_le_integral_norm _).trans ?_
        rw [← icm]
        refine iMA hint2.norm hdom2 (eo fun x2 => ?_)
        dsimp only; rw [nM, p_65, one_mul]
        have hd := hdec x1 x2; simp only [Nat.cast_ofNat] at hd; exact hd
      have hpi : (0 : ℝ) < 2 * π := by positivity
      calc ‖∫ y1 : ℝ, cE (-cI * (x1 : ℂ) * (y1 : ℂ)) * ψ1 y1‖
          = (2 * π)⁻¹ * ((2 * π) *
              ‖∫ y1 : ℝ, cE (-cI * (x1 : ℂ) * (y1 : ℂ)) * ψ1 y1‖) := by
            rw [inv_mul_cancel_left₀ hpi.ne']
        _ = (2 * π)⁻¹ * ‖∫ x2 : ℝ, cE (cI * (s2 : ℂ) * (x2 : ℂ)) * p_48 φ x1 x2‖ := by
            rw [hnorm_eq]
        _ ≤ (2 * π)⁻¹ * (C4 * (1 + |x1|) ^ (-4 : ℝ) * ∫ x2 : ℝ, (1 + |x2|) ^ (-4 : ℝ)) :=
            mlml hle2 (inv_nonneg.mpr hpi.le)
        _ = ((2 * π)⁻¹ * C4 * ∫ x2 : ℝ, (1 + |x2|) ^ (-4 : ℝ)) * (1 + |x1|) ^ (-4 : ℝ) := by ring
    exact ((p_12 (by norm_num : (-4 : ℝ) < -1)).const_mul _).mono' hm
      (eo hbd1)
  rw [p_43 hψ1_int hψ1_cont.continuousAt hhat1]
  dsimp only [ψ1]; rw [zero_add, ← mul_assoc]; push_cast; ring
lemma p_85 {γ : ℝ} (hγ1 : -1 < γ) (hγ2 : γ < 1) (hγ0 : γ ≠ 0) :
    rieszConst γ ≠ 0 := by
  dsimp only [rieszConst]
  have hG : 0 < Γ (1 - γ) := Real.Gamma_pos_of_pos (by linarith)
  have hsin : Real.sin (π * γ / 2) ≠ 0 := by
    rcases lt_or_gt_of_ne hγ0 with hneg | hpos
    · have h1 : 0 < π * (-γ) / 2 := div_pos (mul_pos Real.pi_pos (by linarith)) (by norm_num)
      have h2 : π * (-γ) / 2 < π := by nlinarith [Real.pi_pos]
      have h3 : 0 < Real.sin (π * (-γ) / 2) := Real.sin_pos_of_pos_of_lt_pi h1 h2
      have h4 : Real.sin (π * γ / 2) = -Real.sin (π * (-γ) / 2) := by
        rw [← Real.sin_neg]; congr 1; ring
      linarith
    · have h1 : 0 < π * γ / 2 := by positivity
      have h2 : π * γ / 2 < π := by nlinarith [Real.pi_pos]
      exact (Real.sin_pos_of_pos_of_lt_pi h1 h2).ne'
  exact mul_ne_zero (mul_ne_zero (by norm_num) hG.ne') hsin
lemma p_86 {φ : E2 → ℝ} (hφ_sm : ContDiff ℝ (⊤ : ℕ∞) φ) (hφ_cpt : HCS φ)
    (x1 s2 : ℝ) :
    let ψ2 : ℝ → ℂ := fun y2 =>
      ∫ w1 : ℝ, cE (-cI * (x1 : ℂ) * (w1 : ℂ)) * p_47 φ w1 (y2 + s2)
    Integrable ψ2 volume ∧
    (∃ M : ℝ, 0 ≤ M ∧ ∀ y2 : ℝ, ‖ψ2 y2‖ ≤ M) ∧
    (∃ L : ℝ, 0 ≤ L ∧ ∀ y2 : ℝ, ‖ψ2 y2 - ψ2 0‖ ≤ L * |y2|) := by
  obtain ⟨⟨R, hR, hsupp⟩, ⟨M, hM_nn, hM⟩, ⟨L1, hL1_nn, _, hL1b⟩, _⟩ :=
    p_56 hφ_sm hφ_cpt
  intro ψ2
  have hI_w1 : ∀ y2 : ℝ, Integrable (fun w1 : ℝ =>
      cE (-cI * (x1 : ℂ) * (w1 : ℂ)) * p_47 φ w1 (y2 + s2)) volume := fun y2 => by
    have hdom : Integrable ((Icc (-R) R).indicator (fun _ => M)) volume :=
      (iOC (by rw [volume_Icc]; exact eLT.ne)).integrable_indicator
        mIcc
    have hm : AESM (fun w1 : ℝ =>
        cE (-cI * (x1 : ℂ) * (w1 : ℂ)) * p_47 φ w1 (y2 + s2)) volume :=
      (Measurable.aestronglyMeasurable (by measurability)).mul
        ((p_70 hφ_sm).comp (measurable_id.prodMk mc)).aestronglyMeasurable
    refine hdom.mono' hm (eo fun w1 => ?_)
    by_cases hw : w1 ∈ Icc (-R) R
    · rw [iom hw, nM, p_66, one_mul]; exact hM w1 (y2 + s2)
    · rw [ion hw, hsupp w1 (y2 + s2) (Or.inl (by
        rw [mem_Icc] at hw; by_contra hle; push Not at hle; exact hw (abs_le.mp hle))),
        mZ, nZ]
  have hbd : ∀ y2 : ℝ, ‖ψ2 y2‖ ≤ 2 * R * M := fun y2 => by
    have hdom : Integrable ((Icc (-R) R).indicator (fun _ => M)) volume :=
      (iOC (by rw [volume_Icc]; exact eLT.ne)).integrable_indicator
        mIcc
    refine (norm_integral_le_integral_norm _).trans ?_
    calc ∫ w1 : ℝ, ‖cE (-cI * (x1 : ℂ) * (w1 : ℂ)) * p_47 φ w1 (y2 + s2)‖
        ≤ ∫ w1 : ℝ, (Icc (-R) R).indicator (fun _ => M) w1 := by
          refine iMA (hI_w1 y2).norm hdom (eo fun w1 => ?_)
          dsimp only
          by_cases hw : w1 ∈ Icc (-R) R
          · rw [iom hw, nM, p_66, one_mul]; exact hM w1 (y2 + s2)
          · rw [ion hw, hsupp w1 (y2 + s2) (Or.inl (by
              rw [mem_Icc] at hw; by_contra hle; push Not at hle; exact hw (abs_le.mp hle))),
              mZ, nZ]
      _ = 2 * R * M := by
          rw [iInd mIcc, setIntegral_const, smul_eq_mul,
            Measure.real_def, volume_Icc, show R - -R = 2 * R by ring,
            eTR (by positivity)]
  have hint : Integrable ψ2 volume := by
    have hdom : Integrable ((Icc (-R - |s2|) (R + |s2|)).indicator (fun _ => 2 * R * M)) volume :=
      (iOC (by rw [volume_Icc]; exact eLT.ne)).integrable_indicator
        mIcc
    have hm : AESM ψ2 volume :=
      ((by fun_prop : Continuous (fun q : ℝ × ℝ =>
        cE (-cI * (x1 : ℂ) * (q.2 : ℂ)))).aestronglyMeasurable.mul
        ((p_70 hφ_sm).comp (ms.prodMk (mf.add mc))).aestronglyMeasurable).integral_prod_right'
    refine hdom.mono' hm (eo fun y2 => ?_)
    by_cases hy : y2 ∈ Icc (-R - |s2|) (R + |s2|)
    · rw [iom hy]; exact hbd y2
    · rw [ion hy]
      have hgt : R < |y2 + s2| := by
        rw [mem_Icc] at hy; by_contra hle; push Not at hle
        have := abs_le.mp hle; have hs1 := le_abs_self s2; have hs2 := neg_le_abs s2
        exact hy ⟨by linarith, by linarith⟩
      have hz : ∀ w1 : ℝ, cE (-cI * (x1 : ℂ) * (w1 : ℂ)) * p_47 φ w1 (y2 + s2) = 0 :=
        fun w1 => by rw [hsupp w1 (y2 + s2) (Or.inr hgt), mZ]
      dsimp only [ψ2]; simp only [hz, iZr, nZ, le_refl]
  have hlip : ∀ y2 : ℝ, ‖ψ2 y2 - ψ2 0‖ ≤ (2 * R * L1) * |y2| := fun y2 => by
    dsimp only [ψ2]
    rw [← integral_sub (hI_w1 y2) (hI_w1 0)]
    have hdom : Integrable ((Icc (-R) R).indicator (fun _ => L1 * |y2|)) volume :=
      (iOC (by rw [volume_Icc]; exact eLT.ne)).integrable_indicator
        mIcc
    refine (norm_integral_le_integral_norm _).trans ?_
    calc ∫ w1 : ℝ, ‖cE (-cI * (x1 : ℂ) * (w1 : ℂ)) * p_47 φ w1 (y2 + s2) -
            cE (-cI * (x1 : ℂ) * (w1 : ℂ)) * p_47 φ w1 (0 + s2)‖
        ≤ ∫ w1 : ℝ, (Icc (-R) R).indicator (fun _ => L1 * |y2|) w1 := by
          refine iMA ((hI_w1 y2).sub (hI_w1 0)).norm hdom (eo fun w1 => ?_)
          dsimp only; rw [← mul_sub, zero_add, nM, p_66, one_mul]
          by_cases hw : w1 ∈ Icc (-R) R
          · rw [iom hw]
            have := hL1b w1 s2 (y2 + s2); rwa [show y2 + s2 - s2 = y2 by ring] at this
          · rw [ion hw]
            have hgt : R < |w1| := by
              rw [mem_Icc] at hw; by_contra hle; push Not at hle; exact hw (abs_le.mp hle)
            rw [hsupp w1 (y2 + s2) (Or.inl hgt), hsupp w1 s2 (Or.inl hgt), sub_self, nZ]
      _ = (2 * R * L1) * |y2| := by
          rw [iInd mIcc, setIntegral_const, smul_eq_mul,
            Measure.real_def, volume_Icc, show R - -R = 2 * R by ring,
            eTR (by positivity)]
          ring
  exact ⟨hint, ⟨2 * R * M, by positivity, hbd⟩, ⟨2 * R * L1, by positivity, hlip⟩⟩
lemma p_87 {α : ℝ} {φ : E2 → ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hφ_sm : ContDiff ℝ (⊤ : ℕ∞) φ) (hφ_cpt : HCS φ) (s1 s2 x1 : ℝ) :
    ∫ x2 : ℝ, ((|x2| ^ (-α / 2) : ℝ) : ℂ) *
        (cE (cI * (s2 : ℂ) * (x2 : ℂ)) * p_48 φ x1 x2) =
      (rieszConst (α / 2) : ℂ) *
        (cE (-cI * (s1 : ℂ) * (x1 : ℂ)) *
          ∫ y1 : ℝ, cE (-cI * (x1 : ℂ) * (y1 : ℂ)) *
            (∫ y2 : ℝ, ((|y2| ^ (α / 2 - 1) : ℝ) : ℂ) * p_47 φ (y1 + s1) (y2 + s2))) := by
  obtain ⟨⟨R, hR, hsupp⟩, ⟨M, hM_nn, hM⟩, _, _⟩ := p_56 hφ_sm hφ_cpt
  obtain ⟨C4, hC4, hdec⟩ := p_53 hφ_sm hφ_cpt 4
  have hcne : rieszConst (α / 2) ≠ 0 := p_85 (by linarith) (by linarith) (by linarith)
  set ψ1 : ℝ → ℂ := fun y1 =>
    ∫ y2 : ℝ, ((|y2| ^ (α / 2 - 1) : ℝ) : ℂ) * p_47 φ (y1 + s1) (y2 + s2)
  have hinner : ∀ x1 : ℝ,
      ∫ x2 : ℝ, ((|x2| ^ (-α / 2) : ℝ) : ℂ) *
          (cE (cI * (s2 : ℂ) * (x2 : ℂ)) * p_48 φ x1 x2) =
        (rieszConst (α / 2) : ℂ) *
          (cE (-cI * (s1 : ℂ) * (x1 : ℂ)) *
            ∫ y1 : ℝ, cE (-cI * (x1 : ℂ) * (y1 : ℂ)) * ψ1 y1) := by
    intro x1
    set ψ2 : ℝ → ℂ := fun y2 =>
      ∫ w1 : ℝ, cE (-cI * (x1 : ℂ) * (w1 : ℂ)) * p_47 φ w1 (y2 + s2)
    obtain ⟨hψ2_int, ⟨M2, _, hM2⟩, _⟩ := p_86 hφ_sm hφ_cpt x1 s2
    have hF_eq : (fun x2 : ℝ => ∫ y2 : ℝ, cE (-cI * (x2 : ℂ) * (y2 : ℂ)) * ψ2 y2) =
        (fun x2 : ℝ => cE (cI * (s2 : ℂ) * (x2 : ℂ)) * p_48 φ x1 x2) := by
      ext x2; exact p_83 hφ_sm hφ_cpt x1 x2 s2
    have hhat2 : Integrable (fun x2 : ℝ => |x2| ^ (-(α / 2)) *
        ‖∫ y2 : ℝ, cE (-cI * (x2 : ℂ) * (y2 : ℂ)) * ψ2 y2‖) volume := by
      have hm : AESM (fun x2 : ℝ =>
          ∫ y2 : ℝ, cE (-cI * (x2 : ℂ) * (y2 : ℂ)) * ψ2 y2) volume :=
        p_71 hψ2_int.aestronglyMeasurable
      have hdom := (p_13 (p := -(α / 2)) (q := -4)
        (by linarith) (by linarith)).const_mul (C4 * (1 + |x1|) ^ (-4 : ℝ))
      refine hdom.mono' ((Measurable.aestronglyMeasurable (by measurability)).mul hm.norm)
        (eo fun x2 => ?_)
      rw [nON (by positivity), p_83 hφ_sm hφ_cpt x1 x2 s2, nM, p_65, one_mul]
      have hd := hdec x1 x2; simp only [Nat.cast_ofNat] at hd
      calc |x2| ^ (-(α / 2)) * ‖p_48 φ x1 x2‖
          ≤ |x2| ^ (-(α / 2)) * (C4 * (1 + |x1|) ^ (-4 : ℝ) * (1 + |x2|) ^ (-4 : ℝ)) := by gcongr
        _ = C4 * (1 + |x1|) ^ (-4 : ℝ) * (|x2| ^ (-(α / 2)) * (1 + |x2|) ^ (-4 : ℝ)) := by ring
    have hp := p_44 (γ := α / 2) (by linarith) (by linarith) hψ2_int hM2 hhat2
    have hcongr : ∫ x2 : ℝ, ((|x2| ^ (-(α / 2)) : ℝ) : ℂ) *
          (cE (cI * (s2 : ℂ) * (x2 : ℂ)) * p_48 φ x1 x2) =
        ∫ x2 : ℝ, ((|x2| ^ (-(α / 2)) : ℝ) : ℂ) *
          (∫ y2 : ℝ, cE (-cI * (x2 : ℂ) * (y2 : ℂ)) * ψ2 y2) :=
      ica (eo fun x2 => by
        dsimp only [ψ2]; rw [p_83 hφ_sm hφ_cpt x1 x2 s2])
    rw [show -α / 2 = -(α / 2) by ring, hcongr, hp]; congr 1
    have hprod_yw : Integrable (fun q : ℝ × ℝ =>
        ((|q.1| ^ (α / 2 - 1) : ℝ) : ℂ) *
          (cE (-cI * (x1 : ℂ) * (q.2 : ℂ)) * p_47 φ q.2 (q.1 + s2)))
        (volume.prod volume) := by
      have h1 : Integrable ((Icc (-(R + |s2|)) (R + |s2|)).indicator (fun y2 : ℝ => |y2| ^ (α / 2 -
        1))) volume :=
        (p_10 (p := α / 2 - 1) (R := R + |s2|) (by linarith) (by positivity)).integrable_indicator
          mIcc
      have h2 : Integrable ((Icc (-R) R).indicator (fun _ => M)) volume :=
        (iOC (by rw [volume_Icc]; exact eLT.ne)).integrable_indicator
          mIcc
      have hm : AESM (fun q : ℝ × ℝ =>
          ((|q.1| ^ (α / 2 - 1) : ℝ) : ℂ) *
            (cE (-cI * (x1 : ℂ) * (q.2 : ℂ)) * p_47 φ q.2 (q.1 + s2)))
          (volume.prod volume) :=
        (Measurable.aestronglyMeasurable (by measurability)).mul
          ((Measurable.aestronglyMeasurable (by measurability)).mul
            ((p_70 hφ_sm).comp (ms.prodMk (mf.add mc))).aestronglyMeasurable)
      refine (h1.mul_prod h2).mono' hm (eo fun ⟨y2, w1⟩ => ?_)
      dsimp only
      by_cases hw : w1 ∈ Icc (-R) R
      · by_cases hy : y2 ∈ Icc (-(R + |s2|)) (R + |s2|)
        · rw [iom hy, iom hw, nM, nM,
            cnr, nON (by positivity), p_66, one_mul]
          exact mlml (hM w1 (y2 + s2)) (by positivity)
        · rw [ion hy, zM]
          have hgt : R < |y2 + s2| := by
            rw [mem_Icc] at hy; by_contra hle; push Not at hle
            have := abs_le.mp hle; have hs1 := le_abs_self s2; have hs2 := neg_le_abs s2
            exact hy ⟨by linarith, by linarith⟩
          rw [hsupp w1 (y2 + s2) (Or.inr hgt), mZ, mZ, nZ]
      · rw [ion hw, mZ]
        have hgt : R < |w1| := by
          rw [mem_Icc] at hw; by_contra hle; push Not at hle; exact hw (abs_le.mp hle)
        rw [hsupp w1 (y2 + s2) (Or.inl hgt), mZ, mZ, nZ]
    have hpull : ∀ y2 : ℝ, ((|y2| ^ (α / 2 - 1) : ℝ) : ℂ) * ψ2 y2 =
        ∫ w1 : ℝ, ((|y2| ^ (α / 2 - 1) : ℝ) : ℂ) *
          (cE (-cI * (x1 : ℂ) * (w1 : ℂ)) * p_47 φ w1 (y2 + s2)) := fun y2 => by
      dsimp only [ψ2]; rw [icm]
    have hpull_eq : ∫ y2 : ℝ, ((|y2| ^ (α / 2 - 1) : ℝ) : ℂ) * ψ2 y2 =
        ∫ y2 : ℝ, ∫ w1 : ℝ, ((|y2| ^ (α / 2 - 1) : ℝ) : ℂ) *
          (cE (-cI * (x1 : ℂ) * (w1 : ℂ)) * p_47 φ w1 (y2 + s2)) :=
      ica (eo hpull)
    rw [hpull_eq, iIS hprod_yw, ← icm,
      ← integral_add_right_eq_self (fun w1 : ℝ =>
        ∫ y2 : ℝ, ((|y2| ^ (α / 2 - 1) : ℝ) : ℂ) *
          (cE (-cI * (x1 : ℂ) * (w1 : ℂ)) * p_47 φ w1 (y2 + s2))) s1]
    refine ica (eo fun y1 => ?_)
    dsimp only [ψ1]
    rw [← mul_assoc, ← icm]
    refine ica (eo fun y2 => ?_)
    dsimp only
    have he : cE (-cI * (x1 : ℂ) * ((y1 + s1 : ℝ) : ℂ)) =
        cE (-cI * (s1 : ℂ) * (x1 : ℂ)) *
          cE (-cI * (x1 : ℂ) * (y1 : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [he]; ring
  exact hinner x1
lemma p_88 {α : ℝ} {φ : E2 → ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hφ_sm : ContDiff ℝ (⊤ : ℕ∞) φ) (hφ_cpt : HCS φ) (s1 s2 : ℝ) :
    p_49 α φ s1 s2 =
      (((rieszConst (α / 2)) ^ 2 : ℝ) : ℂ) *
        ∫ w1 : ℝ, ∫ w2 : ℝ,
          ((|s1 - w1| ^ (α / 2 - 1) * |s2 - w2| ^ (α / 2 - 1) : ℝ) : ℂ) * p_47 φ w1 w2 := by
  obtain ⟨⟨R, hR, hsupp⟩, ⟨M, hM_nn, hM⟩, _, _⟩ := p_56 hφ_sm hφ_cpt
  obtain ⟨C4, hC4, hdec⟩ := p_53 hφ_sm hφ_cpt 4
  have hcne : rieszConst (α / 2) ≠ 0 := p_85 (by linarith) (by linarith) (by linarith)
  set ψ1 : ℝ → ℂ := fun y1 =>
    ∫ y2 : ℝ, ((|y2| ^ (α / 2 - 1) : ℝ) : ℂ) * p_47 φ (y1 + s1) (y2 + s2)
  have hinner : ∀ x1 : ℝ,
      ∫ x2 : ℝ, ((|x2| ^ (-α / 2) : ℝ) : ℂ) *
          (cE (cI * (s2 : ℂ) * (x2 : ℂ)) * p_48 φ x1 x2) =
        (rieszConst (α / 2) : ℂ) *
          (cE (-cI * (s1 : ℂ) * (x1 : ℂ)) *
            ∫ y1 : ℝ, cE (-cI * (x1 : ℂ) * (y1 : ℂ)) * ψ1 y1) :=
    fun x1 => p_87 hα0 hα1 hφ_sm hφ_cpt s1 s2 x1
  have houter : ∀ x1 : ℝ, ∫ x2 : ℝ, ((|x1| ^ (-α / 2) * |x2| ^ (-α / 2) : ℝ) : ℂ) *
        (cE (cI * (s1 : ℂ) * (x1 : ℂ)) *
         cE (cI * (s2 : ℂ) * (x2 : ℂ)) * p_48 φ x1 x2) =
      (rieszConst (α / 2) : ℂ) * (((|x1| ^ (-(α / 2)) : ℝ) : ℂ) *
        ∫ y1 : ℝ, cE (-cI * (x1 : ℂ) * (y1 : ℂ)) * ψ1 y1) := by
    intro x1
    have hsimp : (fun x2 : ℝ => ((|x1| ^ (-α / 2) * |x2| ^ (-α / 2) : ℝ) : ℂ) *
          (cE (cI * (s1 : ℂ) * (x1 : ℂ)) *
           cE (cI * (s2 : ℂ) * (x2 : ℂ)) * p_48 φ x1 x2)) =
        (fun x2 : ℝ => (((|x1| ^ (-α / 2) : ℝ) : ℂ) * cE (cI * (s1 : ℂ) * (x1 : ℂ))) *
          (((|x2| ^ (-α / 2) : ℝ) : ℂ) *
            (cE (cI * (s2 : ℂ) * (x2 : ℂ)) * p_48 φ x1 x2))) := by
      ext x2; push_cast; ring
    rw [hsimp, icm, hinner x1]
    have he : cE (cI * (s1 : ℂ) * (x1 : ℂ)) *
        cE (-cI * (s1 : ℂ) * (x1 : ℂ)) = 1 := by
      rw [← Complex.exp_add, show cI * (s1 : ℂ) * (x1 : ℂ) +
        -cI * (s1 : ℂ) * (x1 : ℂ) = 0 by ring, Complex.exp_zero]
    rw [show -α / 2 = -(α / 2) by ring]
    calc (((|x1| ^ (-(α / 2)) : ℝ) : ℂ) * cE (cI * (s1 : ℂ) * (x1 : ℂ))) *
          ((rieszConst (α / 2) : ℂ) * (cE (-cI * (s1 : ℂ) * (x1 : ℂ)) *
            ∫ y1 : ℝ, cE (-cI * (x1 : ℂ) * (y1 : ℂ)) * ψ1 y1))
        = (rieszConst (α / 2) : ℂ) * (((|x1| ^ (-(α / 2)) : ℝ) : ℂ) *
            ((cE (cI * (s1 : ℂ) * (x1 : ℂ)) *
              cE (-cI * (s1 : ℂ) * (x1 : ℂ))) *
              ∫ y1 : ℝ, cE (-cI * (x1 : ℂ) * (y1 : ℂ)) * ψ1 y1)) := by ring
      _ = (rieszConst (α / 2) : ℂ) * (((|x1| ^ (-(α / 2)) : ℝ) : ℂ) *
            ∫ y1 : ℝ, cE (-cI * (x1 : ℂ) * (y1 : ℂ)) * ψ1 y1) := by
          rw [he, one_mul]
  dsimp only [p_49]
  simp_rw [houter, icm]
  set I2 : ℝ := ∫ y2 in Icc (-(R + |s2|)) (R + |s2|), |y2| ^ (α / 2 - 1)
  have hI2_nn : 0 ≤ I2 := sINN mIcc (fun _ _ => by positivity)
  have hψ1_bd : ∀ y1 : ℝ, ‖ψ1 y1‖ ≤ M * I2 := by
    intro y1
    have hdom : Integrable ((Icc (-(R + |s2|)) (R + |s2|)).indicator
        (fun y2 : ℝ => M * |y2| ^ (α / 2 - 1))) volume :=
      IntegrableOn.integrable_indicator
        ((p_10 (p := α / 2 - 1) (R := R + |s2|) (by linarith) (by positivity)).const_mul M)
        mIcc
    have hm : AESM (fun y2 : ℝ =>
        ((|y2| ^ (α / 2 - 1) : ℝ) : ℂ) * p_47 φ (y1 + s1) (y2 + s2)) volume :=
      (Measurable.aestronglyMeasurable (by measurability)).mul
        ((p_70 hφ_sm).comp (mc.prodMk (measurable_id.add mc))).aestronglyMeasurable
    have hint : Integrable (fun y2 : ℝ =>
        ((|y2| ^ (α / 2 - 1) : ℝ) : ℂ) * p_47 φ (y1 + s1) (y2 + s2)) volume := by
      refine hdom.mono' hm (eo fun y2 => ?_)
      by_cases hy : y2 ∈ Icc (-(R + |s2|)) (R + |s2|)
      · rw [iom hy, nM, cnr,
          nON (by positivity), mul_comm]
        exact mlmr (hM (y1 + s1) (y2 + s2)) (by positivity)
      · rw [ion hy]
        have hgt : R < |y2 + s2| := by
          rw [mem_Icc] at hy; by_contra hle; push Not at hle
          have := abs_le.mp hle; have hs1 := le_abs_self s2; have hs2 := neg_le_abs s2
          exact hy ⟨by linarith, by linarith⟩
        rw [hsupp (y1 + s1) (y2 + s2) (Or.inr hgt), mZ, nZ]
    refine (norm_integral_le_integral_norm _).trans ?_
    calc ∫ y2 : ℝ, ‖((|y2| ^ (α / 2 - 1) : ℝ) : ℂ) * p_47 φ (y1 + s1) (y2 + s2)‖
        ≤ ∫ y2 : ℝ, (Icc (-(R + |s2|)) (R + |s2|)).indicator
            (fun y2 : ℝ => M * |y2| ^ (α / 2 - 1)) y2 := by
          refine iMA hint.norm hdom (eo fun y2 => ?_)
          dsimp only
          by_cases hy : y2 ∈ Icc (-(R + |s2|)) (R + |s2|)
          · rw [iom hy, nM, cnr,
              nON (by positivity), mul_comm]
            exact mlmr (hM (y1 + s1) (y2 + s2)) (by positivity)
          · rw [ion hy]
            have hgt : R < |y2 + s2| := by
              rw [mem_Icc] at hy; by_contra hle; push Not at hle
              have := abs_le.mp hle; have hs1 := le_abs_self s2; have hs2 := neg_le_abs s2
              exact hy ⟨by linarith, by linarith⟩
            rw [hsupp (y1 + s1) (y2 + s2) (Or.inr hgt), mZ, nZ]
      _ = M * I2 := by dsimp only [I2]; rw [iInd mIcc, icm]
  have hψ1_int : Integrable ψ1 volume := by
    have hdom : Integrable ((Icc (-(R + |s1|)) (R + |s1|)).indicator (fun _ => M * I2)) volume :=
      (iOC (by rw [volume_Icc]; exact eLT.ne)).integrable_indicator
        mIcc
    have hm : AESM ψ1 volume :=
      ((Measurable.aestronglyMeasurable (by measurability : Measurable (fun q : ℝ × ℝ =>
        ((|q.2| ^ (α / 2 - 1) : ℝ) : ℂ)))).mul
        ((p_70 hφ_sm).comp ((mf.add mc).prodMk
          (ms.add mc))).aestronglyMeasurable).integral_prod_right'
    refine hdom.mono' hm (eo fun y1 => ?_)
    by_cases hy : y1 ∈ Icc (-(R + |s1|)) (R + |s1|)
    · rw [iom hy]; exact hψ1_bd y1
    · rw [ion hy]
      have hgt : R < |y1 + s1| := by
        rw [mem_Icc] at hy; by_contra hle; push Not at hle
        have := abs_le.mp hle; have hs1 := le_abs_self s1; have hs2 := neg_le_abs s1
        exact hy ⟨by linarith, by linarith⟩
      have hz : ∀ y2 : ℝ, ((|y2| ^ (α / 2 - 1) : ℝ) : ℂ) * p_47 φ (y1 + s1) (y2 + s2) = 0 :=
        fun y2 => by rw [hsupp (y1 + s1) (y2 + s2) (Or.inl hgt), mZ]
      dsimp only [ψ1]; simp only [hz, iZr, nZ, le_refl]
  have hhat1 : Integrable (fun x1 : ℝ => |x1| ^ (-(α / 2)) *
      ‖∫ y1 : ℝ, cE (-cI * (x1 : ℂ) * (y1 : ℂ)) * ψ1 y1‖) volume := by
    have hm : AESM (fun x1 : ℝ =>
        ∫ y1 : ℝ, cE (-cI * (x1 : ℂ) * (y1 : ℂ)) * ψ1 y1) volume :=
      p_71 hψ1_int.aestronglyMeasurable
    set J2 : ℝ := ∫ x2 : ℝ, |x2| ^ (-(α / 2)) * (1 + |x2|) ^ (-4 : ℝ)
    have hdom := (p_13 (p := -(α / 2)) (q := -4)
      (by linarith) (by linarith)).const_mul (|rieszConst (α / 2)|⁻¹ * C4 * J2)
    refine hdom.mono' ((Measurable.aestronglyMeasurable (by measurability)).mul hm.norm)
      (eo fun x1 => ?_)
    rw [nON (by positivity)]
    have hnorm_eq : |rieszConst (α / 2)| *
          ‖∫ y1 : ℝ, cE (-cI * (x1 : ℂ) * (y1 : ℂ)) * ψ1 y1‖ =
        ‖∫ x2 : ℝ, ((|x2| ^ (-α / 2) : ℝ) : ℂ) *
          (cE (cI * (s2 : ℂ) * (x2 : ℂ)) * p_48 φ x1 x2)‖ := by
      have := congrArg norm (hinner x1)
      rw [nM, nM, cnr, nea,
        p_66, one_mul] at this
      exact this.symm
    have hdom2 : Integrable (fun x2 : ℝ =>
        C4 * (1 + |x1|) ^ (-4 : ℝ) * (|x2| ^ (-(α / 2)) * (1 + |x2|) ^ (-4 : ℝ))) volume :=
      (p_13 (p := -(α / 2)) (q := -4)
        (by linarith) (by linarith)).const_mul _
    have hint2 : Integrable (fun x2 : ℝ => ((|x2| ^ (-α / 2) : ℝ) : ℂ) *
        (cE (cI * (s2 : ℂ) * (x2 : ℂ)) * p_48 φ x1 x2)) volume := by
      have hm2 : AESM (fun x2 : ℝ =>
          cE (cI * (s2 : ℂ) * (x2 : ℂ)) * p_48 φ x1 x2) volume := by
        have heq : (fun x2 : ℝ => cE (cI * (s2 : ℂ) * (x2 : ℂ)) * p_48 φ x1 x2) =
            (fun x2 : ℝ => ∫ y2 : ℝ, cE (-cI * (x2 : ℂ) * (y2 : ℂ)) *
              (∫ w1 : ℝ, cE (-cI * (x1 : ℂ) * (w1 : ℂ)) * p_47 φ w1 (y2 + s2))) := by
          ext x2; exact (p_83 hφ_sm hφ_cpt x1 x2 s2).symm
        rw [heq]
        obtain ⟨hψ2_int, _, _⟩ := p_86 hφ_sm hφ_cpt x1 s2
        exact p_71 hψ2_int.aestronglyMeasurable
      refine hdom2.mono' ((Measurable.aestronglyMeasurable (by measurability)).mul hm2)
        (eo fun x2 => ?_)
      rw [nM, nM, cnr, nON (by positivity),
        p_65, one_mul, show -α / 2 = -(α / 2) by ring]
      have hd := hdec x1 x2; simp only [Nat.cast_ofNat] at hd
      calc |x2| ^ (-(α / 2)) * ‖p_48 φ x1 x2‖
          ≤ |x2| ^ (-(α / 2)) * (C4 * (1 + |x1|) ^ (-4 : ℝ) * (1 + |x2|) ^ (-4 : ℝ)) := by gcongr
        _ = C4 * (1 + |x1|) ^ (-4 : ℝ) * (|x2| ^ (-(α / 2)) * (1 + |x2|) ^ (-4 : ℝ)) := by ring
    have hle2 : ‖∫ x2 : ℝ, ((|x2| ^ (-α / 2) : ℝ) : ℂ) *
          (cE (cI * (s2 : ℂ) * (x2 : ℂ)) * p_48 φ x1 x2)‖ ≤
        C4 * (1 + |x1|) ^ (-4 : ℝ) * J2 := by
      refine (norm_integral_le_integral_norm _).trans ?_
      rw [← icm]
      refine iMA hint2.norm hdom2 (eo fun x2 => ?_)
      dsimp only; rw [nM, nM, cnr, nON (by positivity),
        p_65, one_mul, show -α / 2 = -(α / 2) by ring]
      have hd := hdec x1 x2; simp only [Nat.cast_ofNat] at hd
      calc |x2| ^ (-(α / 2)) * ‖p_48 φ x1 x2‖
          ≤ |x2| ^ (-(α / 2)) * (C4 * (1 + |x1|) ^ (-4 : ℝ) * (1 + |x2|) ^ (-4 : ℝ)) := by gcongr
        _ = C4 * (1 + |x1|) ^ (-4 : ℝ) * (|x2| ^ (-(α / 2)) * (1 + |x2|) ^ (-4 : ℝ)) := by ring
    have hbd1 : ‖∫ y1 : ℝ, cE (-cI * (x1 : ℂ) * (y1 : ℂ)) * ψ1 y1‖ ≤
        |rieszConst (α / 2)|⁻¹ * C4 * J2 * (1 + |x1|) ^ (-4 : ℝ) := by
      have hcpos : 0 < |rieszConst (α / 2)| := abs_pos.mpr hcne
      calc ‖∫ y1 : ℝ, cE (-cI * (x1 : ℂ) * (y1 : ℂ)) * ψ1 y1‖
          = |rieszConst (α / 2)|⁻¹ * (|rieszConst (α / 2)| *
              ‖∫ y1 : ℝ, cE (-cI * (x1 : ℂ) * (y1 : ℂ)) * ψ1 y1‖) := by
            rw [inv_mul_cancel_left₀ hcpos.ne']
        _ = |rieszConst (α / 2)|⁻¹ * ‖∫ x2 : ℝ, ((|x2| ^ (-α / 2) : ℝ) : ℂ) *
              (cE (cI * (s2 : ℂ) * (x2 : ℂ)) * p_48 φ x1 x2)‖ := by rw [hnorm_eq]
        _ ≤ |rieszConst (α / 2)|⁻¹ * (C4 * (1 + |x1|) ^ (-4 : ℝ) * J2) :=
            mlml hle2 (inv_nonneg.mpr hcpos.le)
        _ = |rieszConst (α / 2)|⁻¹ * C4 * J2 * (1 + |x1|) ^ (-4 : ℝ) := by ring
    calc |x1| ^ (-(α / 2)) * ‖∫ y1 : ℝ, cE (-cI * (x1 : ℂ) * (y1 : ℂ)) * ψ1 y1‖
        ≤ |x1| ^ (-(α / 2)) * (|rieszConst (α / 2)|⁻¹ * C4 * J2 * (1 + |x1|) ^ (-4 : ℝ)) := by
          gcongr
      _ = |rieszConst (α / 2)|⁻¹ * C4 * J2 * (|x1| ^ (-(α / 2)) * (1 + |x1|) ^ (-4 : ℝ)) := by ring
  rw [p_44 (γ := α / 2) (by linarith) (by linarith) hψ1_int hψ1_bd hhat1,
    ← mul_assoc, show (rieszConst (α / 2) : ℂ) * (rieszConst (α / 2) : ℂ) =
      (((rieszConst (α / 2)) ^ 2 : ℝ) : ℂ) by push_cast; ring]
  congr 1
  rw [← integral_add_right_eq_self (fun w1 : ℝ => ∫ w2 : ℝ,
    ((|s1 - w1| ^ (α / 2 - 1) * |s2 - w2| ^ (α / 2 - 1) : ℝ) : ℂ) * p_47 φ w1 w2) s1]
  refine ica (eo fun y1 => ?_)
  dsimp only [ψ1]
  rw [← icm, ← integral_add_right_eq_self (fun w2 : ℝ =>
    ((|s1 - (y1 + s1)| ^ (α / 2 - 1) * |s2 - w2| ^ (α / 2 - 1) : ℝ) : ℂ) * p_47 φ (y1 + s1) w2) s2]
  refine ica (eo fun y2 => ?_)
  dsimp only
  rw [show s1 - (y1 + s1) = -y1 by ring, abs_neg,
    show s2 - (y2 + s2) = -y2 by ring, abs_neg]
  push_cast; ring
lemma p_89 {α : ℝ} {φ : E2 → ℝ} (hα1 : -1 / 2 < α) (hα0 : α < 0)
    (hφ_sm : ContDiff ℝ (⊤ : ℕ∞) φ) (hφ_cpt : HCS φ) (s1 s2 x1 : ℝ) :
    ∫ x2 : ℝ, ((|x2| ^ (-α / 2) : ℝ) : ℂ) *
        (cE (cI * (s2 : ℂ) * (x2 : ℂ)) * p_48 φ x1 x2) =
      (rieszConst (α / 2) : ℂ) *
        (cE (-cI * (s1 : ℂ) * (x1 : ℂ)) *
          ∫ y1 : ℝ, cE (-cI * (x1 : ℂ) * (y1 : ℂ)) *
            (∫ y2 : ℝ, ((|y2| ^ (α / 2 - 1) : ℝ) : ℂ) *
              (p_47 φ (y1 + s1) (y2 + s2) - p_47 φ (y1 + s1) s2))) := by
  obtain ⟨⟨R, hR, hsupp⟩, ⟨M, hM_nn, hM⟩, ⟨L1, hL1_nn, hL1a, hL1b⟩, ⟨L2, hL2_nn, hL2⟩⟩ :=
    p_56 hφ_sm hφ_cpt
  obtain ⟨C4, hC4, hdec⟩ := p_53 hφ_sm hφ_cpt 4
  have hcne : rieszConst (α / 2) ≠ 0 := p_85 (by linarith) (by linarith) (by linarith)
  have hwt_int : ∀ A B : ℝ, 0 ≤ A → 0 ≤ B →
      Integrable (fun y : ℝ =>
        (Icc (-1 : ℝ) 1).indicator (fun y => A * |y| ^ (α / 2)) y +
        (Icc (-1 : ℝ) 1)ᶜ.indicator (fun y => B * |y| ^ (α / 2 - 1)) y) volume := fun A B _ _ => by
    have h1 := IntegrableOn.integrable_indicator
      ((p_10 (p := α / 2) (R := 1) (by linarith) zL1).const_mul A)
      mIcc
    have h2 := IntegrableOn.integrable_indicator
      ((p_33 (p := α / 2 - 1) (by linarith)).const_mul B)
      mIcc.compl
    exact h1.add h2
  set ψ1 : ℝ → ℂ := fun y1 =>
    ∫ y2 : ℝ, ((|y2| ^ (α / 2 - 1) : ℝ) : ℂ) * (p_47 φ (y1 + s1) (y2 + s2) - p_47 φ (y1 + s1) s2)
  have hinner : ∀ x1 : ℝ,
      ∫ x2 : ℝ, ((|x2| ^ (-α / 2) : ℝ) : ℂ) *
          (cE (cI * (s2 : ℂ) * (x2 : ℂ)) * p_48 φ x1 x2) =
        (rieszConst (α / 2) : ℂ) *
          (cE (-cI * (s1 : ℂ) * (x1 : ℂ)) *
            ∫ y1 : ℝ, cE (-cI * (x1 : ℂ) * (y1 : ℂ)) * ψ1 y1) := by
    intro x1
    set ψ2 : ℝ → ℂ := fun y2 =>
      ∫ w1 : ℝ, cE (-cI * (x1 : ℂ) * (w1 : ℂ)) * p_47 φ w1 (y2 + s2)
    obtain ⟨hψ2_int, ⟨M2, _, hM2⟩, ⟨L2', _, hL2'⟩⟩ :=
      p_86 hφ_sm hφ_cpt x1 s2
    have hF_eq : (fun x2 : ℝ => ∫ y2 : ℝ, cE (-cI * (x2 : ℂ) * (y2 : ℂ)) * ψ2 y2) =
        (fun x2 : ℝ => cE (cI * (s2 : ℂ) * (x2 : ℂ)) * p_48 φ x1 x2) := by
      ext x2; exact p_83 hφ_sm hφ_cpt x1 x2 s2
    have hmF : AESM (fun x2 : ℝ =>
        ∫ y2 : ℝ, cE (-cI * (x2 : ℂ) * (y2 : ℂ)) * ψ2 y2) volume :=
      p_71 hψ2_int.aestronglyMeasurable
    have hhat0 : Integrable (fun x2 : ℝ =>
        ∫ y2 : ℝ, cE (-cI * (x2 : ℂ) * (y2 : ℂ)) * ψ2 y2) volume := by
      refine ((p_12 (by norm_num : (-4 : ℝ) < -1)).const_mul
        (C4 * (1 + |x1|) ^ (-4 : ℝ))).mono' hmF (eo fun x2 => ?_)
      rw [p_83 hφ_sm hφ_cpt x1 x2 s2, nM, p_65, one_mul]
      have hd := hdec x1 x2; simp only [Nat.cast_ofNat] at hd; exact hd
    have hhat2 : Integrable (fun x2 : ℝ => |x2| ^ (-(α / 2)) *
        ‖∫ y2 : ℝ, cE (-cI * (x2 : ℂ) * (y2 : ℂ)) * ψ2 y2‖) volume := by
      have hdom := (p_13 (p := -(α / 2)) (q := -4)
        (by linarith) (by linarith)).const_mul (C4 * (1 + |x1|) ^ (-4 : ℝ))
      refine hdom.mono' ((Measurable.aestronglyMeasurable (by measurability)).mul hmF.norm)
        (eo fun x2 => ?_)
      rw [nON (by positivity), p_83 hφ_sm hφ_cpt x1 x2 s2, nM, p_65, one_mul]
      have hd := hdec x1 x2; simp only [Nat.cast_ofNat] at hd
      calc |x2| ^ (-(α / 2)) * ‖p_48 φ x1 x2‖
          ≤ |x2| ^ (-(α / 2)) * (C4 * (1 + |x1|) ^ (-4 : ℝ) * (1 + |x2|) ^ (-4 : ℝ)) := by gcongr
        _ = C4 * (1 + |x1|) ^ (-4 : ℝ) * (|x2| ^ (-(α / 2)) * (1 + |x2|) ^ (-4 : ℝ)) := by ring
    have hp := p_46 (γ := α / 2) (by linarith) (by linarith)
      hψ2_int hM2 hL2' hhat0 hhat2
    have hcongr : ∫ x2 : ℝ, ((|x2| ^ (-(α / 2)) : ℝ) : ℂ) *
          (cE (cI * (s2 : ℂ) * (x2 : ℂ)) * p_48 φ x1 x2) =
        ∫ x2 : ℝ, ((|x2| ^ (-(α / 2)) : ℝ) : ℂ) *
          (∫ y2 : ℝ, cE (-cI * (x2 : ℂ) * (y2 : ℂ)) * ψ2 y2) :=
      ica (eo fun x2 => by
        dsimp only [ψ2]; rw [p_83 hφ_sm hφ_cpt x1 x2 s2])
    rw [show -α / 2 = -(α / 2) by ring, hcongr, hp]; congr 1
    have hI_w1 : ∀ y2 : ℝ, Integrable (fun w1 : ℝ =>
        cE (-cI * (x1 : ℂ) * (w1 : ℂ)) * p_47 φ w1 (y2 + s2)) volume := fun y2 => by
      have hdom : Integrable ((Icc (-R) R).indicator (fun _ => M)) volume :=
        (iOC (by rw [volume_Icc]; exact eLT.ne)).integrable_indicator
          mIcc
      have hm : AESM (fun w1 : ℝ =>
          cE (-cI * (x1 : ℂ) * (w1 : ℂ)) * p_47 φ w1 (y2 + s2)) volume :=
        (Measurable.aestronglyMeasurable (by measurability)).mul
          ((p_70 hφ_sm).comp (measurable_id.prodMk mc)).aestronglyMeasurable
      refine hdom.mono' hm (eo fun w1 => ?_)
      by_cases hw : w1 ∈ Icc (-R) R
      · rw [iom hw, nM, p_66, one_mul]; exact hM w1 (y2 + s2)
      · rw [ion hw, hsupp w1 (y2 + s2) (Or.inl (by
          rw [mem_Icc] at hw; by_contra hle; push Not at hle; exact hw (abs_le.mp hle))),
          mZ, nZ]
    have hprod_yw : Integrable (fun q : ℝ × ℝ =>
        ((|q.1| ^ (α / 2 - 1) : ℝ) : ℂ) *
          (cE (-cI * (x1 : ℂ) * (q.2 : ℂ)) *
            (p_47 φ q.2 (q.1 + s2) - p_47 φ q.2 s2))) (volume.prod volume) := by
      have h1 := hwt_int L1 (2 * M) hL1_nn (by positivity)
      have h2 : Integrable ((Icc (-R) R).indicator (fun _ => (1 : ℝ))) volume :=
        (iOC (by rw [volume_Icc]; exact eLT.ne)).integrable_indicator
          mIcc
      have hm : AESM (fun q : ℝ × ℝ =>
          ((|q.1| ^ (α / 2 - 1) : ℝ) : ℂ) *
            (cE (-cI * (x1 : ℂ) * (q.2 : ℂ)) *
              (p_47 φ q.2 (q.1 + s2) - p_47 φ q.2 s2))) (volume.prod volume) := by
        refine (Measurable.aestronglyMeasurable (by measurability)).mul
          ((Measurable.aestronglyMeasurable (by measurability)).mul ?_)
        exact (((p_70 hφ_sm).comp (ms.prodMk (mf.add mc))).sub
          ((p_70 hφ_sm).comp (ms.prodMk mc))).aestronglyMeasurable
      refine (h1.mul_prod h2).mono' hm ?_
      filter_upwards with ⟨y2, w1⟩
      dsimp only
      by_cases hw : w1 ∈ Icc (-R) R
      · rw [iom hw, mul_one, nM, nM, cnr,
          nON (by positivity), p_66, one_mul]
        by_cases hy : y2 ∈ Icc (-1 : ℝ) 1
        · rw [iom hy, ion (notMem_compl_iff.mpr hy), add_zero]
          have hlip := hL1b w1 s2 (y2 + s2); rw [show y2 + s2 - s2 = y2 by ring] at hlip
          by_cases hy0 : y2 = 0
          · subst hy0; simp; exact mNN hL1_nn (rpn (le_refl 0) _)
          · have hpow : |y2| ^ (α / 2 - 1) * |y2| = |y2| ^ (α / 2) := by
              calc |y2| ^ (α / 2 - 1) * |y2|
                  = |y2| ^ (α / 2 - 1) * |y2| ^ (1 : ℝ) := by rw [rpow_one]
                _ = |y2| ^ ((α / 2 - 1) + 1) := (rpa (abs_pos.mpr hy0) _ _).symm
                _ = |y2| ^ (α / 2) := by congr 1; ring
            calc |y2| ^ (α / 2 - 1) * ‖p_47 φ w1 (y2 + s2) - p_47 φ w1 s2‖
                ≤ |y2| ^ (α / 2 - 1) * (L1 * |y2|) := mlml hlip (by positivity)
              _ = L1 * (|y2| ^ (α / 2 - 1) * |y2|) := by ring
              _ = L1 * |y2| ^ (α / 2) := by rw [hpow]
        · rw [ion hy, iom (mem_compl hy), zero_add]
          have hsub : ‖p_47 φ w1 (y2 + s2) - p_47 φ w1 s2‖ ≤ 2 * M := by
            calc ‖p_47 φ w1 (y2 + s2) - p_47 φ w1 s2‖
                ≤ ‖p_47 φ w1 (y2 + s2)‖ + ‖p_47 φ w1 s2‖ := norm_sub_le _ _
              _ ≤ M + M := add_le_add (hM _ _) (hM _ _)
              _ = 2 * M := by ring
          calc |y2| ^ (α / 2 - 1) * ‖p_47 φ w1 (y2 + s2) - p_47 φ w1 s2‖
              ≤ |y2| ^ (α / 2 - 1) * (2 * M) := mlml hsub (by positivity)
            _ = 2 * M * |y2| ^ (α / 2 - 1) := by ring
      · rw [ion hw, mZ]
        have hgt : R < |w1| := by
          rw [mem_Icc] at hw; by_contra hle; push Not at hle; exact hw (abs_le.mp hle)
        rw [hsupp w1 (y2 + s2) (Or.inl hgt), hsupp w1 s2 (Or.inl hgt), sub_self, mZ, mZ,
          nZ]
    have hpull : ∀ y2 : ℝ, ((|y2| ^ (α / 2 - 1) : ℝ) : ℂ) * (ψ2 y2 - ψ2 0) =
        ∫ w1 : ℝ, ((|y2| ^ (α / 2 - 1) : ℝ) : ℂ) *
          (cE (-cI * (x1 : ℂ) * (w1 : ℂ)) *
            (p_47 φ w1 (y2 + s2) - p_47 φ w1 s2)) := fun y2 => by
      dsimp only [ψ2]
      rw [← integral_sub (hI_w1 y2) (hI_w1 0), ← icm]
      refine ica (eo fun w1 => ?_)
      dsimp only; rw [zero_add, ← mul_sub]
    have hpull_eq : ∫ y2 : ℝ, ((|y2| ^ (α / 2 - 1) : ℝ) : ℂ) * (ψ2 y2 - ψ2 0) =
        ∫ y2 : ℝ, ∫ w1 : ℝ, ((|y2| ^ (α / 2 - 1) : ℝ) : ℂ) *
          (cE (-cI * (x1 : ℂ) * (w1 : ℂ)) *
            (p_47 φ w1 (y2 + s2) - p_47 φ w1 s2)) :=
      ica (eo hpull)
    rw [hpull_eq, iIS hprod_yw, ← icm,
      ← integral_add_right_eq_self (fun w1 : ℝ =>
        ∫ y2 : ℝ, ((|y2| ^ (α / 2 - 1) : ℝ) : ℂ) *
          (cE (-cI * (x1 : ℂ) * (w1 : ℂ)) *
            (p_47 φ w1 (y2 + s2) - p_47 φ w1 s2))) s1]
    refine ica (eo fun y1 => ?_)
    dsimp only [ψ1]
    rw [← mul_assoc, ← icm]
    refine ica (eo fun y2 => ?_)
    dsimp only
    have he : cE (-cI * (x1 : ℂ) * ((y1 + s1 : ℝ) : ℂ)) =
        cE (-cI * (s1 : ℂ) * (x1 : ℂ)) *
          cE (-cI * (x1 : ℂ) * (y1 : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [he]; ring
  exact hinner x1
lemma p_90 {α : ℝ} {φ : E2 → ℝ} (hα1 : -1 / 2 < α) (hα0 : α < 0)
    (hφ_sm : ContDiff ℝ (⊤ : ℕ∞) φ) (hφ_cpt : HCS φ) (s1 s2 : ℝ) :
    let ψ1 : ℝ → ℂ := fun y1 =>
      ∫ y2 : ℝ, ((|y2| ^ (α / 2 - 1) : ℝ) : ℂ) * (p_47 φ (y1 + s1) (y2 + s2) - p_47 φ (y1 + s1) s2)
    (∀ y1 : ℝ, Integrable (fun y2 : ℝ =>
      ((|y2| ^ (α / 2 - 1) : ℝ) : ℂ) * (p_47 φ (y1 + s1) (y2 + s2) - p_47 φ (y1 + s1) s2)) volume) ∧
    Integrable ψ1 volume ∧
    (∃ B1 : ℝ, ∀ y1 : ℝ, ‖ψ1 y1‖ ≤ B1) ∧
    (∃ B2 : ℝ, ∀ y1 : ℝ, ‖ψ1 y1 - ψ1 0‖ ≤ B2 * |y1|) := by
  obtain ⟨⟨R, hR, hsupp⟩, ⟨M, hM_nn, hM⟩, ⟨L1, hL1_nn, hL1a, hL1b⟩, ⟨L2, hL2_nn, hL2⟩⟩ :=
    p_56 hφ_sm hφ_cpt
  have hwt_int : ∀ A B : ℝ, 0 ≤ A → 0 ≤ B →
      Integrable (fun y : ℝ =>
        (Icc (-1 : ℝ) 1).indicator (fun y => A * |y| ^ (α / 2)) y +
        (Icc (-1 : ℝ) 1)ᶜ.indicator (fun y => B * |y| ^ (α / 2 - 1)) y) volume := fun A B _ _ => by
    have h1 := IntegrableOn.integrable_indicator
      ((p_10 (p := α / 2) (R := 1) (by linarith) zL1).const_mul A)
      mIcc
    have h2 := IntegrableOn.integrable_indicator
      ((p_33 (p := α / 2 - 1) (by linarith)).const_mul B)
      mIcc.compl
    exact h1.add h2
  intro ψ1
  have hI_y2 : ∀ y1 : ℝ, Integrable (fun y2 : ℝ =>
      ((|y2| ^ (α / 2 - 1) : ℝ) : ℂ) *
        (p_47 φ (y1 + s1) (y2 + s2) - p_47 φ (y1 + s1) s2)) volume := by
    intro y1
    have hdom := hwt_int L1 (2 * M) hL1_nn (by positivity)
    have hm : AESM (fun y2 : ℝ =>
        ((|y2| ^ (α / 2 - 1) : ℝ) : ℂ) *
          (p_47 φ (y1 + s1) (y2 + s2) - p_47 φ (y1 + s1) s2)) volume :=
      (Measurable.aestronglyMeasurable (by measurability)).mul
        ((((p_70 hφ_sm).comp (mc.prodMk (measurable_id.add mc))).sub
          mc).aestronglyMeasurable)
    refine hdom.mono' hm (eo fun y2 => ?_)
    rw [nM, cnr, nON (by positivity)]
    by_cases hy : y2 ∈ Icc (-1 : ℝ) 1
    · rw [iom hy, ion (notMem_compl_iff.mpr hy), add_zero]
      have hlip := hL1b (y1 + s1) s2 (y2 + s2); rw [show y2 + s2 - s2 = y2 by ring] at hlip
      by_cases hy0 : y2 = 0
      · subst hy0; simp; exact mNN hL1_nn (rpn (le_refl 0) _)
      · have hpow : |y2| ^ (α / 2 - 1) * |y2| = |y2| ^ (α / 2) := by
          calc |y2| ^ (α / 2 - 1) * |y2| = |y2| ^ (α / 2 - 1) * |y2| ^ (1 : ℝ) := by rw [rpow_one]
            _ = |y2| ^ ((α / 2 - 1) + 1) := (rpa (abs_pos.mpr hy0) _ _).symm
            _ = |y2| ^ (α / 2) := by congr 1; ring
        calc |y2| ^ (α / 2 - 1) * ‖p_47 φ (y1 + s1) (y2 + s2) - p_47 φ (y1 + s1) s2‖
            ≤ |y2| ^ (α / 2 - 1) * (L1 * |y2|) := mlml hlip (by positivity)
          _ = L1 * (|y2| ^ (α / 2 - 1) * |y2|) := by ring
          _ = L1 * |y2| ^ (α / 2) := by rw [hpow]
    · rw [ion hy, iom (mem_compl hy), zero_add]
      have hsub : ‖p_47 φ (y1 + s1) (y2 + s2) - p_47 φ (y1 + s1) s2‖ ≤ 2 * M := by
        calc ‖p_47 φ (y1 + s1) (y2 + s2) - p_47 φ (y1 + s1) s2‖
            ≤ ‖p_47 φ (y1 + s1) (y2 + s2)‖ + ‖p_47 φ (y1 + s1) s2‖ := norm_sub_le _ _
          _ ≤ M + M := add_le_add (hM _ _) (hM _ _)
          _ = 2 * M := by ring
      calc |y2| ^ (α / 2 - 1) * ‖p_47 φ (y1 + s1) (y2 + s2) - p_47 φ (y1 + s1) s2‖
          ≤ |y2| ^ (α / 2 - 1) * (2 * M) := mlml hsub (by positivity)
        _ = 2 * M * |y2| ^ (α / 2 - 1) := by ring
  set B1 : ℝ := ∫ y2 : ℝ, ((Icc (-1 : ℝ) 1).indicator (fun y => L1 * |y| ^ (α / 2)) y2 +
    (Icc (-1 : ℝ) 1)ᶜ.indicator (fun y => 2 * M * |y| ^ (α / 2 - 1)) y2)
  have hψ1_bd : ∀ y1 : ℝ, ‖ψ1 y1‖ ≤ B1 := fun y1 => by
    have hdom := hwt_int L1 (2 * M) hL1_nn (by positivity)
    refine (norm_integral_le_integral_norm _).trans
      (iMA (hI_y2 y1).norm hdom (eo fun y2 => ?_))
    dsimp only; rw [nM, cnr, nON (by positivity)]
    by_cases hy : y2 ∈ Icc (-1 : ℝ) 1
    · rw [iom hy, ion (notMem_compl_iff.mpr hy), add_zero]
      have hlip := hL1b (y1 + s1) s2 (y2 + s2); rw [show y2 + s2 - s2 = y2 by ring] at hlip
      by_cases hy0 : y2 = 0
      · subst hy0; simp; exact mNN hL1_nn (rpn (le_refl 0) _)
      · have hpow : |y2| ^ (α / 2 - 1) * |y2| = |y2| ^ (α / 2) := by
          calc |y2| ^ (α / 2 - 1) * |y2| = |y2| ^ (α / 2 - 1) * |y2| ^ (1 : ℝ) := by rw [rpow_one]
            _ = |y2| ^ ((α / 2 - 1) + 1) := (rpa (abs_pos.mpr hy0) _ _).symm
            _ = |y2| ^ (α / 2) := by congr 1; ring
        calc |y2| ^ (α / 2 - 1) * ‖p_47 φ (y1 + s1) (y2 + s2) - p_47 φ (y1 + s1) s2‖
            ≤ |y2| ^ (α / 2 - 1) * (L1 * |y2|) := mlml hlip (by positivity)
          _ = L1 * (|y2| ^ (α / 2 - 1) * |y2|) := by ring
          _ = L1 * |y2| ^ (α / 2) := by rw [hpow]
    · rw [ion hy, iom (mem_compl hy), zero_add]
      have hsub : ‖p_47 φ (y1 + s1) (y2 + s2) - p_47 φ (y1 + s1) s2‖ ≤ 2 * M := by
        calc ‖p_47 φ (y1 + s1) (y2 + s2) - p_47 φ (y1 + s1) s2‖
            ≤ ‖p_47 φ (y1 + s1) (y2 + s2)‖ + ‖p_47 φ (y1 + s1) s2‖ := norm_sub_le _ _
          _ ≤ M + M := add_le_add (hM _ _) (hM _ _)
          _ = 2 * M := by ring
      calc |y2| ^ (α / 2 - 1) * ‖p_47 φ (y1 + s1) (y2 + s2) - p_47 φ (y1 + s1) s2‖
          ≤ |y2| ^ (α / 2 - 1) * (2 * M) := mlml hsub (by positivity)
        _ = 2 * M * |y2| ^ (α / 2 - 1) := by ring
  have hψ1_int : Integrable ψ1 volume := by
    have hdom : Integrable ((Icc (-(R + |s1|)) (R + |s1|)).indicator (fun _ => B1)) volume :=
      (iOC (by rw [volume_Icc]; exact eLT.ne)).integrable_indicator
        mIcc
    have hm : AESM ψ1 volume :=
      ((Measurable.aestronglyMeasurable (by measurability : Measurable (fun q : ℝ × ℝ =>
        ((|q.2| ^ (α / 2 - 1) : ℝ) : ℂ)))).mul
        ((((p_70 hφ_sm).comp ((mf.add mc).prodMk
          (ms.add mc))).sub
          ((p_70 hφ_sm).comp ((mf.add mc).prodMk
            mc))).aestronglyMeasurable)).integral_prod_right'
    refine hdom.mono' hm (eo fun y1 => ?_)
    by_cases hy : y1 ∈ Icc (-(R + |s1|)) (R + |s1|)
    · rw [iom hy]; exact hψ1_bd y1
    · rw [ion hy]
      have hgt : R < |y1 + s1| := by
        rw [mem_Icc] at hy; by_contra hle; push Not at hle
        have := abs_le.mp hle; have hs1 := le_abs_self s1; have hs2 := neg_le_abs s1
        exact hy ⟨by linarith, by linarith⟩
      have hz : ∀ y2 : ℝ, ((|y2| ^ (α / 2 - 1) : ℝ) : ℂ) *
          (p_47 φ (y1 + s1) (y2 + s2) - p_47 φ (y1 + s1) s2) = 0 :=
        fun y2 => by rw [hsupp (y1 + s1) (y2 + s2) (Or.inl hgt), hsupp (y1 + s1) s2 (Or.inl hgt),
          sub_self, mZ]
      dsimp only [ψ1]; simp only [hz, iZr, nZ, le_refl]
  set B2 : ℝ := ∫ y2 : ℝ, ((Icc (-1 : ℝ) 1).indicator (fun y => L2 * |y| ^ (α / 2)) y2 +
    (Icc (-1 : ℝ) 1)ᶜ.indicator (fun y => 2 * L1 * |y| ^ (α / 2 - 1)) y2)
  have hψ1_lip : ∀ y1 : ℝ, ‖ψ1 y1 - ψ1 0‖ ≤ B2 * |y1| := fun y1 => by
    dsimp only [ψ1]
    rw [← integral_sub (hI_y2 y1) (hI_y2 0)]
    have hdom := (hwt_int L2 (2 * L1) hL2_nn (by positivity)).mul_const |y1|
    refine (norm_integral_le_integral_norm _).trans ?_
    rw [← integral_mul_const]
    refine iMA ((hI_y2 y1).sub (hI_y2 0)).norm hdom (eo fun y2 => ?_)
    dsimp only
    rw [zero_add, ← mul_sub, nM, cnr, nON (by positivity)]
    have hrew : p_47 φ (y1 + s1) (y2 + s2) - p_47 φ (y1 + s1) s2 -
        (p_47 φ s1 (y2 + s2) - p_47 φ s1 s2) =
        p_47 φ (y1 + s1) (y2 + s2) - p_47 φ s1 (y2 + s2) - p_47 φ (y1 + s1) s2 + p_47 φ s1 s2 := by
      ring
    rw [hrew]
    by_cases hy : y2 ∈ Icc (-1 : ℝ) 1
    · rw [iom hy, ion (notMem_compl_iff.mpr hy), add_zero]
      have hmx := hL2 s1 (y1 + s1) s2 (y2 + s2)
      rw [show y1 + s1 - s1 = y1 by ring, show y2 + s2 - s2 = y2 by ring] at hmx
      by_cases hy0 : y2 = 0
      · subst hy0; simp; exact mNN (mNN hL2_nn (rpn (le_refl 0) _)) (aNN _)
      · have hpow : |y2| ^ (α / 2 - 1) * |y2| = |y2| ^ (α / 2) := by
          calc |y2| ^ (α / 2 - 1) * |y2| = |y2| ^ (α / 2 - 1) * |y2| ^ (1 : ℝ) := by rw [rpow_one]
            _ = |y2| ^ ((α / 2 - 1) + 1) := (rpa (abs_pos.mpr hy0) _ _).symm
            _ = |y2| ^ (α / 2) := by congr 1; ring
        calc |y2| ^ (α / 2 - 1) *
              ‖p_47 φ (y1 + s1) (y2 + s2) - p_47 φ s1 (y2 + s2) - p_47 φ (y1 + s1) s2 +
                p_47 φ s1 s2‖
            ≤ |y2| ^ (α / 2 - 1) * (L2 * |y1| * |y2|) := mlml hmx (by positivity)
          _ = L2 * (|y2| ^ (α / 2 - 1) * |y2|) * |y1| := by ring
          _ = L2 * |y2| ^ (α / 2) * |y1| := by rw [hpow]
    · rw [ion hy, iom (mem_compl hy), zero_add]
      have h1a := hL1a s1 (y1 + s1) (y2 + s2); rw [show y1 + s1 - s1 = y1 by ring] at h1a
      have h1b := hL1a s1 (y1 + s1) s2; rw [show y1 + s1 - s1 = y1 by ring] at h1b
      have hsub : ‖p_47 φ (y1 + s1) (y2 + s2) - p_47 φ s1 (y2 + s2) -
            p_47 φ (y1 + s1) s2 + p_47 φ s1 s2‖ ≤ 2 * L1 * |y1| := by
        have hr : p_47 φ (y1 + s1) (y2 + s2) - p_47 φ s1 (y2 + s2) -
            p_47 φ (y1 + s1) s2 + p_47 φ s1 s2 =
            (p_47 φ (y1 + s1) (y2 + s2) - p_47 φ s1 (y2 + s2)) -
              (p_47 φ (y1 + s1) s2 - p_47 φ s1 s2) := by ring
        rw [hr]
        calc ‖(p_47 φ (y1 + s1) (y2 + s2) - p_47 φ s1 (y2 + s2)) -
                (p_47 φ (y1 + s1) s2 - p_47 φ s1 s2)‖
            ≤ ‖p_47 φ (y1 + s1) (y2 + s2) - p_47 φ s1 (y2 + s2)‖ +
                ‖p_47 φ (y1 + s1) s2 - p_47 φ s1 s2‖ := norm_sub_le _ _
          _ ≤ L1 * |y1| + L1 * |y1| := add_le_add h1a h1b
          _ = 2 * L1 * |y1| := by ring
      calc |y2| ^ (α / 2 - 1) *
            ‖p_47 φ (y1 + s1) (y2 + s2) - p_47 φ s1 (y2 + s2) - p_47 φ (y1 + s1) s2 + p_47 φ s1 s2‖
          ≤ |y2| ^ (α / 2 - 1) * (2 * L1 * |y1|) := mlml hsub (by positivity)
        _ = 2 * L1 * |y2| ^ (α / 2 - 1) * |y1| := by ring
  exact ⟨hI_y2, hψ1_int, ⟨B1, hψ1_bd⟩, ⟨B2, hψ1_lip⟩⟩
lemma p_91 {α : ℝ} {φ : E2 → ℝ} (hα1 : -1 / 2 < α) (hα0 : α < 0)
    (hφ_sm : ContDiff ℝ (⊤ : ℕ∞) φ) (hφ_cpt : HCS φ) (s1 s2 : ℝ) :
    p_49 α φ s1 s2 =
      (((rieszConst (α / 2)) ^ 2 : ℝ) : ℂ) *
        ∫ w1 : ℝ, ∫ w2 : ℝ,
          ((|s1 - w1| ^ (α / 2 - 1) * |s2 - w2| ^ (α / 2 - 1) : ℝ) : ℂ) *
            (p_47 φ w1 w2 - p_47 φ s1 w2 - p_47 φ w1 s2 + p_47 φ s1 s2) := by
  obtain ⟨C4, hC4, hdec⟩ := p_53 hφ_sm hφ_cpt 4
  have hcne : rieszConst (α / 2) ≠ 0 := p_85 (by linarith) (by linarith) (by linarith)
  set ψ1 : ℝ → ℂ := fun y1 =>
    ∫ y2 : ℝ, ((|y2| ^ (α / 2 - 1) : ℝ) : ℂ) * (p_47 φ (y1 + s1) (y2 + s2) - p_47 φ (y1 + s1) s2)
  have hinner : ∀ x1 : ℝ,
      ∫ x2 : ℝ, ((|x2| ^ (-α / 2) : ℝ) : ℂ) *
          (cE (cI * (s2 : ℂ) * (x2 : ℂ)) * p_48 φ x1 x2) =
        (rieszConst (α / 2) : ℂ) *
          (cE (-cI * (s1 : ℂ) * (x1 : ℂ)) *
            ∫ y1 : ℝ, cE (-cI * (x1 : ℂ) * (y1 : ℂ)) * ψ1 y1) :=
    fun x1 => p_89 hα1 hα0 hφ_sm hφ_cpt s1 s2 x1
  have houter : ∀ x1 : ℝ, ∫ x2 : ℝ, ((|x1| ^ (-α / 2) * |x2| ^ (-α / 2) : ℝ) : ℂ) *
        (cE (cI * (s1 : ℂ) * (x1 : ℂ)) *
         cE (cI * (s2 : ℂ) * (x2 : ℂ)) * p_48 φ x1 x2) =
      (rieszConst (α / 2) : ℂ) * (((|x1| ^ (-(α / 2)) : ℝ) : ℂ) *
        ∫ y1 : ℝ, cE (-cI * (x1 : ℂ) * (y1 : ℂ)) * ψ1 y1) := by
    intro x1
    have hsimp : (fun x2 : ℝ => ((|x1| ^ (-α / 2) * |x2| ^ (-α / 2) : ℝ) : ℂ) *
          (cE (cI * (s1 : ℂ) * (x1 : ℂ)) *
           cE (cI * (s2 : ℂ) * (x2 : ℂ)) * p_48 φ x1 x2)) =
        (fun x2 : ℝ => (((|x1| ^ (-α / 2) : ℝ) : ℂ) * cE (cI * (s1 : ℂ) * (x1 : ℂ))) *
          (((|x2| ^ (-α / 2) : ℝ) : ℂ) *
            (cE (cI * (s2 : ℂ) * (x2 : ℂ)) * p_48 φ x1 x2))) := by
      ext x2; push_cast; ring
    rw [hsimp, icm, hinner x1]
    have he : cE (cI * (s1 : ℂ) * (x1 : ℂ)) *
        cE (-cI * (s1 : ℂ) * (x1 : ℂ)) = 1 := by
      rw [← Complex.exp_add, show cI * (s1 : ℂ) * (x1 : ℂ) +
        -cI * (s1 : ℂ) * (x1 : ℂ) = 0 by ring, Complex.exp_zero]
    rw [show -α / 2 = -(α / 2) by ring]
    calc (((|x1| ^ (-(α / 2)) : ℝ) : ℂ) * cE (cI * (s1 : ℂ) * (x1 : ℂ))) *
          ((rieszConst (α / 2) : ℂ) * (cE (-cI * (s1 : ℂ) * (x1 : ℂ)) *
            ∫ y1 : ℝ, cE (-cI * (x1 : ℂ) * (y1 : ℂ)) * ψ1 y1))
        = (rieszConst (α / 2) : ℂ) * (((|x1| ^ (-(α / 2)) : ℝ) : ℂ) *
            ((cE (cI * (s1 : ℂ) * (x1 : ℂ)) *
              cE (-cI * (s1 : ℂ) * (x1 : ℂ))) *
              ∫ y1 : ℝ, cE (-cI * (x1 : ℂ) * (y1 : ℂ)) * ψ1 y1)) := by ring
      _ = (rieszConst (α / 2) : ℂ) * (((|x1| ^ (-(α / 2)) : ℝ) : ℂ) *
            ∫ y1 : ℝ, cE (-cI * (x1 : ℂ) * (y1 : ℂ)) * ψ1 y1) := by
          rw [he, one_mul]
  dsimp only [p_49]
  simp_rw [houter, icm]
  obtain ⟨hI_y2, hψ1_int, ⟨B1, hψ1_bd⟩, ⟨B2, hψ1_lip⟩⟩ :=
    p_90 hα1 hα0 hφ_sm hφ_cpt s1 s2
  set J2 : ℝ := ∫ x2 : ℝ, |x2| ^ (-(α / 2)) * (1 + |x2|) ^ (-4 : ℝ)
  have hbd_F1 : ∀ x1 : ℝ, ‖∫ y1 : ℝ, cE (-cI * (x1 : ℂ) * (y1 : ℂ)) * ψ1 y1‖ ≤
      |rieszConst (α / 2)|⁻¹ * C4 * J2 * (1 + |x1|) ^ (-4 : ℝ) := by
    intro x1
    have hnorm_eq : |rieszConst (α / 2)| *
          ‖∫ y1 : ℝ, cE (-cI * (x1 : ℂ) * (y1 : ℂ)) * ψ1 y1‖ =
        ‖∫ x2 : ℝ, ((|x2| ^ (-α / 2) : ℝ) : ℂ) *
          (cE (cI * (s2 : ℂ) * (x2 : ℂ)) * p_48 φ x1 x2)‖ := by
      have := congrArg norm (hinner x1)
      rw [nM, nM, cnr, nea,
        p_66, one_mul] at this
      exact this.symm
    have hdom2 : Integrable (fun x2 : ℝ =>
        C4 * (1 + |x1|) ^ (-4 : ℝ) * (|x2| ^ (-(α / 2)) * (1 + |x2|) ^ (-4 : ℝ))) volume :=
      (p_13 (p := -(α / 2)) (q := -4)
        (by linarith) (by linarith)).const_mul _
    have hint2 : Integrable (fun x2 : ℝ => ((|x2| ^ (-α / 2) : ℝ) : ℂ) *
        (cE (cI * (s2 : ℂ) * (x2 : ℂ)) * p_48 φ x1 x2)) volume := by
      have hm2 : AESM (fun x2 : ℝ =>
          cE (cI * (s2 : ℂ) * (x2 : ℂ)) * p_48 φ x1 x2) volume := by
        have heq : (fun x2 : ℝ => cE (cI * (s2 : ℂ) * (x2 : ℂ)) * p_48 φ x1 x2) =
            (fun x2 : ℝ => ∫ y2 : ℝ, cE (-cI * (x2 : ℂ) * (y2 : ℂ)) *
              (∫ w1 : ℝ, cE (-cI * (x1 : ℂ) * (w1 : ℂ)) * p_47 φ w1 (y2 + s2))) := by
          ext x2; exact (p_83 hφ_sm hφ_cpt x1 x2 s2).symm
        rw [heq]
        obtain ⟨hψ2_int, _, _⟩ := p_86 hφ_sm hφ_cpt x1 s2
        exact p_71 hψ2_int.aestronglyMeasurable
      refine hdom2.mono' ((Measurable.aestronglyMeasurable (by measurability)).mul hm2)
        (eo fun x2 => ?_)
      rw [nM, nM, cnr, nON (by positivity),
        p_65, one_mul, show -α / 2 = -(α / 2) by ring]
      have hd := hdec x1 x2; simp only [Nat.cast_ofNat] at hd
      calc |x2| ^ (-(α / 2)) * ‖p_48 φ x1 x2‖
          ≤ |x2| ^ (-(α / 2)) * (C4 * (1 + |x1|) ^ (-4 : ℝ) * (1 + |x2|) ^ (-4 : ℝ)) := by gcongr
        _ = C4 * (1 + |x1|) ^ (-4 : ℝ) * (|x2| ^ (-(α / 2)) * (1 + |x2|) ^ (-4 : ℝ)) := by ring
    have hle2 : ‖∫ x2 : ℝ, ((|x2| ^ (-α / 2) : ℝ) : ℂ) *
          (cE (cI * (s2 : ℂ) * (x2 : ℂ)) * p_48 φ x1 x2)‖ ≤
        C4 * (1 + |x1|) ^ (-4 : ℝ) * J2 := by
      refine (norm_integral_le_integral_norm _).trans ?_
      rw [← icm]
      refine iMA hint2.norm hdom2 (eo fun x2 => ?_)
      dsimp only; rw [nM, nM, cnr, nON (by positivity),
        p_65, one_mul, show -α / 2 = -(α / 2) by ring]
      have hd := hdec x1 x2; simp only [Nat.cast_ofNat] at hd
      calc |x2| ^ (-(α / 2)) * ‖p_48 φ x1 x2‖
          ≤ |x2| ^ (-(α / 2)) * (C4 * (1 + |x1|) ^ (-4 : ℝ) * (1 + |x2|) ^ (-4 : ℝ)) := by gcongr
        _ = C4 * (1 + |x1|) ^ (-4 : ℝ) * (|x2| ^ (-(α / 2)) * (1 + |x2|) ^ (-4 : ℝ)) := by ring
    have hcpos : 0 < |rieszConst (α / 2)| := abs_pos.mpr hcne
    calc ‖∫ y1 : ℝ, cE (-cI * (x1 : ℂ) * (y1 : ℂ)) * ψ1 y1‖
        = |rieszConst (α / 2)|⁻¹ * (|rieszConst (α / 2)| *
            ‖∫ y1 : ℝ, cE (-cI * (x1 : ℂ) * (y1 : ℂ)) * ψ1 y1‖) := by
          rw [inv_mul_cancel_left₀ hcpos.ne']
      _ = |rieszConst (α / 2)|⁻¹ * ‖∫ x2 : ℝ, ((|x2| ^ (-α / 2) : ℝ) : ℂ) *
            (cE (cI * (s2 : ℂ) * (x2 : ℂ)) * p_48 φ x1 x2)‖ := by rw [hnorm_eq]
      _ ≤ |rieszConst (α / 2)|⁻¹ * (C4 * (1 + |x1|) ^ (-4 : ℝ) * J2) :=
          mlml hle2 (inv_nonneg.mpr hcpos.le)
      _ = |rieszConst (α / 2)|⁻¹ * C4 * J2 * (1 + |x1|) ^ (-4 : ℝ) := by ring
  have hmF1 : AESM (fun x1 : ℝ =>
      ∫ y1 : ℝ, cE (-cI * (x1 : ℂ) * (y1 : ℂ)) * ψ1 y1) volume :=
    p_71 hψ1_int.aestronglyMeasurable
  have hhat10 : Integrable (fun x1 : ℝ =>
      ∫ y1 : ℝ, cE (-cI * (x1 : ℂ) * (y1 : ℂ)) * ψ1 y1) volume :=
    ((p_12 (by norm_num : (-4 : ℝ) < -1)).const_mul
      (|rieszConst (α / 2)|⁻¹ * C4 * J2)).mono' hmF1 (eo hbd_F1)
  have hhat1 : Integrable (fun x1 : ℝ => |x1| ^ (-(α / 2)) *
      ‖∫ y1 : ℝ, cE (-cI * (x1 : ℂ) * (y1 : ℂ)) * ψ1 y1‖) volume := by
    have hdom := (p_13 (p := -(α / 2)) (q := -4)
      (by linarith) (by linarith)).const_mul (|rieszConst (α / 2)|⁻¹ * C4 * J2)
    refine hdom.mono' ((Measurable.aestronglyMeasurable (by measurability)).mul hmF1.norm)
      (eo fun x1 => ?_)
    rw [nON (by positivity)]
    calc |x1| ^ (-(α / 2)) * ‖∫ y1 : ℝ, cE (-cI * (x1 : ℂ) * (y1 : ℂ)) * ψ1 y1‖
        ≤ |x1| ^ (-(α / 2)) * (|rieszConst (α / 2)|⁻¹ * C4 * J2 * (1 + |x1|) ^ (-4 : ℝ)) := by
          gcongr; exact hbd_F1 x1
      _ = |rieszConst (α / 2)|⁻¹ * C4 * J2 * (|x1| ^ (-(α / 2)) * (1 + |x1|) ^ (-4 : ℝ)) := by ring
  rw [p_46 (γ := α / 2) (by linarith) (by linarith) hψ1_int hψ1_bd hψ1_lip hhat10 hhat1,
    ← mul_assoc, show (rieszConst (α / 2) : ℂ) * (rieszConst (α / 2) : ℂ) =
      (((rieszConst (α / 2)) ^ 2 : ℝ) : ℂ) by push_cast; ring]
  congr 1
  rw [← integral_add_right_eq_self (fun w1 : ℝ => ∫ w2 : ℝ,
    ((|s1 - w1| ^ (α / 2 - 1) * |s2 - w2| ^ (α / 2 - 1) : ℝ) : ℂ) *
      (p_47 φ w1 w2 - p_47 φ s1 w2 - p_47 φ w1 s2 + p_47 φ s1 s2)) s1]
  refine ica (eo fun y1 => ?_)
  dsimp only [ψ1]
  rw [← integral_sub (hI_y2 y1) (hI_y2 0), ← icm,
    ← integral_add_right_eq_self (fun w2 : ℝ =>
      ((|s1 - (y1 + s1)| ^ (α / 2 - 1) * |s2 - w2| ^ (α / 2 - 1) : ℝ) : ℂ) *
        (p_47 φ (y1 + s1) w2 - p_47 φ s1 w2 - p_47 φ (y1 + s1) s2 + p_47 φ s1 s2)) s2]
  refine ica (eo fun y2 => ?_)
  dsimp only
  rw [zero_add, show s1 - (y1 + s1) = -y1 by ring, abs_neg,
    show s2 - (y2 + s2) = -y2 by ring, abs_neg]
  push_cast; ring
lemma p_92 (t : ℝ) : IsOpen (p_57 t) := by
  have h0 : Continuous (fun w : E2 => w 0) := (EuclideanSpace.proj (0 : Fin 2)).continuous
  have h1 : Continuous (fun w : E2 => w 1) := (EuclideanSpace.proj (1 : Fin 2)).continuous
  exact (isOpen_ne_fun h0 h1).inter ((isOpen_ne_fun h0 continuous_const).inter
    ((isOpen_ne_fun h0 continuous_const).inter ((isOpen_ne_fun h1 continuous_const).inter
      (isOpen_ne_fun h1 continuous_const))))
lemma p_93 {t : ℝ} {g : E2 → ℝ}
    (hm : AESM g volume)
    (hbd : ∀ K : Set E2, IsCompact K → K ⊆ p_57 t → ∃ C : ℝ, ∀ w ∈ K, |g w| ≤ C) :
    LIO (fun w : E2 => (g w : ℂ)) (p_57 t) volume := by
  intro x hx
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp (p_92 t) x hx
  set K : Set E2 := Metric.closedBall x (r / 2)
  have hKcpt : IsCompact K := isCompact_closedBall x (r / 2)
  have hKsub : K ⊆ p_57 t :=
    (Metric.closedBall_subset_ball (by linarith : r / 2 < r)).trans hball
  obtain ⟨C, hC⟩ := hbd K hKcpt hKsub
  refine ⟨K, nhdsWithin_le_nhds (Metric.closedBall_mem_nhds x (by positivity)), ?_⟩
  have hvol : volume K < ⊤ := measure_closedBall_lt_top
  refine (iOC hvol.ne (C := max C 0)).mono'
    (Complex.continuous_ofReal.comp_aestronglyMeasurable hm).restrict ?_
  filter_upwards [ae_restrict_mem measurableSet_closedBall] with w hw
  rw [cnr, nea]
  exact (hC w hw).trans (le_max_left _ _)
lemma p_94 {g : E2 → ℝ} {φ : E2 → ℝ}
    (hprod : Integrable (fun p : ℝ × ℝ => (g (p_1.symm p) : ℂ) * p_47 φ p.1 p.2)
      (volume.prod volume)) :
    ∫ w : E2, (g w : ℂ) * (φ w : ℂ) =
      ∫ w1 : ℝ, ∫ w2 : ℝ, (g (p_1.symm (w1, w2)) : ℂ) * p_47 φ w1 w2 := by
  have hmp := p_4.symm
  rw [← hmp.integral_comp p_1.symm.measurableEmbedding, Measure.volume_eq_prod]
  exact integral_prod _ hprod
lemma p_95 {K : Set E2} (hK : IsCompact K) :
    ∃ R : ℝ, 0 < R ∧ ∀ w ∈ K, |w 0| ≤ R ∧ |w 1| ≤ R := by
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : E2)
  refine ⟨max R 1, by positivity, fun w hw => ?_⟩
  have hb := hR hw
  rw [Metric.mem_closedBall, dist_zero_right] at hb
  have h0 : |w 0| ≤ ‖w‖ := by simpa using PiLp.norm_apply_le w (0 : Fin 2)
  have h1 : |w 1| ≤ ‖w‖ := by simpa using PiLp.norm_apply_le w (1 : Fin 2)
  exact ⟨h0.trans (hb.trans (le_max_left _ _)), h1.trans (hb.trans (le_max_left _ _))⟩
lemma p_96 {p t R c : ℝ} (hp : -1 < p) (ht : 0 < t) (hR : 0 ≤ R) (hc : |c| ≤ R) :
    IntegrableOn (fun u : ℝ => |u - c| ^ p) (Ioo 0 t) volume ∧
      ∫ u in Ioo 0 t, |u - c| ^ p ≤ ∫ y in Icc (-(t + R)) (t + R), |y| ^ p := by
  have hIcc : IntegrableOn (fun y : ℝ => |y| ^ p) (Icc (-(t + R)) (t + R)) volume :=
    p_10 hp (by positivity)
  have hsh : Integrable (fun u : ℝ =>
      (Icc (-(t + R)) (t + R)).indicator (fun y : ℝ => |y| ^ p) (u - c)) volume :=
    (hIcc.integrable_indicator mIcc).comp_sub_right c
  have hdom : ∀ u : ℝ, (Ioo 0 t).indicator (fun u : ℝ => |u - c| ^ p) u ≤
      (Icc (-(t + R)) (t + R)).indicator (fun y : ℝ => |y| ^ p) (u - c) := by
    intro u
    by_cases hu : u ∈ Ioo 0 t
    · have hm : u - c ∈ Icc (-(t + R)) (t + R) := by
        have := abs_le.mp hc
        exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
      rw [iom hu, iom hm]
    · rw [ion hu]
      exact inn (fun _ _ => by positivity) _
  have hint_ind : Integrable ((Ioo 0 t).indicator (fun u : ℝ => |u - c| ^ p)) volume := by
    refine hsh.mono' (Measurable.aestronglyMeasurable (by measurability)) (eo fun u => ?_)
    rw [nON (inn (fun _ _ => by positivity) _)]
    exact hdom u
  refine ⟨(iII mIoo).mp hint_ind, ?_⟩
  rw [← iInd mIoo, ← iInd mIcc]
  have heq : ∫ u : ℝ, (Icc (-(t + R)) (t + R)).indicator (fun y : ℝ => |y| ^ p) (u - c) =
      ∫ y : ℝ, (Icc (-(t + R)) (t + R)).indicator (fun y : ℝ => |y| ^ p) y :=
    integral_sub_right_eq_self _ c
  rw [← heq]
  exact iMA hint_ind hsh (eo hdom)
lemma p_97 {p δ : ℝ} (hp : p < -1) (hδ : 0 < δ) :
    IntegrableOn (fun ξ : ℝ => |ξ| ^ p) (Icc (-δ) δ)ᶜ volume := by
  have h1 : Integrable ((Icc (-1 : ℝ) 1)ᶜ.indicator (fun y : ℝ => |y| ^ p)) volume :=
    (p_33 hp).integrable_indicator mIcc.compl
  have hcomp := h1.comp_mul_left' (inv_ne_zero hδ.ne')
  rw [← iII mIcc.compl]
  have hne : δ ^ (-p) ≠ 0 := (rpp hδ _).ne'
  refine (hcomp.const_mul (δ ^ p)).congr (eo fun ξ => ?_)
  dsimp only [Function.comp_apply]
  have hiff : δ⁻¹ * ξ ∈ (Icc (-1 : ℝ) 1)ᶜ ↔ ξ ∈ (Icc (-δ) δ)ᶜ := by
    simp only [Set.mem_compl_iff, mem_Icc]
    constructor <;> intro h ⟨h1, h2⟩ <;> apply h
    · exact ⟨by rw [inv_mul_eq_div, le_div_iff₀ hδ]; linarith,
             by rw [inv_mul_eq_div, div_le_iff₀ hδ]; linarith⟩
    · have h1' : -δ ≤ δ * (δ⁻¹ * ξ) := by nlinarith
      have h2' : δ * (δ⁻¹ * ξ) ≤ δ := by nlinarith
      rw [mul_inv_cancel_left₀ hδ.ne'] at h1' h2'
      exact ⟨h1', h2'⟩
  by_cases hξ : ξ ∈ (Icc (-δ) δ)ᶜ
  · rw [iom hξ, iom (hiff.mpr hξ), abs_mul,
      abs_of_pos (inv_pos.mpr hδ), Real.mul_rpow (inv_nonneg.mpr hδ.le) (aNN ξ),
      Real.inv_rpow hδ.le, ← mul_assoc, mul_inv_cancel₀ (rpp hδ p).ne', one_mul]
  · rw [ion hξ, ion (mt hiff.mp hξ), mZ]
lemma p_98 {t α : ℝ} {φ : E2 → ℝ} (ht : 0 < t) (hα0 : 0 < α) (_hα1 : α < 1)
    (hφ_sm : ContDiff ℝ (⊤ : ℕ∞) φ) (hφ_cpt : HCS φ) (ξ : ℝ) :
    Integrable (fun q : ℝ × (ℝ × ℝ) =>
      (Ioo 0 t).indicator (fun s => ((|s - q.2.1| ^ (α / 2 - 1) : ℝ) : ℂ)) (q.1 + ξ) *
      (Ioo 0 t).indicator (fun s => ((|s - q.2.2| ^ (α / 2 - 1) : ℝ) : ℂ)) q.1 *
      p_47 φ q.2.1 q.2.2) (volume.prod (volume.prod volume)) := by
  obtain ⟨⟨R, hR, hsupp⟩, ⟨M, hM_nn, hM⟩, _, _⟩ := p_56 hφ_sm hφ_cpt
  set R' : ℝ := R + t + |ξ|
  have hIcc : IntegrableOn (fun y : ℝ => |y| ^ (α / 2 - 1)) (Icc (-R') R') volume :=
    p_10 (by linarith) (by positivity)
  have hprod : Integrable (fun q : ℝ × (ℝ × ℝ) =>
      (Ioo 0 t).indicator (fun s => ((|s - q.2.1| ^ (α / 2 - 1) : ℝ) : ℂ)) (q.1 + ξ) *
      (Ioo 0 t).indicator (fun s => ((|s - q.2.2| ^ (α / 2 - 1) : ℝ) : ℂ)) q.1 *
      p_47 φ q.2.1 q.2.2) (volume.prod (volume.prod volume)) := by
    have hm : AESM (fun q : ℝ × (ℝ × ℝ) =>
        (Ioo 0 t).indicator (fun s => ((|s - q.2.1| ^ (α / 2 - 1) : ℝ) : ℂ)) (q.1 + ξ) *
        (Ioo 0 t).indicator (fun s => ((|s - q.2.2| ^ (α / 2 - 1) : ℝ) : ℂ)) q.1 *
        p_47 φ q.2.1 q.2.2) (volume.prod (volume.prod volume)) := by
      have hm1 : Measurable (fun q : ℝ × (ℝ × ℝ) =>
          (Ioo 0 t).indicator (fun s => ((|s - q.2.1| ^ (α / 2 - 1) : ℝ) : ℂ)) (q.1 + ξ)) := by
        have : (fun q : ℝ × (ℝ × ℝ) =>
            (Ioo 0 t).indicator (fun s => ((|s - q.2.1| ^ (α / 2 - 1) : ℝ) : ℂ)) (q.1 + ξ)) =
            (fun q : ℝ × (ℝ × ℝ) =>
              (Ioo 0 t).indicator (fun _ => (1 : ℂ)) (q.1 + ξ) *
              ((|(q.1 + ξ) - q.2.1| ^ (α / 2 - 1) : ℝ) : ℂ)) := by
          ext q; by_cases h : q.1 + ξ ∈ Ioo 0 t <;> simp [h]
        rw [this]
        exact ((mc.indicator mIoo).comp
          (mf.add mc)).mul
          (cM.comp
            ((((mf.add mc).sub (mf.comp ms)).abs).pow_const _))
      have hm2 : Measurable (fun q : ℝ × (ℝ × ℝ) =>
          (Ioo 0 t).indicator (fun s => ((|s - q.2.2| ^ (α / 2 - 1) : ℝ) : ℂ)) q.1) := by
        have : (fun q : ℝ × (ℝ × ℝ) =>
            (Ioo 0 t).indicator (fun s => ((|s - q.2.2| ^ (α / 2 - 1) : ℝ) : ℂ)) q.1) =
            (fun q : ℝ × (ℝ × ℝ) =>
              (Ioo 0 t).indicator (fun _ => (1 : ℂ)) q.1 *
              ((|q.1 - q.2.2| ^ (α / 2 - 1) : ℝ) : ℂ)) := by
          ext q; by_cases h : q.1 ∈ Ioo 0 t <;> simp [h]
        rw [this]
        exact ((mc.indicator mIoo).comp mf).mul
          (cM.comp
            (((mf.sub (ms.comp ms)).abs).pow_const _))
      exact ((hm1.mul hm2).mul ((p_70 hφ_sm).comp ms)).aestronglyMeasurable
    rw [iPI hm]
    refine ⟨?_, ?_⟩
    · filter_upwards with v
      have h1 : Integrable (fun w1 : ℝ =>
          (Icc (-R) R).indicator (fun w1 => |v + ξ - w1| ^ (α / 2 - 1)) w1) volume := by
        have hsh := (hIcc.integrable_indicator mIcc).comp_sub_left (v + ξ)
        by_cases hv : v ∈ Ioo 0 t
        · refine hsh.mono' ((((mc.sub measurable_id).abs.pow_const _).indicator
            mIcc).aestronglyMeasurable) (eo fun w1 => ?_)
          by_cases hw : w1 ∈ Icc (-R) R
          · have hm' : v + ξ - w1 ∈ Icc (-R') R' := by
              have h1 := le_abs_self ξ; have h2 := neg_le_abs ξ
              exact ⟨by linarith [hv.1, hw.2], by linarith [hv.2, hw.1]⟩
            rw [iom hw, iom hm', nON (by positivity)]
          · rw [ion hw, nZ]
            exact inn (fun _ _ => by positivity) _
        ·
          have hI2 : IntegrableOn (fun y : ℝ => |y| ^ (α / 2 - 1)) (Icc (-(R + |v + ξ|)) (R + |v +
            ξ|)) volume :=
            p_10 (by linarith) (by positivity)
          have hsh2 := (hI2.integrable_indicator mIcc).comp_sub_left (v + ξ)
          refine hsh2.mono' ((((mc.sub measurable_id).abs.pow_const _).indicator
            mIcc).aestronglyMeasurable) (eo fun w1 => ?_)
          by_cases hw : w1 ∈ Icc (-R) R
          · have hm' : v + ξ - w1 ∈ Icc (-(R + |v + ξ|)) (R + |v + ξ|) := by
              have h1 := le_abs_self (v + ξ); have h2 := neg_le_abs (v + ξ)
              exact ⟨by linarith [hw.2], by linarith [hw.1]⟩
            rw [iom hw, iom hm', nON (by positivity)]
          · rw [ion hw, nZ]
            exact inn (fun _ _ => by positivity) _
      have h2 : Integrable (fun w2 : ℝ =>
          (Icc (-R) R).indicator (fun w2 => |v - w2| ^ (α / 2 - 1)) w2) volume := by
        have hI2 : IntegrableOn (fun y : ℝ => |y| ^ (α / 2 -
          1)) (Icc (-(R + |v|)) (R + |v|)) volume :=
          p_10 (by linarith) (by positivity)
        have hsh2 := (hI2.integrable_indicator mIcc).comp_sub_left v
        refine hsh2.mono' ((((mc.sub measurable_id).abs.pow_const _).indicator
          mIcc).aestronglyMeasurable) (eo fun w2 => ?_)
        by_cases hw : w2 ∈ Icc (-R) R
        · have hm' : v - w2 ∈ Icc (-(R + |v|)) (R + |v|) := by
            have h1 := le_abs_self v; have h2 := neg_le_abs v
            exact ⟨by linarith [hw.2], by linarith [hw.1]⟩
          rw [iom hw, iom hm', nON (by positivity)]
        · rw [ion hw, nZ]
          exact inn (fun _ _ => by positivity) _
      have hm_v : AESM (fun p : ℝ × ℝ =>
          (Ioo 0 t).indicator (fun s => ((|s - p.1| ^ (α / 2 - 1) : ℝ) : ℂ)) (v + ξ) *
          (Ioo 0 t).indicator (fun s => ((|s - p.2| ^ (α / 2 - 1) : ℝ) : ℂ)) v *
          p_47 φ p.1 p.2) (volume.prod volume) := by
        have heq : (fun p : ℝ × ℝ =>
            (Ioo 0 t).indicator (fun s => ((|s - p.1| ^ (α / 2 - 1) : ℝ) : ℂ)) (v + ξ) *
            (Ioo 0 t).indicator (fun s => ((|s - p.2| ^ (α / 2 - 1) : ℝ) : ℂ)) v *
            p_47 φ p.1 p.2) =
            (fun p : ℝ × ℝ =>
              ((Ioo 0 t).indicator (fun _ => (1 : ℂ)) (v + ξ) *
                ((|v + ξ - p.1| ^ (α / 2 - 1) : ℝ) : ℂ)) *
              ((Ioo 0 t).indicator (fun _ => (1 : ℂ)) v *
                ((|v - p.2| ^ (α / 2 - 1) : ℝ) : ℂ)) *
              p_47 φ p.1 p.2) := by
          ext ⟨w1, w2⟩
          by_cases h1 : v + ξ ∈ Ioo 0 t <;> by_cases h2 : v ∈ Ioo 0 t <;>
            simp [h1, h2]
        rw [heq]
        exact (((mc.mul (cM.comp ((mc.sub mf).abs.pow_const _))).mul
          (mc.mul (cM.comp ((mc.sub ms).abs.pow_const _)))).mul
          (p_70 hφ_sm)).aestronglyMeasurable
      refine ((h1.mul_prod h2).const_mul M).mono' hm_v
        (eo fun ⟨w1, w2⟩ => ?_)
      dsimp only
      by_cases hw1 : w1 ∈ Icc (-R) R
      · by_cases hw2 : w2 ∈ Icc (-R) R
        · rw [iom hw1, iom hw2]
          by_cases hv : v ∈ Ioo 0 t
          · by_cases hvξ : v + ξ ∈ Ioo 0 t
            · rw [iom hvξ, iom hv, nM, nM,
                cnr, cnr, nON (by positivity),
                nON (by positivity)]
              calc |v + ξ - w1| ^ (α / 2 - 1) * |v - w2| ^ (α / 2 - 1) * ‖p_47 φ w1 w2‖
                  ≤ |v + ξ - w1| ^ (α / 2 - 1) * |v - w2| ^ (α / 2 - 1) * M := by
                    gcongr; exact hM _ _
                _ = M * (|v + ξ - w1| ^ (α / 2 - 1) * |v - w2| ^ (α / 2 - 1)) := by ring
            · rw [ion hvξ, zM, zM, nZ]; positivity
          · rw [ion hv, mZ, zM, nZ]; positivity
        · rw [ion hw2, mZ, mZ]
          have hgt : R < |w2| := by
            rw [mem_Icc] at hw2; by_contra hle; push Not at hle; exact hw2 (abs_le.mp hle)
          rw [hsupp w1 w2 (Or.inr hgt), mZ, nZ]
      · rw [ion hw1, zM, mZ]
        have hgt : R < |w1| := by
          rw [mem_Icc] at hw1; by_contra hle; push Not at hle; exact hw1 (abs_le.mp hle)
        rw [hsupp w1 w2 (Or.inl hgt), mZ, nZ]
    · set I0 : ℝ := ∫ y in Icc (-R') R', |y| ^ (α / 2 - 1)
      have hdom_v : Integrable ((Ioo 0 t).indicator (fun _ => M * I0 ^ 2)) volume :=
        (iOC (by rw [volume_Ioo]; exact eLT.ne)).integrable_indicator
          mIoo
      refine hdom_v.mono' hm.norm.integral_prod_right' (eo fun v => ?_)
      rw [nON (iNN (fun _ => nNN _))]
      by_cases hv : v ∈ Ioo 0 t
      · rw [iom hv]
        have hsh1 : Integrable (fun w1 : ℝ =>
            (Icc (-R') R').indicator (fun y : ℝ => |y| ^ (α / 2 - 1)) (v + ξ - w1)) volume :=
          (hIcc.integrable_indicator mIcc).comp_sub_left (v + ξ)
        have hsh2 : Integrable (fun w2 : ℝ =>
            (Icc (-R') R').indicator (fun y : ℝ => |y| ^ (α / 2 - 1)) (v - w2)) volume :=
          (hIcc.integrable_indicator mIcc).comp_sub_left v
        have hdom_w := (hsh1.mul_prod hsh2).const_mul M
        have hle : ∫ p : ℝ × ℝ,
          ‖(Ioo 0 t).indicator (fun s => ((|s - p.1| ^ (α / 2 - 1) : ℝ) : ℂ)) (v + ξ) *
              (Ioo 0 t).indicator (fun s => ((|s - p.2| ^ (α / 2 - 1) : ℝ) : ℂ)) v * p_47 φ p.1 p.2‖
              ∂(volume.prod volume) ≤
            ∫ p : ℝ × ℝ,
              M * ((Icc (-R') R').indicator (fun y : ℝ => |y| ^ (α / 2 - 1)) (v + ξ - p.1) *
              (Icc (-R') R').indicator (fun y : ℝ => |y| ^ (α / 2 - 1)) (v - p.2))
              ∂(volume.prod volume) := by
          have hpt_w : ∀ p : ℝ × ℝ,
              ‖(Ioo 0 t).indicator (fun s => ((|s - p.1| ^ (α / 2 - 1) : ℝ) : ℂ)) (v + ξ) *
               (Ioo 0 t).indicator (fun s => ((|s - p.2| ^ (α / 2 - 1) : ℝ) : ℂ)) v *
               p_47 φ p.1 p.2‖ ≤
              M * ((Icc (-R') R').indicator (fun y : ℝ => |y| ^ (α / 2 - 1)) (v + ξ - p.1) *
                (Icc (-R') R').indicator (fun y : ℝ => |y| ^ (α / 2 - 1)) (v - p.2)) := by
            intro ⟨w1, w2⟩; dsimp only
            by_cases hw1 : w1 ∈ Icc (-R) R
            · by_cases hw2 : w2 ∈ Icc (-R) R
              · have hm1 : v + ξ - w1 ∈ Icc (-R') R' :=
                  ⟨by linarith [hv.1, hw1.2, neg_le_abs ξ],
                    by linarith [hv.2, hw1.1, le_abs_self ξ]⟩
                have hm2 : v - w2 ∈ Icc (-R') R' :=
                  ⟨by linarith [hv.1, hw2.2, aNN ξ], by linarith [hv.2, hw2.1, aNN ξ]⟩
                rw [iom hm1, iom hm2]
                by_cases hvξ : v + ξ ∈ Ioo 0 t
                · rw [iom hvξ, iom hv, nM, nM,
                    cnr, cnr, nON (by positivity),
                    nON (by positivity)]
                  have := mlml (hM w1 w2)
                    (mNN (rpn (aNN (v + ξ - w1)) (α / 2 - 1))
                      (rpn (aNN (v - w2)) (α / 2 - 1)))
                  linarith
                · rw [ion hvξ, zM, zM, nZ]; positivity
              · have hgt : R < |w2| := by
                  rw [mem_Icc] at hw2; by_contra hle; push Not at hle; exact hw2 (abs_le.mp hle)
                rw [hsupp w1 w2 (Or.inr hgt), mZ, nZ]
                exact mNN hM_nn (mNN (inn (fun _ _ => by positivity) _)
                  (inn (fun _ _ => by positivity) _))
            · have hgt : R < |w1| := by
                rw [mem_Icc] at hw1; by_contra hle; push Not at hle; exact hw1 (abs_le.mp hle)
              rw [hsupp w1 w2 (Or.inl hgt), mZ, nZ]
              exact mNN hM_nn (mNN (inn (fun _ _ => by positivity) _)
                (inn (fun _ _ => by positivity) _))
          have hm_v : AESM (fun p : ℝ × ℝ =>
              (Ioo 0 t).indicator (fun s => ((|s - p.1| ^ (α / 2 - 1) : ℝ) : ℂ)) (v + ξ) *
              (Ioo 0 t).indicator (fun s => ((|s - p.2| ^ (α / 2 - 1) : ℝ) : ℂ)) v *
              p_47 φ p.1 p.2) (volume.prod volume) := by
            have heq : (fun p : ℝ × ℝ =>
                (Ioo 0 t).indicator (fun s => ((|s - p.1| ^ (α / 2 - 1) : ℝ) : ℂ)) (v + ξ) *
                (Ioo 0 t).indicator (fun s => ((|s - p.2| ^ (α / 2 - 1) : ℝ) : ℂ)) v *
                p_47 φ p.1 p.2) =
                (fun p : ℝ × ℝ =>
                  ((Ioo 0 t).indicator (fun _ => (1 : ℂ)) (v + ξ) *
                    ((|v + ξ - p.1| ^ (α / 2 - 1) : ℝ) : ℂ)) *
                  ((Ioo 0 t).indicator (fun _ => (1 : ℂ)) v *
                    ((|v - p.2| ^ (α / 2 - 1) : ℝ) : ℂ)) *
                  p_47 φ p.1 p.2) := by
              ext ⟨w1, w2⟩
              by_cases h1 : v + ξ ∈ Ioo 0 t <;> by_cases h2 : v ∈ Ioo 0 t <;>
                simp [h1, h2]
            rw [heq]
            exact (((mc.mul (cM.comp ((mc.sub mf).abs.pow_const _))).mul
              (mc.mul (cM.comp ((mc.sub ms).abs.pow_const _)))).mul
              (p_70 hφ_sm)).aestronglyMeasurable
          exact iMA (hdom_w.mono' hm_v (eo hpt_w)).norm
            hdom_w (eo hpt_w)
        rw [icm,
          iPM (f := fun w1 : ℝ =>
            (Icc (-R') R').indicator (fun y : ℝ => |y| ^ (α / 2 - 1)) (v + ξ - w1))
            (g := fun w2 : ℝ => (Icc (-R') R').indicator (fun y : ℝ => |y| ^ (α / 2 - 1)) (v - w2)),
          integral_sub_left_eq_self, integral_sub_left_eq_self,
          iInd mIcc] at hle
        exact hle.trans_eq (by dsimp only [I0]; ring)
      · rw [ion hv]
        have hz : ∀ p : ℝ × ℝ,
          ‖(Ioo 0 t).indicator (fun s => ((|s - p.1| ^ (α / 2 - 1) : ℝ) : ℂ)) (v + ξ) *
            (Ioo 0 t).indicator (fun s =>
              ((|s - p.2| ^ (α / 2 - 1) : ℝ) : ℂ)) v * p_47 φ p.1 p.2‖ = 0 :=
          fun p => by rw [ion hv, mZ, zM, nZ]
        simp only [hz, iZr, le_refl]
  exact hprod
lemma p_99 {t α : ℝ} {φ : E2 → ℝ} (ht : 0 < t) (hα0 : 0 < α) (hα1 : α < 1)
    (hφ_sm : ContDiff ℝ (⊤ : ℕ∞) φ) (hφ_cpt : HCS φ) (ξ : ℝ) :
    p_50 t α φ ξ =
      (((rieszConst (α / 2)) ^ 2 : ℝ) : ℂ) *
        ∫ w1 : ℝ, ∫ w2 : ℝ, (psiKernel t α w1 w2 ξ : ℂ) * p_47 φ w1 w2 := by
  have hprod := p_98 ht hα0 hα1 hφ_sm hφ_cpt ξ
  have hL : p_50 t α φ ξ = (((rieszConst (α / 2)) ^ 2 : ℝ) : ℂ) *
      ∫ v : ℝ, ∫ p : ℝ × ℝ,
        (Ioo 0 t).indicator (fun s => ((|s - p.1| ^ (α / 2 - 1) : ℝ) : ℂ)) (v + ξ) *
        (Ioo 0 t).indicator (fun s => ((|s - p.2| ^ (α / 2 - 1) : ℝ) : ℂ)) v *
        p_47 φ p.1 p.2 ∂(volume.prod volume) := by
    dsimp only [p_50]
    rw [← icm]
    refine ica ?_
    have hae := ((iPI hprod.aestronglyMeasurable).mp hprod).1
    filter_upwards [hae] with v hv_int
    rw [p_88 hα0 hα1 hφ_sm hφ_cpt (v + ξ) v, integral_prod _ hv_int]
    by_cases hv : v ∈ Ioo 0 t
    · by_cases hvξ : v + ξ ∈ Ioo 0 t
      · rw [iom hvξ, iom hv, one_mul, one_mul]
        congr 1
        refine ica (eo fun w1 => ?_)
        refine ica (eo fun w2 => ?_)
        dsimp only; rw [iom hvξ, iom hv]; push_cast; ring
      · rw [ion hvξ, zM, zM]
        have hz : ∀ w1 w2 : ℝ,
          (Ioo 0 t).indicator (fun s => ((|s - w1| ^ (α / 2 - 1) : ℝ) : ℂ)) (v + ξ) *
            (Ioo 0 t).indicator (fun s =>
              ((|s - w2| ^ (α / 2 - 1) : ℝ) : ℂ)) v * p_47 φ w1 w2 = 0 :=
          fun _ _ => by rw [ion hvξ, zM, zM]
        simp only [hz, iZr, mZ]
    · rw [ion hv, mZ, zM]
      have hz : ∀ w1 w2 : ℝ,
        (Ioo 0 t).indicator (fun s => ((|s - w1| ^ (α / 2 - 1) : ℝ) : ℂ)) (v + ξ) *
          (Ioo 0 t).indicator (fun s => ((|s - w2| ^ (α / 2 - 1) : ℝ) : ℂ)) v * p_47 φ w1 w2 = 0 :=
        fun _ _ => by rw [ion hv, mZ, zM]
      simp only [hz, iZr, mZ]
  rw [hL, iIS hprod]
  congr 1
  have hR_int : Integrable (fun p : ℝ × ℝ => (psiKernel t α p.1 p.2 ξ : ℂ) * p_47 φ p.1 p.2)
      (volume.prod volume) := by
    have hsw := hprod.swap.integral_prod_left
    refine hsw.congr (eo fun ⟨w1, w2⟩ => ?_)
    dsimp only [Function.comp_apply, Prod.swap, psiKernel]
    rw [integral_mul_const]
    have hof : (∫ v : ℝ, ((
          (Ioo 0 t).indicator (fun s => |s - w1| ^ (α / 2 - 1)) (v + ξ) *
          (Ioo 0 t).indicator (fun s => |s - w2| ^ (α / 2 - 1)) v : ℝ) : ℂ)) =
        ((∫ v : ℝ,
          (Ioo 0 t).indicator (fun s => |s - w1| ^ (α / 2 - 1)) (v + ξ) *
          (Ioo 0 t).indicator (fun s => |s - w2| ^ (α / 2 - 1)) v : ℝ) : ℂ) :=
      integral_ofReal
    rw [← hof]; congr 1
    refine ica (eo fun v => ?_)
    dsimp only
    by_cases hv : v ∈ Ioo 0 t
    · by_cases hvξ : v + ξ ∈ Ioo 0 t
      · simp only [iom hvξ, iom hv, ofReal_mul]
      · simp only [ion hvξ, zM, oZ]
    · simp only [ion hv, mZ, oZ]
  rw [← integral_prod _ hR_int]
  refine ica (eo fun ⟨w1, w2⟩ => ?_)
  dsimp only [psiKernel]
  rw [integral_mul_const]
  have hof : (∫ v : ℝ, ((
        (Ioo 0 t).indicator (fun s => |s - w1| ^ (α / 2 - 1)) (v + ξ) *
        (Ioo 0 t).indicator (fun s => |s - w2| ^ (α / 2 - 1)) v : ℝ) : ℂ)) =
      ((∫ v : ℝ,
        (Ioo 0 t).indicator (fun s => |s - w1| ^ (α / 2 - 1)) (v + ξ) *
        (Ioo 0 t).indicator (fun s => |s - w2| ^ (α / 2 - 1)) v : ℝ) : ℂ) :=
    integral_ofReal
  rw [← hof]; congr 1
  refine ica (eo fun v => ?_)
  dsimp only
  by_cases hv : v ∈ Ioo 0 t
  · by_cases hvξ : v + ξ ∈ Ioo 0 t
    · simp only [iom hvξ, iom hv, ofReal_mul]
    · simp only [ion hvξ, zM, oZ]
  · simp only [ion hv, mZ, oZ]
lemma p_100 {t α β : ℝ} (ht : 0 < t) (hα0 : 0 < α) (hα1 : α < 1)
    (hβ0 : 0 < β) (hβ1 : β < 1) {K : Set E2} (hK : IsCompact K) (hKsub : K ⊆ p_57 t) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ w ∈ K,
      Integrable (fun p : ℝ × ℝ =>
        |p.1 - p.2| ^ (β - 1) * |p.1 - w 0| ^ (α / 2 - 1) * |p.2 - w 1| ^ (α / 2 - 1))
        ((volume.restrict (Ioo 0 t)).prod (volume.restrict (Ioo 0 t))) ∧
      |∫ u in Ioo 0 t, ∫ v in Ioo 0 t,
        |u - v| ^ (β - 1) * |u - w 0| ^ (α / 2 - 1) * |v - w 1| ^ (α / 2 - 1)| ≤ C := by
  obtain ⟨δ, hδ, hsep⟩ := p_58 hK hKsub
  obtain ⟨RK, hRK, hRKbd⟩ := p_95 hK
  set Iα : ℝ := ∫ y in Icc (-(t + RK)) (t + RK), |y| ^ (α / 2 - 1)
  set Iβ : ℝ := ∫ y in Icc (-(t + t)) (t + t), |y| ^ (β - 1)
  have hIα_nn : 0 ≤ Iα := sINN mIcc (fun _ _ => by positivity)
  have hIβ_nn : 0 ≤ Iβ := sINN mIcc (fun _ _ => by positivity)
  set C : ℝ := (δ / 3) ^ (β - 1) * Iα ^ 2 + 2 * (δ / 3) ^ (α / 2 - 1) * Iβ * Iα
  refine ⟨C, by positivity, fun w hw => ?_⟩
  have hsepw := (hsep w hw).1
  have hRKw := hRKbd w hw
  have htri : ∀ u v : ℝ,
      |u - v| ^ (β - 1) * |u - w 0| ^ (α / 2 - 1) * |v - w 1| ^ (α / 2 - 1) ≤
      (δ / 3) ^ (β - 1) * (|u - w 0| ^ (α / 2 - 1) * |v - w 1| ^ (α / 2 - 1)) +
      (δ / 3) ^ (α / 2 - 1) * (|u - v| ^ (β - 1) * |v - w 1| ^ (α / 2 - 1)) +
      (δ / 3) ^ (α / 2 - 1) * (|u - v| ^ (β - 1) * |u - w 0| ^ (α / 2 - 1)) := by
    intro u v
    have hcase : δ / 3 ≤ |u - v| ∨ δ / 3 ≤ |u - w 0| ∨ δ / 3 ≤ |v - w 1| := by
      by_contra h; push Not at h
      have h1 : |w 0 - w 1| ≤ |u - w 0| + |u - v| + |v - w 1| := by
        have ha : w 0 - w 1 = (-(u - w 0)) + (u - v) + (v - w 1) := by ring
        rw [ha]
        calc |-(u - w 0) + (u - v) + (v - w 1)|
            ≤ |-(u - w 0) + (u - v)| + |v - w 1| := abs_add_le _ _
          _ ≤ (|-(u - w 0)| + |u - v|) + |v - w 1| := by gcongr; exact abs_add_le _ _
          _ = |u - w 0| + |u - v| + |v - w 1| := by rw [abs_neg]
      linarith
    have hnn1 : 0 ≤ (δ / 3) ^ (β - 1) * (|u - w 0| ^ (α / 2 - 1) * |v - w 1| ^ (α / 2 - 1)) := by
      positivity
    have hnn2 : 0 ≤ (δ / 3) ^ (α / 2 - 1) * (|u - v| ^ (β - 1) * |v - w 1| ^ (α / 2 - 1)) := by
      positivity
    have hnn3 : 0 ≤ (δ / 3) ^ (α / 2 - 1) * (|u - v| ^ (β - 1) * |u - w 0| ^ (α / 2 - 1)) := by
      positivity
    rcases hcase with h1 | h2 | h3
    · have hp : |u - v| ^ (β - 1) ≤ (δ / 3) ^ (β - 1) :=
        rpl (by positivity) h1 (by linarith)
      have hle : |u - v| ^ (β - 1) * |u - w 0| ^ (α / 2 - 1) * |v - w 1| ^ (α / 2 - 1) ≤
          (δ / 3) ^ (β - 1) * (|u - w 0| ^ (α / 2 - 1) * |v - w 1| ^ (α / 2 - 1)) := by
        rw [mul_assoc]; exact mlmr hp (by positivity)
      linarith
    · have hp : |u - w 0| ^ (α / 2 - 1) ≤ (δ / 3) ^ (α / 2 - 1) :=
        rpl (by positivity) h2 (by linarith)
      have hle : |u - v| ^ (β - 1) * |u - w 0| ^ (α / 2 - 1) * |v - w 1| ^ (α / 2 - 1) ≤
          (δ / 3) ^ (α / 2 - 1) * (|u - v| ^ (β - 1) * |v - w 1| ^ (α / 2 - 1)) := by
        calc |u - v| ^ (β - 1) * |u - w 0| ^ (α / 2 - 1) * |v - w 1| ^ (α / 2 - 1)
            = |u - w 0| ^ (α / 2 - 1) * (|u - v| ^ (β - 1) * |v - w 1| ^ (α / 2 - 1)) := by ring
          _ ≤ (δ / 3) ^ (α / 2 - 1) * (|u - v| ^ (β - 1) * |v - w 1| ^ (α / 2 - 1)) :=
              mlmr hp (by positivity)
      linarith
    · have hp : |v - w 1| ^ (α / 2 - 1) ≤ (δ / 3) ^ (α / 2 - 1) :=
        rpl (by positivity) h3 (by linarith)
      have hle : |u - v| ^ (β - 1) * |u - w 0| ^ (α / 2 - 1) * |v - w 1| ^ (α / 2 - 1) ≤
          (δ / 3) ^ (α / 2 - 1) * (|u - v| ^ (β - 1) * |u - w 0| ^ (α / 2 - 1)) := by
        calc |u - v| ^ (β - 1) * |u - w 0| ^ (α / 2 - 1) * |v - w 1| ^ (α / 2 - 1)
            = |v - w 1| ^ (α / 2 - 1) * (|u - v| ^ (β - 1) * |u - w 0| ^ (α / 2 - 1)) := by ring
          _ ≤ (δ / 3) ^ (α / 2 - 1) * (|u - v| ^ (β - 1) * |u - w 0| ^ (α / 2 - 1)) :=
              mlmr hp (by positivity)
      linarith
  have hI0 := p_96 (p := α / 2 - 1) (t := t) (R := RK) (c := w 0)
    (by linarith) ht hRK.le hRKw.1
  have hI1 := p_96 (p := α / 2 - 1) (t := t) (R := RK) (c := w 1)
    (by linarith) ht hRK.le hRKw.2
  set μ0 := volume.restrict (Ioo 0 t)
  have hdom1 : Integrable (fun p : ℝ × ℝ => |p.1 - w 0| ^ (α / 2 - 1) * |p.2 - w 1| ^ (α / 2 - 1))
      (μ0.prod μ0) := hI0.1.mul_prod hI1.1
  have hdom2 : Integrable (fun p : ℝ × ℝ => |p.1 - p.2| ^ (β - 1) * |p.2 - w 1| ^ (α / 2 - 1))
      (μ0.prod μ0) := by
    have hmd2 : Measurable (fun p : ℝ × ℝ => |p.1 - p.2| ^ (β - 1) * |p.2 - w 1| ^ (α / 2 - 1)) :=
      ((mf.sub ms).abs.pow_const _).mul
        ((ms.sub mc).abs.pow_const _)
    rw [integrable_prod_iff' hmd2.aestronglyMeasurable]
    refine ⟨?_, ?_⟩
    · filter_upwards [ae_restrict_mem mIoo] with v hv
      have hIv := (p_96 (p := β - 1) (t := t) (R := t) (c := v)
        (by linarith) ht ht.le (by rw [abs_of_pos hv.1]; exact hv.2.le)).1
      exact hIv.mul_const _
    · have hm2 : StronglyMeasurable (fun p : ℝ × ℝ =>
          ‖|p.1 - p.2| ^ (β - 1) * |p.2 - w 1| ^ (α / 2 - 1)‖) :=
        (((mf.sub ms).abs.pow_const _).mul
          ((ms.sub mc).abs.pow_const _)).norm.stronglyMeasurable
      refine (hI1.1.const_mul Iβ).mono' hm2.integral_prod_left.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem mIoo] with v hv
      have hIv := p_96 (p := β - 1) (t := t) (R := t) (c := v)
        (by linarith) ht ht.le (by rw [abs_of_pos hv.1]; exact hv.2.le)
      rw [nON (iNN (fun _ => by positivity))]
      have hmul : ∫ u : ℝ, ‖|u - v| ^ (β - 1) * |v - w 1| ^ (α / 2 - 1)‖ ∂μ0 =
          (∫ u in Ioo 0 t, |u - v| ^ (β - 1)) * |v - w 1| ^ (α / 2 - 1) := by
        rw [← integral_mul_const]; refine ica (eo fun u => ?_)
        exact nON (by positivity)
      rw [hmul]
      exact mlmr hIv.2 (by positivity)
  have hdom3 : Integrable (fun p : ℝ × ℝ => |p.1 - p.2| ^ (β - 1) * |p.1 - w 0| ^ (α / 2 - 1))
      (μ0.prod μ0) := by
    have hmd3 : Measurable (fun p : ℝ × ℝ => |p.1 - p.2| ^ (β - 1) * |p.1 - w 0| ^ (α / 2 - 1)) :=
      ((mf.sub ms).abs.pow_const _).mul
        ((mf.sub mc).abs.pow_const _)
    rw [iPI hmd3.aestronglyMeasurable]
    refine ⟨?_, ?_⟩
    · filter_upwards [ae_restrict_mem mIoo] with u hu
      have hIu := (p_96 (p := β - 1) (t := t) (R := t) (c := u)
        (by linarith) ht ht.le (by rw [abs_of_pos hu.1]; exact hu.2.le)).1
      exact (hIu.congr (eo fun v => by rw [aSC])).mul_const _
    · have hm3 : StronglyMeasurable (fun p : ℝ × ℝ =>
          ‖|p.1 - p.2| ^ (β - 1) * |p.1 - w 0| ^ (α / 2 - 1)‖) :=
        (((mf.sub ms).abs.pow_const _).mul
          ((mf.sub mc).abs.pow_const _)).norm.stronglyMeasurable
      refine (hI0.1.const_mul Iβ).mono' hm3.integral_prod_right.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem mIoo] with u hu
      have hIu := p_96 (p := β - 1) (t := t) (R := t) (c := u)
        (by linarith) ht ht.le (by rw [abs_of_pos hu.1]; exact hu.2.le)
      rw [nON (iNN (fun _ => by positivity))]
      have hmul : ∫ v : ℝ, ‖|u - v| ^ (β - 1) * |u - w 0| ^ (α / 2 - 1)‖ ∂μ0 =
          (∫ v in Ioo 0 t, |v - u| ^ (β - 1)) * |u - w 0| ^ (α / 2 - 1) := by
        rw [← integral_mul_const]; refine ica (eo fun v => ?_)
        dsimp only; rw [nON (by positivity), aSC]
      rw [hmul]
      exact mlmr hIu.2 (by positivity)
  have hdom_all := ((hdom1.const_mul ((δ / 3) ^ (β - 1))).add
    (hdom2.const_mul ((δ / 3) ^ (α / 2 - 1)))).add
    (hdom3.const_mul ((δ / 3) ^ (α / 2 - 1)))
  have hprod_uv : Integrable (fun p : ℝ × ℝ =>
      |p.1 - p.2| ^ (β - 1) * |p.1 - w 0| ^ (α / 2 - 1) * |p.2 - w 1| ^ (α / 2 -
        1)) (μ0.prod μ0) := by
    have hm_uv : Measurable (fun p : ℝ × ℝ =>
        |p.1 - p.2| ^ (β - 1) * |p.1 - w 0| ^ (α / 2 - 1) * |p.2 - w 1| ^ (α / 2 - 1)) :=
      (((mf.sub ms).abs.pow_const _).mul
        ((mf.sub mc).abs.pow_const _)).mul
        ((ms.sub mc).abs.pow_const _)
    refine hdom_all.mono' hm_uv.aestronglyMeasurable (eo fun ⟨u, v⟩ => ?_)
    rw [nON (by positivity)]; exact htri u v
  have hbd_uv : |∫ u in Ioo 0 t, ∫ v in Ioo 0 t,
      |u - v| ^ (β - 1) * |u - w 0| ^ (α / 2 - 1) * |v - w 1| ^ (α / 2 - 1)| ≤ C := by
    rw [abs_of_nonneg (sINN mIoo fun _ _ =>
      sINN mIoo fun _ _ => by positivity)]
    rw [← integral_prod _ hprod_uv]
    have hle : ∫ p : ℝ × ℝ, |p.1 - p.2| ^ (β - 1) * |p.1 - w 0| ^ (α / 2 - 1) * |p.2 -
      w 1| ^ (α / 2 - 1)
          ∂(μ0.prod μ0) ≤
        ∫ p : ℝ × ℝ, ((δ / 3) ^ (β - 1) * (|p.1 - w 0| ^ (α / 2 - 1) * |p.2 - w 1| ^ (α / 2 - 1)) +
          (δ / 3) ^ (α / 2 - 1) * (|p.1 - p.2| ^ (β - 1) * |p.2 - w 1| ^ (α / 2 - 1)) +
          (δ / 3) ^ (α / 2 - 1) * (|p.1 - p.2| ^ (β - 1) * |p.1 - w 0| ^ (α / 2 - 1)))
          ∂(μ0.prod μ0) := by
      refine iMA hprod_uv hdom_all (eo fun ⟨u, v⟩ => htri u v)
    refine hle.trans ?_
    have h12 : Integrable (fun p : ℝ × ℝ =>
        (δ / 3) ^ (β - 1) * (|p.1 - w 0| ^ (α / 2 - 1) * |p.2 - w 1| ^ (α / 2 - 1)) +
        (δ / 3) ^ (α / 2 - 1) * (|p.1 - p.2| ^ (β - 1) * |p.2 - w 1| ^ (α / 2 - 1)))
        (μ0.prod μ0) := (hdom1.const_mul _).add (hdom2.const_mul _)
    rw [integral_add h12 (hdom3.const_mul _), integral_add (hdom1.const_mul _) (hdom2.const_mul _),
      icm, icm, icm]
    have hb1 : ∫ p : ℝ × ℝ, |p.1 - w 0| ^ (α / 2 - 1) * |p.2 - w 1| ^ (α / 2 -
      1) ∂(μ0.prod μ0) ≤ Iα ^ 2 := by
      rw [iPM (f := fun u : ℝ => |u - w 0| ^ (α / 2 - 1)) (g := fun v : ℝ => |v - w 1| ^ (α / 2 -
        1)), sq]
      exact mul_le_mul hI0.2 hI1.2
        (sINN mIoo (fun _ _ => by positivity)) hIα_nn
    have hb2 : ∫ p : ℝ × ℝ, |p.1 - p.2| ^ (β - 1) * |p.2 - w 1| ^ (α / 2 - 1) ∂(μ0.prod μ0) ≤ Iβ *
      Iα := by
      rw [integral_prod_symm _ hdom2]
      calc ∫ v : ℝ, (∫ u : ℝ, |u - v| ^ (β - 1) * |v - w 1| ^ (α / 2 - 1) ∂μ0) ∂μ0
          ≤ ∫ v : ℝ, Iβ * |v - w 1| ^ (α / 2 - 1) ∂μ0 := by
            refine iMA hdom2.integral_prod_right (hI1.1.const_mul Iβ) ?_
            filter_upwards [ae_restrict_mem mIoo] with v hv
            have hIv := p_96 (p := β - 1) (t := t) (R := t) (c := v)
              (by linarith) ht ht.le (by rw [abs_of_pos hv.1]; exact hv.2.le)
            rw [integral_mul_const]
            exact mlmr hIv.2 (by positivity)
        _ = Iβ * ∫ v in Ioo 0 t, |v - w 1| ^ (α / 2 - 1) := icm _ _
        _ ≤ Iβ * Iα := mlml hI1.2 hIβ_nn
    have hb3 : ∫ p : ℝ × ℝ, |p.1 - p.2| ^ (β - 1) * |p.1 - w 0| ^ (α / 2 - 1) ∂(μ0.prod μ0) ≤ Iβ *
      Iα := by
      rw [integral_prod _ hdom3]
      calc ∫ u : ℝ, (∫ v : ℝ, |u - v| ^ (β - 1) * |u - w 0| ^ (α / 2 - 1) ∂μ0) ∂μ0
          ≤ ∫ u : ℝ, Iβ * |u - w 0| ^ (α / 2 - 1) ∂μ0 := by
            refine iMA hdom3.integral_prod_left (hI0.1.const_mul Iβ) ?_
            filter_upwards [ae_restrict_mem mIoo] with u hu
            have hIu := p_96 (p := β - 1) (t := t) (R := t) (c := u)
              (by linarith) ht ht.le (by rw [abs_of_pos hu.1]; exact hu.2.le)
            have hmul : ∫ v : ℝ, |u - v| ^ (β - 1) * |u - w 0| ^ (α / 2 - 1) ∂μ0 =
                (∫ v in Ioo 0 t, |v - u| ^ (β - 1)) * |u - w 0| ^ (α / 2 - 1) := by
              rw [integral_mul_const]; congr 1
              refine sICF mIoo fun v _ => by rw [aSC]
            rw [hmul]
            exact mlmr hIu.2 (by positivity)
        _ = Iβ * ∫ u in Ioo 0 t, |u - w 0| ^ (α / 2 - 1) := icm _ _
        _ ≤ Iβ * Iα := mlml hI0.2 hIβ_nn
    dsimp only [C]
    nlinarith [rpn (show 0 ≤ δ / 3 by positivity) (β - 1),
      rpn (show 0 ≤ δ / 3 by positivity) (α / 2 - 1)]
  exact ⟨hprod_uv, hbd_uv⟩
lemma p_101 {t α β : ℝ} (ht : 0 < t) (hα0 : 0 < α) (hα1 : α < 1)
    (hβ0 : 0 < β) (hβ1 : β < 1) {K : Set E2} (hK : IsCompact K) (hKsub : K ⊆ p_57 t) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ w ∈ K,
      Integrable (fun q : ℝ × ℝ =>
        |q.1| ^ (β - 1) *
        ((Ioo 0 t).indicator (fun s => |s - w 0| ^ (α / 2 - 1)) (q.2 + q.1) *
         (Ioo 0 t).indicator (fun s => |s - w 1| ^ (α / 2 - 1)) q.2)) (volume.prod volume) ∧
      (∫ ξ : ℝ, |ξ| ^ (β - 1) * psiKernel t α (w 0) (w 1) ξ =
        ∫ u in Ioo 0 t, ∫ v in Ioo 0 t,
          |u - v| ^ (β - 1) * |u - w 0| ^ (α / 2 - 1) * |v - w 1| ^ (α / 2 - 1)) ∧
      |∫ u in Ioo 0 t, ∫ v in Ioo 0 t,
        |u - v| ^ (β - 1) * |u - w 0| ^ (α / 2 - 1) * |v - w 1| ^ (α / 2 - 1)| ≤ C := by
  obtain ⟨C, hC_nn, hC⟩ := p_100 ht hα0 hα1 hβ0 hβ1 hK hKsub
  refine ⟨C, hC_nn, fun w hw => ?_⟩
  obtain ⟨hprod_uv, hbd_uv⟩ := hC w hw
  have hprod_ξv : Integrable (fun q : ℝ × ℝ =>
      |q.1| ^ (β - 1) *
      ((Ioo 0 t).indicator (fun s => |s - w 0| ^ (α / 2 - 1)) (q.2 + q.1) *
       (Ioo 0 t).indicator (fun s => |s - w 1| ^ (α / 2 - 1)) q.2)) (volume.prod volume) := by
    have hm : AESM (fun q : ℝ × ℝ =>
        |q.1| ^ (β - 1) *
        ((Ioo 0 t).indicator (fun s => |s - w 0| ^ (α / 2 - 1)) (q.2 + q.1) *
         (Ioo 0 t).indicator (fun s => |s - w 1| ^ (α / 2 - 1)) q.2)) (volume.prod volume) := by
      have hm1 : Measurable (fun q : ℝ × ℝ =>
          (Ioo 0 t).indicator (fun s => |s - w 0| ^ (α / 2 - 1)) (q.2 + q.1)) := by
        have : (fun q : ℝ × ℝ =>
          (Ioo 0 t).indicator (fun s => |s - w 0| ^ (α / 2 - 1)) (q.2 + q.1)) =
            (fun q : ℝ × ℝ => (Ioo 0 t).indicator (fun _ => (1 : ℝ)) (q.2 + q.1) *
              |(q.2 + q.1) - w 0| ^ (α / 2 - 1)) := by
          ext q; by_cases h : q.2 + q.1 ∈ Ioo 0 t <;> simp [h]
        rw [this]
        exact ((mc.indicator mIoo).comp
          (ms.add mf)).mul (by measurability)
      have hm2 : Measurable (fun q : ℝ × ℝ =>
          (Ioo 0 t).indicator (fun s => |s - w 1| ^ (α / 2 - 1)) q.2) := by
        have : (fun q : ℝ × ℝ => (Ioo 0 t).indicator (fun s => |s - w 1| ^ (α / 2 - 1)) q.2) =
            (fun q : ℝ × ℝ => (Ioo 0 t).indicator (fun _ => (1 : ℝ)) q.2 *
              |q.2 - w 1| ^ (α / 2 - 1)) := by
          ext q; by_cases h : q.2 ∈ Ioo 0 t <;> simp [h]
        rw [this]
        exact ((mc.indicator mIoo).comp ms).mul (by measurability)
      exact ((by measurability : Measurable (fun q : ℝ × ℝ => |q.1| ^ (β - 1))).mul
        (hm1.mul hm2)).aestronglyMeasurable
    rw [integrable_prod_iff' hm]
    have hae_v := ((integrable_prod_iff' hprod_uv.aestronglyMeasurable).mp hprod_uv).1
    have hint_v := ((integrable_prod_iff' hprod_uv.aestronglyMeasurable).mp hprod_uv).2
    refine ⟨?_, ?_⟩
    · filter_upwards [ae_imp_of_ae_restrict hae_v] with v hv_int
      by_cases hv : v ∈ Ioo 0 t
      · have h1 := (IntegrableOn.integrable_indicator (hv_int hv) mIoo).comp_add_left v
        refine h1.congr (eo fun ξ => ?_)
        dsimp only [Function.comp_apply]
        by_cases hvξ : v + ξ ∈ Ioo 0 t
        · rw [iom hvξ, iom hvξ, iom hv,
            show v + ξ - v = ξ by ring]; ring
        · rw [ion hvξ, ion hvξ, zM, mZ]
      · have hz : (fun ξ : ℝ => |ξ| ^ (β - 1) *
            ((Ioo 0 t).indicator (fun s => |s - w 0| ^ (α / 2 - 1)) (v + ξ) *
             (Ioo 0 t).indicator (fun s => |s - w 1| ^ (α / 2 - 1)) v)) = 0 := by
          ext ξ; rw [ion hv, mZ, mZ]; rfl
        rw [hz]; exact integrable_zero _ _ _
    · refine (IntegrableOn.integrable_indicator hint_v mIoo).congr ?_
      filter_upwards with v
      by_cases hv : v ∈ Ioo 0 t
      · rw [iom hv]
        have hsh := integral_add_left_eq_self (μ := (volume : Measure ℝ))
          (fun u : ℝ => (Ioo 0 t).indicator (fun u =>
            ‖|u - v| ^ (β - 1) * |u - w 0| ^ (α / 2 - 1) * |v - w 1| ^ (α / 2 - 1)‖) u) v
        rw [iInd mIoo] at hsh
        rw [← hsh]
        refine ica (eo fun ξ => ?_)
        dsimp only
        by_cases hvξ : v + ξ ∈ Ioo 0 t
        · rw [iom hvξ, iom hvξ, iom hv,
            show v + ξ - v = ξ by ring, mul_assoc]
        · rw [ion hvξ, ion hvξ, zM, mZ, nZ]
      · rw [ion hv]
        have hz : ∀ ξ : ℝ, ‖|ξ| ^ (β - 1) *
            ((Ioo 0 t).indicator (fun s => |s - w 0| ^ (α / 2 - 1)) (v + ξ) *
             (Ioo 0 t).indicator (fun s => |s - w 1| ^ (α / 2 - 1)) v)‖ = 0 :=
          fun ξ => by rw [ion hv, mZ, mZ, nZ]
        simp only [hz, iZr]
  have heq : ∫ ξ : ℝ, |ξ| ^ (β - 1) * psiKernel t α (w 0) (w 1) ξ =
      ∫ u in Ioo 0 t, ∫ v in Ioo 0 t,
        |u - v| ^ (β - 1) * |u - w 0| ^ (α / 2 - 1) * |v - w 1| ^ (α / 2 - 1) := by
    have hpull : ∫ ξ : ℝ, |ξ| ^ (β - 1) * psiKernel t α (w 0) (w 1) ξ =
        ∫ ξ : ℝ, ∫ v : ℝ, |ξ| ^ (β - 1) *
          ((Ioo 0 t).indicator (fun s => |s - w 0| ^ (α / 2 - 1)) (v + ξ) *
           (Ioo 0 t).indicator (fun s => |s - w 1| ^ (α / 2 - 1)) v) := by
      refine ica (eo fun ξ => ?_)
      dsimp only [psiKernel]; rw [icm]
    rw [hpull, iIS hprod_ξv]
    symm; rw [iIS hprod_uv]; symm
    rw [← iInd mIoo]
    refine ica (eo fun v => ?_)
    dsimp only
    by_cases hv : v ∈ Ioo 0 t
    · rw [iom hv, iom hv]
      have hsh := integral_add_left_eq_self (μ := (volume : Measure ℝ))
        (fun u : ℝ => (Ioo 0 t).indicator (fun u =>
          |u - v| ^ (β - 1) * |u - w 0| ^ (α / 2 - 1) * |v - w 1| ^ (α / 2 - 1)) u) v
      rw [iInd mIoo] at hsh
      rw [← hsh]
      refine ica (eo fun ξ => ?_)
      dsimp only
      by_cases hvξ : v + ξ ∈ Ioo 0 t
      · rw [iom hvξ, iom hvξ,
          show v + ξ - v = ξ by ring, mul_assoc]
      · rw [ion hvξ, ion hvξ, zM, mZ]
    · simp only [ion hv, mZ, iZr]
  exact ⟨hprod_ξv, heq, hbd_uv⟩
lemma p_102 {t α RK δ : ℝ} (ht : 0 < t) (hα0 : 0 < α) (hα1 : α < 1)
    (hRK : 0 < RK) (hδ : 0 < δ) {w : E2} (hsep01 : δ ≤ |w 0 - w 1|)
    (hRKw : |w 0| ≤ RK ∧ |w 1| ≤ RK) :
    let Iα : ℝ := ∫ y in Icc (-(t + RK)) (t + RK), |y| ^ (α / 2 - 1)
    Integrable (fun v : ℝ =>
      (Ioo 0 t).indicator (fun s => |s - w 0| ^ (α / 2 - 1)) v *
      (Ioo 0 t).indicator (fun s => |s - w 1| ^ (α / 2 - 1)) v) volume ∧
    |psiKernel t α (w 0) (w 1) 0| ≤ 2 * (δ / 2) ^ (α / 2 - 1) * Iα ∧
    Integrable (fun ξ : ℝ => psiKernel t α (w 0) (w 1) ξ) volume ∧
    ∫ ξ : ℝ, psiKernel t α (w 0) (w 1) ξ ≤ Iα ^ 2 := by
  intro Iα
  set C0 : ℝ := 2 * (δ / 2) ^ (α / 2 - 1) * Iα
  have hIα_nn : 0 ≤ Iα := sINN mIcc (fun _ _ => by positivity)
  have hI0 := p_96 (p := α / 2 - 1) (t := t) (R := RK) (c := w 0)
    (by linarith) ht hRK.le hRKw.1
  have hI1 := p_96 (p := α / 2 - 1) (t := t) (R := RK) (c := w 1)
    (by linarith) ht hRK.le hRKw.2
  have hpsi0_int : Integrable (fun v : ℝ =>
      (Ioo 0 t).indicator (fun s => |s - w 0| ^ (α / 2 - 1)) v *
      (Ioo 0 t).indicator (fun s => |s - w 1| ^ (α / 2 - 1)) v) volume := by
    have hdom : Integrable (fun v : ℝ =>
        (δ / 2) ^ (α / 2 - 1) * ((Ioo 0 t).indicator (fun s => |s - w 1| ^ (α / 2 - 1)) v +
          (Ioo 0 t).indicator (fun s => |s - w 0| ^ (α / 2 - 1)) v)) volume :=
      ((hI1.1.integrable_indicator mIoo).add
        (hI0.1.integrable_indicator mIoo)).const_mul _
    refine hdom.mono' (Measurable.aestronglyMeasurable (by measurability)) (eo fun v => ?_)
    rw [nON (mNN (inn (fun _ _ => by positivity) _)
      (inn (fun _ _ => by positivity) _))]
    by_cases hv : v ∈ Ioo 0 t
    · rw [iom hv, iom hv]
      have hcase : δ / 2 ≤ |v - w 0| ∨ δ / 2 ≤ |v - w 1| := by
        by_contra h; push Not at h
        have htri : |w 0 - w 1| ≤ |v - w 0| + |v - w 1| := by
          have : w 0 - w 1 = -(v - w 0) + (v - w 1) := by ring
          rw [this]; exact (abs_add_le _ _).trans_eq (by rw [abs_neg])
        linarith
      rcases hcase with h1 | h2
      · have hp : |v - w 0| ^ (α / 2 - 1) ≤ (δ / 2) ^ (α / 2 - 1) :=
          rpl (by positivity) h1 (by linarith)
        have hle := mlmr hp (rpn (aNN (v - w 1)) (α / 2 - 1))
        nlinarith [rpn (show 0 ≤ δ / 2 by positivity) (α / 2 - 1),
          rpn (aNN (v - w 0)) (α / 2 - 1)]
      · have hp : |v - w 1| ^ (α / 2 - 1) ≤ (δ / 2) ^ (α / 2 - 1) :=
          rpl (by positivity) h2 (by linarith)
        have hle := mlml hp (rpn (aNN (v - w 0)) (α / 2 - 1))
        nlinarith [rpn (show 0 ≤ δ / 2 by positivity) (α / 2 - 1),
          rpn (aNN (v - w 1)) (α / 2 - 1)]
    · rw [ion hv, ion hv, zM, add_zero, mZ]
  have hpsi0_le : |psiKernel t α (w 0) (w 1) 0| ≤ C0 := by
    have hnn : 0 ≤ psiKernel t α (w 0) (w 1) 0 :=
      iNN (fun v => mNN (inn (fun _ _ => by positivity) _)
        (inn (fun _ _ => by positivity) _))
    rw [abs_of_nonneg hnn]
    have hdom : Integrable (fun v : ℝ =>
        (δ / 2) ^ (α / 2 - 1) * ((Ioo 0 t).indicator (fun s => |s - w 1| ^ (α / 2 - 1)) v +
          (Ioo 0 t).indicator (fun s => |s - w 0| ^ (α / 2 - 1)) v)) volume :=
      ((hI1.1.integrable_indicator mIoo).add
        (hI0.1.integrable_indicator mIoo)).const_mul _
    have hle : psiKernel t α (w 0) (w 1) 0 ≤
        ∫ v : ℝ, (δ / 2) ^ (α / 2 - 1) * ((Ioo 0 t).indicator (fun s => |s - w 1| ^ (α / 2 - 1)) v +
          (Ioo 0 t).indicator (fun s => |s - w 0| ^ (α / 2 - 1)) v) := by
      dsimp only [psiKernel]; simp_rw [add_zero]
      refine iMA hpsi0_int hdom (eo fun v => ?_)
      dsimp only
      by_cases hv : v ∈ Ioo 0 t
      · rw [iom hv, iom hv]
        have hcase : δ / 2 ≤ |v - w 0| ∨ δ / 2 ≤ |v - w 1| := by
          by_contra h; push Not at h
          have htri : |w 0 - w 1| ≤ |v - w 0| + |v - w 1| := by
            have : w 0 - w 1 = -(v - w 0) + (v - w 1) := by ring
            rw [this]; exact (abs_add_le _ _).trans_eq (by rw [abs_neg])
          linarith
        rcases hcase with h1 | h2
        · have hp : |v - w 0| ^ (α / 2 - 1) ≤ (δ / 2) ^ (α / 2 - 1) :=
            rpl (by positivity) h1 (by linarith)
          have hle := mlmr hp (rpn (aNN (v - w 1)) (α / 2 - 1))
          nlinarith [rpn (show 0 ≤ δ / 2 by positivity) (α / 2 - 1),
            rpn (aNN (v - w 0)) (α / 2 - 1)]
        · have hp : |v - w 1| ^ (α / 2 - 1) ≤ (δ / 2) ^ (α / 2 - 1) :=
            rpl (by positivity) h2 (by linarith)
          have hle := mlml hp (rpn (aNN (v - w 0)) (α / 2 - 1))
          nlinarith [rpn (show 0 ≤ δ / 2 by positivity) (α / 2 - 1),
            rpn (aNN (v - w 1)) (α / 2 - 1)]
      · rw [ion hv, ion hv, zM, add_zero, mZ]
    rw [icm, integral_add (hI1.1.integrable_indicator mIoo)
      (hI0.1.integrable_indicator mIoo),
      iInd mIoo, iInd mIoo] at hle
    dsimp only [C0]
    nlinarith [hI0.2, hI1.2, rpn (show 0 ≤ δ / 2 by positivity) (α / 2 - 1)]
  have hprod_psi : Integrable (fun q : ℝ × ℝ =>
      (Ioo 0 t).indicator (fun s => |s - w 0| ^ (α / 2 - 1)) (q.2 + q.1) *
      (Ioo 0 t).indicator (fun s => |s - w 1| ^ (α / 2 - 1)) q.2) (volume.prod volume) := by
    have hm : AESM (fun q : ℝ × ℝ =>
        (Ioo 0 t).indicator (fun s => |s - w 0| ^ (α / 2 - 1)) (q.2 + q.1) *
        (Ioo 0 t).indicator (fun s => |s - w 1| ^ (α / 2 - 1)) q.2) (volume.prod volume) := by
      have hm1 : Measurable (fun q : ℝ × ℝ =>
          (Ioo 0 t).indicator (fun s => |s - w 0| ^ (α / 2 - 1)) (q.2 + q.1)) := by
        have : (fun q : ℝ × ℝ =>
          (Ioo 0 t).indicator (fun s => |s - w 0| ^ (α / 2 - 1)) (q.2 + q.1)) =
            (fun q : ℝ × ℝ => (Ioo 0 t).indicator (fun _ => (1 : ℝ)) (q.2 + q.1) *
              |(q.2 + q.1) - w 0| ^ (α / 2 - 1)) := by
          ext q; by_cases h : q.2 + q.1 ∈ Ioo 0 t <;> simp [h]
        rw [this]
        exact ((mc.indicator mIoo).comp
          (ms.add mf)).mul (by measurability)
      have hm2 : Measurable (fun q : ℝ × ℝ =>
          (Ioo 0 t).indicator (fun s => |s - w 1| ^ (α / 2 - 1)) q.2) := by
        have : (fun q : ℝ × ℝ => (Ioo 0 t).indicator (fun s => |s - w 1| ^ (α / 2 - 1)) q.2) =
            (fun q : ℝ × ℝ => (Ioo 0 t).indicator (fun _ => (1 : ℝ)) q.2 *
              |q.2 - w 1| ^ (α / 2 - 1)) := by
          ext q; by_cases h : q.2 ∈ Ioo 0 t <;> simp [h]
        rw [this]
        exact ((mc.indicator mIoo).comp ms).mul (by measurability)
      exact (hm1.mul hm2).aestronglyMeasurable
    rw [integrable_prod_iff' hm]
    refine ⟨eo fun v => ?_, ?_⟩
    · exact ((hI0.1.integrable_indicator mIoo).comp_add_left v).mul_const
        ((Ioo 0 t).indicator (fun s => |s - w 1| ^ (α / 2 - 1)) v)
    · have hval : (fun v : ℝ => ∫ ξ : ℝ,
          ‖(Ioo 0 t).indicator (fun s => |s - w 0| ^ (α / 2 - 1)) (v + ξ) *
           (Ioo 0 t).indicator (fun s => |s - w 1| ^ (α / 2 - 1)) v‖) =
          (fun v : ℝ => (∫ u in Ioo 0 t, |u - w 0| ^ (α / 2 - 1)) *
            (Ioo 0 t).indicator (fun s => |s - w 1| ^ (α / 2 - 1)) v) := by
        ext v
        have hnn : ∀ ξ : ℝ, ‖(Ioo 0 t).indicator (fun s => |s - w 0| ^ (α / 2 - 1)) (v + ξ) *
            (Ioo 0 t).indicator (fun s => |s - w 1| ^ (α / 2 - 1)) v‖ =
            (Ioo 0 t).indicator (fun s => |s - w 0| ^ (α / 2 - 1)) (v + ξ) *
            (Ioo 0 t).indicator (fun s => |s - w 1| ^ (α / 2 - 1)) v := fun ξ =>
          nON (mNN (inn (fun _ _ => by positivity) _)
            (inn (fun _ _ => by positivity) _))
        simp_rw [hnn, integral_mul_const, integral_add_left_eq_self, iInd mIoo]
      rw [hval]
      exact (hI1.1.integrable_indicator mIoo).const_mul _
  have hpsi_int : Integrable (fun ξ : ℝ => psiKernel t α (w 0) (w 1) ξ) volume :=
    hprod_psi.integral_prod_left
  have hpsi_total : ∫ ξ : ℝ, psiKernel t α (w 0) (w 1) ξ ≤ Iα ^ 2 := by
    dsimp only [psiKernel]
    rw [iIS hprod_psi]
    have hval : ∀ v : ℝ, (∫ ξ : ℝ,
        (Ioo 0 t).indicator (fun s => |s - w 0| ^ (α / 2 - 1)) (v + ξ) *
        (Ioo 0 t).indicator (fun s => |s - w 1| ^ (α / 2 - 1)) v) =
        (∫ u in Ioo 0 t, |u - w 0| ^ (α / 2 - 1)) *
          (Ioo 0 t).indicator (fun s => |s - w 1| ^ (α / 2 - 1)) v := fun v => by
      rw [integral_mul_const, integral_add_left_eq_self, iInd mIoo]
    simp_rw [hval, icm, iInd mIoo, sq]
    exact mul_le_mul hI0.2 hI1.2 (sINN mIoo (fun _ _ => by positivity)) hIα_nn
  exact ⟨hpsi0_int, hpsi0_le, hpsi_int, hpsi_total⟩
lemma p_103 {t α RK δ : ℝ} (ht : 0 < t) (hα0 : 0 < α) (hα1 : α < 1)
    (hRK : 0 < RK) (hδ : 0 < δ) {w : E2}
    (hsep01 : δ ≤ |w 0 - w 1|) (hsep0 : δ ≤ |w 0|) (hsep0t : δ ≤ |w 0 - t|)
    (hsep1 : δ ≤ |w 1|) (hsep1t : δ ≤ |w 1 - t|)
    (hRKw : |w 0| ≤ RK ∧ |w 1| ≤ RK)
    (hpsi0_int : Integrable (fun v : ℝ =>
      (Ioo 0 t).indicator (fun s => |s - w 0| ^ (α / 2 - 1)) v *
      (Ioo 0 t).indicator (fun s => |s - w 1| ^ (α / 2 - 1)) v) volume) :
    let r := δ / 6
    let Iα : ℝ := ∫ y in Icc (-(t + RK)) (t + RK), |y| ^ (α / 2 - 1)
    let Cshift : ℝ := ∫ y : ℝ, abs (|y - 1| ^ (α / 2 - 1) - |y| ^ (α / 2 - 1))
    let A1 : ℝ := 2 * (δ / 2) ^ (α / 2 - 1) * (δ / 2) ^ (α / 2 - 1) +
      |α / 2 - 1| * r ^ (α / 2 - 2) * Iα
    let A2 : ℝ := (2 * δ / 3) ^ (α / 2 - 1) * Cshift
    ∀ ξ : ℝ, ξ ∈ Icc (-r) r →
      |psiKernel t α (w 0) (w 1) ξ - psiKernel t α (w 0) (w 1) 0| ≤
        A1 * |ξ| + A2 * |ξ| ^ (α / 2) := by
  intro r Iα Cshift A1 A2
  have hr : 0 < r := by positivity
  have hI0 := p_96 (p := α / 2 - 1) (t := t) (R := RK) (c := w 0)
    (by linarith) ht hRK.le hRKw.1
  have hI1 := p_96 (p := α / 2 - 1) (t := t) (R := RK) (c := w 1)
    (by linarith) ht hRK.le hRKw.2
  have hnear : ∀ ξ : ℝ, ξ ∈ Icc (-r) r →
      |psiKernel t α (w 0) (w 1) ξ - psiKernel t α (w 0) (w 1) 0| ≤
        A1 * |ξ| + A2 * |ξ| ^ (α / 2) := by
    intro ξ hξ
    have hξr : |ξ| ≤ δ / 6 := abs_le.mpr hξ
    have hpsiξ_int : Integrable (fun v : ℝ =>
        (Ioo 0 t).indicator (fun s => |s - w 0| ^ (α / 2 - 1)) (v + ξ) *
        (Ioo 0 t).indicator (fun s => |s - w 1| ^ (α / 2 - 1)) v) volume := by
      have hdom : Integrable (fun v : ℝ =>
          (δ / 3) ^ (α / 2 - 1) * ((Ioo 0 t).indicator (fun s => |s - w 1| ^ (α / 2 - 1)) v +
            (Ioo 0 t).indicator (fun s => |s - w 0| ^ (α / 2 - 1)) (v + ξ))) volume :=
        ((hI1.1.integrable_indicator mIoo).add
          ((hI0.1.integrable_indicator mIoo).comp_add_right ξ)).const_mul _
      refine hdom.mono' (Measurable.aestronglyMeasurable (by measurability)) (eo fun v => ?_)
      rw [nON (mNN (inn (fun _ _ => by positivity) _)
        (inn (fun _ _ => by positivity) _))]
      by_cases hv : v ∈ Ioo 0 t
      · by_cases hvξ : v + ξ ∈ Ioo 0 t
        · rw [iom hvξ, iom hv]
          have hcase : δ / 3 ≤ |v + ξ - w 0| ∨ δ / 3 ≤ |v - w 1| := by
            by_contra h; push Not at h
            have htri : |w 0 - w 1| ≤ |v + ξ - w 0| + |ξ| + |v - w 1| := by
              have : w 0 - w 1 = -(v + ξ - w 0) + ξ + (v - w 1) := by ring
              rw [this]
              calc |-(v + ξ - w 0) + ξ + (v - w 1)|
                  ≤ |-(v + ξ - w 0) + ξ| + |v - w 1| := abs_add_le _ _
                _ ≤ (|-(v + ξ - w 0)| + |ξ|) + |v - w 1| := by gcongr; exact abs_add_le _ _
                _ = |v + ξ - w 0| + |ξ| + |v - w 1| := by rw [abs_neg]
            linarith
          rcases hcase with h1 | h2
          · have hp : |v + ξ - w 0| ^ (α / 2 - 1) ≤ (δ / 3) ^ (α / 2 - 1) :=
              rpl (by positivity) h1 (by linarith)
            have hle := mlmr hp (rpn (aNN (v - w 1)) (α / 2 - 1))
            nlinarith [rpn (show 0 ≤ δ / 3 by positivity) (α / 2 - 1),
              rpn (aNN (v + ξ - w 0)) (α / 2 - 1)]
          · have hp : |v - w 1| ^ (α / 2 - 1) ≤ (δ / 3) ^ (α / 2 - 1) :=
              rpl (by positivity) h2 (by linarith)
            have hle := mlml hp (rpn (aNN (v + ξ - w 0)) (α / 2 - 1))
            nlinarith [rpn (show 0 ≤ δ / 3 by positivity) (α / 2 - 1),
              rpn (aNN (v - w 1)) (α / 2 - 1)]
        · rw [ion hvξ, zM]
          exact mNN (by positivity) (add_nonneg (inn (fun _ _ => by positivity) _)
            (le_refl 0))
      · rw [ion hv, mZ]
        exact mNN (by positivity) (add_nonneg (le_refl 0)
          (inn (fun _ _ => by positivity) _))
    dsimp only [psiKernel]; simp_rw [add_zero]
    rw [← integral_sub hpsiξ_int hpsi0_int]
    set fB1 : ℝ → ℝ := (Icc 0 |ξ|).indicator (fun _ =>
      (δ / 2) ^ (α / 2 - 1) * (δ / 2) ^ (α / 2 - 1))
    set fB2 : ℝ → ℝ := (Icc (t - |ξ|) t).indicator (fun _ =>
      (δ / 2) ^ (α / 2 - 1) * (δ / 2) ^ (α / 2 - 1))
    set fM1 : ℝ → ℝ := fun v => (|α / 2 - 1| * r ^ (α / 2 - 2) * |ξ|) *
      (Ioo 0 t).indicator (fun s => |s - w 1| ^ (α / 2 - 1)) v
    set fM2 : ℝ → ℝ := fun v => (2 * δ / 3) ^ (α / 2 - 1) *
      abs (|(w 0 - ξ) - v| ^ (α / 2 - 1) - |w 0 - v| ^ (α / 2 - 1))
    have hfB1 : Integrable fB1 volume :=
      (iOC (by rw [volume_Icc]; exact eLT.ne)).integrable_indicator
        mIcc
    have hfB2 : Integrable fB2 volume :=
      (iOC (by rw [volume_Icc]; exact eLT.ne)).integrable_indicator
        mIcc
    have hfM1 : Integrable fM1 volume := (hI1.1.integrable_indicator mIoo).const_mul _
    have hfM2 : Integrable fM2 volume := by
      have h1 : Integrable (fun v : ℝ =>
        abs (|(w 0 - ξ) - v| ^ (α / 2 - 1) - |w 0 - v| ^ (α / 2 - 1))) volume := by
        by_cases hξ0 : ξ = 0
        · subst hξ0; simp
        · have hbase := p_61 (β := α / 2) (by linarith) (by linarith)
          have hsc := (hbase.comp_mul_left' (inv_ne_zero (neg_ne_zero.mpr hξ0))).comp_sub_right (w
            0)
          refine (hsc.const_mul (|ξ| ^ (α / 2 - 1))).congr (eo fun v => ?_)
          dsimp only [Function.comp_apply]
          have h1 : |(-ξ)⁻¹ * (v - w 0) - 1| = |ξ|⁻¹ * |(w 0 - ξ) - v| := by
            have hrew : (-ξ)⁻¹ * (v - w 0) - 1 = (-ξ)⁻¹ * (v - (w 0 - ξ)) := by
              field_simp [hξ0]; ring
            rw [hrew, abs_mul, abs_inv, abs_neg, aSC]
          have h2 : |(-ξ)⁻¹ * (v - w 0)| = |ξ|⁻¹ * |w 0 - v| := by
            rw [abs_mul, abs_inv, abs_neg, aSC]
          rw [h1, h2, Real.mul_rpow (inv_nonneg.mpr (aNN ξ)) (aNN _),
            Real.mul_rpow (inv_nonneg.mpr (aNN ξ)) (aNN _), ← mul_sub, abs_mul,
            abs_of_nonneg (rpn (inv_nonneg.mpr (aNN ξ)) _),
            Real.inv_rpow (aNN ξ), ← mul_assoc,
            mul_inv_cancel₀ (rpp (abs_pos.mpr hξ0) _).ne', one_mul]
      exact h1.const_mul _
    have hdom_all : Integrable (fun v : ℝ => fB1 v + fB2 v + fM1 v + fM2 v) volume :=
      ((hfB1.add hfB2).add hfM1).add hfM2
    refine ((nea _).symm.trans_le (norm_integral_le_integral_norm _)).trans ?_
    have hle : ∫ v : ℝ, ‖(Ioo 0 t).indicator (fun s => |s - w 0| ^ (α / 2 - 1)) (v + ξ) *
            (Ioo 0 t).indicator (fun s => |s - w 1| ^ (α / 2 - 1)) v -
          (Ioo 0 t).indicator (fun s => |s - w 0| ^ (α / 2 - 1)) v *
            (Ioo 0 t).indicator (fun s => |s - w 1| ^ (α / 2 - 1)) v‖ ≤
        ∫ v : ℝ, (fB1 v + fB2 v + fM1 v + fM2 v) := by
      refine iMA (hpsiξ_int.sub hpsi0_int).norm hdom_all (eo fun v => ?_)
      dsimp only
      have hnnB1 : 0 ≤ fB1 v := inn (fun _ _ => by positivity) _
      have hnnB2 : 0 ≤ fB2 v := inn (fun _ _ => by positivity) _
      have hnnM1 : 0 ≤ fM1 v := mNN (by positivity) (inn (fun _ _ => by positivity) _)
      have hnnM2 : 0 ≤ fM2 v := by positivity
      by_cases hv : v ∈ Ioo 0 t
      · rw [iom hv, ← sub_mul, nea, abs_mul,
          abs_of_nonneg (rpn (aNN _) _)]
        by_cases hvξ : v + ξ ∈ Ioo 0 t
        · rw [iom hvξ, iom hv]
          by_cases hfar : δ / 3 ≤ |v - w 0|
          · have hfar2 : r ≤ |v + ξ - w 0| := by
              have := abs_sub (v + ξ - w 0) ξ
              rw [show v + ξ - w 0 - ξ = v - w 0 by ring] at this
              dsimp only [r]; linarith
            have hfar2' : r ≤ |v - w 0| := by dsimp only [r]; linarith
            have hsub := p_59 (p := α / 2 - 1) (r := r)
              (a := v + ξ - w 0) (b := v - w 0) (by linarith) hr hfar2 hfar2'
            rw [show (v + ξ - w 0) - (v - w 0) = ξ by ring,
              show α / 2 - 1 - 1 = α / 2 - 2 by ring] at hsub
            have hle1 : abs (|v +
              ξ - w 0| ^ (α / 2 - 1) - |v - w 0| ^ (α / 2 - 1)) * |v - w 1| ^ (α / 2 - 1) ≤
                fM1 v := by
              dsimp only [fM1]; rw [iom hv]
              exact mlmr hsub (by positivity)
            linarith
          · push Not at hfar
            have hfar1 : 2 * δ / 3 ≤ |v - w 1| := by
              have htri : |w 0 - w 1| ≤ |v - w 0| + |v - w 1| := by
                have : w 0 - w 1 = -(v - w 0) + (v - w 1) := by ring
                rw [this]; exact (abs_add_le _ _).trans_eq (by rw [abs_neg])
              linarith
            have hp1 : |v - w 1| ^ (α / 2 - 1) ≤ (2 * δ / 3) ^ (α / 2 - 1) :=
              rpl (by positivity) hfar1 (by linarith)
            have heq1 : |v + ξ - w 0| = |(w 0 - ξ) - v| := by
              rw [← abs_neg ((w 0 - ξ) - v)]; congr 1; ring
            have heq2 : |v - w 0| = |w 0 - v| := aSC v (w 0)
            have hle2 : abs (|v +
              ξ - w 0| ^ (α / 2 - 1) - |v - w 0| ^ (α / 2 - 1)) * |v - w 1| ^ (α / 2 - 1) ≤
                fM2 v := by
              dsimp only [fM2]; rw [heq1, heq2, mul_comm]
              exact mlmr hp1 (aNN _)
            linarith
        · rw [ion hvξ, iom hv, zero_sub, abs_neg,
            abs_of_nonneg (rpn (aNN _) _)]
          have hmem : v ∈ Icc 0 |ξ| ∨ v ∈ Icc (t - |ξ|) t := by
            rw [mem_Ioo] at hv hvξ
            by_cases hle0 : v + ξ ≤ 0
            · left; exact ⟨hv.1.le, by linarith [neg_le_abs ξ]⟩
            · right; push Not at hle0
              have hge : t ≤ v + ξ := by by_contra hlt; push Not at hlt; exact hvξ ⟨hle0, hlt⟩
              exact ⟨by linarith [le_abs_self ξ], hv.2.le⟩
          rcases hmem with hm1 | hm2
          · have h0d : δ / 2 ≤ |v - w 0| := by
              have := abs_sub (v - w 0) v; simp only [sub_sub_cancel_left, abs_neg] at this
              rw [abs_of_nonneg hm1.1] at this; linarith [hm1.2]
            have h1d : δ / 2 ≤ |v - w 1| := by
              have := abs_sub (v - w 1) v; simp only [sub_sub_cancel_left, abs_neg] at this
              rw [abs_of_nonneg hm1.1] at this; linarith [hm1.2]
            have hp0 : |v - w 0| ^ (α / 2 - 1) ≤ (δ / 2) ^ (α / 2 - 1) :=
              rpl (by positivity) h0d (by linarith)
            have hp1 : |v - w 1| ^ (α / 2 - 1) ≤ (δ / 2) ^ (α / 2 - 1) :=
              rpl (by positivity) h1d (by linarith)
            have hleB : |v - w 0| ^ (α / 2 - 1) * |v - w 1| ^ (α / 2 - 1) ≤ fB1 v := by
              dsimp only [fB1]; rw [iom hm1]
              exact mul_le_mul hp0 hp1 (by positivity) (by positivity)
            linarith
          · have h0d : δ / 2 ≤ |v - w 0| := by
              have := abs_sub (w 0 - v) (t - v)
              rw [show (w 0 - v) - (t - v) = w 0 - t by ring, aSC (w 0) v] at this
              have hvt : |t - v| = t - v := abs_of_nonneg (by linarith [hm2.2])
              rw [hvt] at this; linarith [hm2.1]
            have h1d : δ / 2 ≤ |v - w 1| := by
              have := abs_sub (w 1 - v) (t - v)
              rw [show (w 1 - v) - (t - v) = w 1 - t by ring, aSC (w 1) v] at this
              have hvt : |t - v| = t - v := abs_of_nonneg (by linarith [hm2.2])
              rw [hvt] at this; linarith [hm2.1]
            have hp0 : |v - w 0| ^ (α / 2 - 1) ≤ (δ / 2) ^ (α / 2 - 1) :=
              rpl (by positivity) h0d (by linarith)
            have hp1 : |v - w 1| ^ (α / 2 - 1) ≤ (δ / 2) ^ (α / 2 - 1) :=
              rpl (by positivity) h1d (by linarith)
            have hleB : |v - w 0| ^ (α / 2 - 1) * |v - w 1| ^ (α / 2 - 1) ≤ fB2 v := by
              dsimp only [fB2]; rw [iom hm2]
              exact mul_le_mul hp0 hp1 (by positivity) (by positivity)
            linarith
      · rw [ion hv, mZ, mZ, sub_self, nZ]
        linarith
    refine hle.trans ?_
    have h12 : Integrable (fun v : ℝ => fB1 v + fB2 v) volume := hfB1.add hfB2
    have h123 : Integrable (fun v : ℝ => fB1 v + fB2 v + fM1 v) volume := h12.add hfM1
    rw [integral_add h123 hfM2, integral_add h12 hfM1, integral_add hfB1 hfB2]
    have hvB1 : ∫ v : ℝ, fB1 v = |ξ| * ((δ / 2) ^ (α / 2 - 1) * (δ / 2) ^ (α / 2 - 1)) := by
      dsimp only [fB1]
      rw [iInd mIcc, setIntegral_const, smul_eq_mul, Measure.real_def,
        volume_Icc, sub_zero, eTR (aNN ξ)]
    have hvB2 : ∫ v : ℝ, fB2 v = |ξ| * ((δ / 2) ^ (α / 2 - 1) * (δ / 2) ^ (α / 2 - 1)) := by
      dsimp only [fB2]
      rw [iInd mIcc, setIntegral_const, smul_eq_mul, Measure.real_def,
        volume_Icc, show t - (t - |ξ|) = |ξ| by ring, eTR (aNN ξ)]
    have hvM1 : ∫ v : ℝ, fM1 v ≤ (|α / 2 - 1| * r ^ (α / 2 - 2) * Iα) * |ξ| := by
      dsimp only [fM1]
      rw [icm, iInd mIoo]
      calc |α / 2 - 1| * r ^ (α / 2 - 2) * |ξ| * ∫ v in Ioo 0 t, |v - w 1| ^ (α / 2 - 1)
          ≤ |α / 2 - 1| * r ^ (α / 2 - 2) * |ξ| * Iα := by gcongr; exact hI1.2
        _ = (|α / 2 - 1| * r ^ (α / 2 - 2) * Iα) * |ξ| := by ring
    have hvM2 : ∫ v : ℝ, fM2 v = A2 * |ξ| ^ (α / 2) := by
      dsimp only [fM2, A2, Cshift]
      rw [icm, p_62 (β := α / 2) (by linarith) (by linarith)
        (w 0) (w 0 - ξ), show w 0 - ξ - w 0 = -ξ by ring, abs_neg, mul_assoc]
    rw [hvB1, hvB2, hvM2]
    dsimp only [A1]; linarith
  exact hnear
lemma p_104 {t α β : ℝ} (ht : 0 < t) (hα0 : 0 < α) (hα1 : α < 1)
    (_hβ1 : -1 / 2 < β) (hβ0 : β < 0) (hαβ : 1 / 2 < α + β)
    {K : Set E2} (hK : IsCompact K) (hKsub : K ⊆ p_57 t) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ w ∈ K,
      Integrable (fun ξ : ℝ => |ξ| ^ (β - 1) * |psiKernel t α (w 0) (w 1) ξ -
        psiKernel t α (w 0) (w 1) 0|) volume ∧
      ∫ ξ : ℝ, |ξ| ^ (β - 1) * |psiKernel t α (w 0) (w 1) ξ - psiKernel t α (w 0) (w 1) 0| ≤ C := by
  obtain ⟨δ, hδ, hsep⟩ := p_58 hK hKsub
  obtain ⟨RK, hRK, hRKbd⟩ := p_95 hK
  set r := δ / 6
  have hr : 0 < r := by positivity
  set Iα : ℝ := ∫ y in Icc (-(t + RK)) (t + RK), |y| ^ (α / 2 - 1)
  have hIα_nn : 0 ≤ Iα := sINN mIcc (fun _ _ => by positivity)
  set Cshift : ℝ := ∫ y : ℝ, abs (|y - 1| ^ (α / 2 - 1) - |y| ^ (α / 2 - 1))
  have hCshift_nn : 0 ≤ Cshift := iNN (fun _ => aNN _)
  set A1 : ℝ := 2 * (δ / 2) ^ (α / 2 - 1) * (δ / 2) ^ (α / 2 - 1) +
    |α / 2 - 1| * r ^ (α / 2 - 2) * Iα
  set A2 : ℝ := (2 * δ / 3) ^ (α / 2 - 1) * Cshift
  set C0 : ℝ := 2 * (δ / 2) ^ (α / 2 - 1) * Iα
  set J1 : ℝ := ∫ ξ in Icc (-r) r, |ξ| ^ β
  set J2 : ℝ := ∫ ξ in Icc (-r) r, |ξ| ^ (α / 2 + β - 1)
  set J3 : ℝ := ∫ ξ in (Icc (-r) r)ᶜ, |ξ| ^ (β - 1)
  have hJ1_int : IntegrableOn (fun ξ : ℝ => |ξ| ^ β) (Icc (-r) r) volume :=
    p_10 (by linarith) hr.le
  have hJ2_int : IntegrableOn (fun ξ : ℝ => |ξ| ^ (α / 2 + β - 1)) (Icc (-r) r) volume :=
    p_10 (by linarith) hr.le
  have hJ3_int : IntegrableOn (fun ξ : ℝ => |ξ| ^ (β - 1)) (Icc (-r) r)ᶜ volume :=
    p_97 (by linarith) hr
  set C : ℝ := A1 * J1 + A2 * J2 + r ^ (β - 1) * Iα ^ 2 + C0 * J3
  refine ⟨C, by
    have hJ1_nn : 0 ≤ J1 := sINN mIcc (fun _ _ => by positivity)
    have hJ2_nn : 0 ≤ J2 := sINN mIcc (fun _ _ => by positivity)
    have hJ3_nn : 0 ≤ J3 := sINN mIcc.compl (fun _ _ => by positivity)
    positivity, fun w hw => ?_⟩
  obtain ⟨hsep01, hsep0, hsep0t, hsep1, hsep1t⟩ := hsep w hw
  have hRKw := hRKbd w hw
  obtain ⟨hpsi0_int, hpsi0_le, hpsi_int, hpsi_total⟩ :=
    p_102 ht hα0 hα1 hRK hδ hsep01 hRKw
  have hnear := p_103 ht hα0 hα1 hRK hδ hsep01 hsep0 hsep0t hsep1 hsep1t hRKw hpsi0_int
  have hm_ξ : AESM (fun ξ : ℝ =>
      |ξ| ^ (β - 1) * |psiKernel t α (w 0) (w 1) ξ - psiKernel t α (w 0) (w 1) 0|) volume :=
    (Measurable.aestronglyMeasurable (by measurability)).mul
      (hpsi_int.aestronglyMeasurable.sub aestronglyMeasurable_const).norm
  have h1_int : IntegrableOn (fun ξ : ℝ =>
      |ξ| ^ (β - 1) * |psiKernel t α (w 0) (w 1) ξ - psiKernel t α (w 0) (w 1) 0|)
      (Icc (-r) r) volume := by
    have hdom := (hJ1_int.const_mul A1).add (hJ2_int.const_mul A2)
    refine hdom.mono' hm_ξ.restrict ?_
    filter_upwards [ae_restrict_mem mIcc] with ξ hξ
    rw [nON (by positivity)]
    by_cases hξ0 : ξ = 0
    · subst hξ0; simp; positivity
    · have hp1 : |ξ| ^ (β - 1) * |ξ| = |ξ| ^ β := by
        calc |ξ| ^ (β - 1) * |ξ| = |ξ| ^ (β - 1) * |ξ| ^ (1 : ℝ) := by rw [rpow_one]
          _ = |ξ| ^ ((β - 1) + 1) := (rpa (abs_pos.mpr hξ0) _ _).symm
          _ = |ξ| ^ β := by congr 1; ring
      have hp2 : |ξ| ^ (β - 1) * |ξ| ^ (α / 2) = |ξ| ^ (α / 2 + β - 1) := by
        rw [← rpa (abs_pos.mpr hξ0)]; congr 1; ring
      calc |ξ| ^ (β - 1) * |psiKernel t α (w 0) (w 1) ξ - psiKernel t α (w 0) (w 1) 0|
          ≤ |ξ| ^ (β - 1) * (A1 * |ξ| + A2 * |ξ| ^ (α / 2)) :=
            mlml (hnear ξ hξ) (by positivity)
        _ = A1 * (|ξ| ^ (β - 1) * |ξ|) + A2 * (|ξ| ^ (β - 1) * |ξ| ^ (α / 2)) := by ring
        _ = A1 * |ξ| ^ β + A2 * |ξ| ^ (α / 2 + β - 1) := by rw [hp1, hp2]
  have h2_int : IntegrableOn (fun ξ : ℝ =>
      |ξ| ^ (β - 1) * |psiKernel t α (w 0) (w 1) ξ - psiKernel t α (w 0) (w 1) 0|)
      (Icc (-r) r)ᶜ volume := by
    have hdom := (hpsi_int.integrableOn.const_mul (r ^ (β - 1))).add (hJ3_int.const_mul C0)
    refine hdom.mono' hm_ξ.restrict ?_
    filter_upwards [ae_restrict_mem mIcc.compl] with ξ hξ
    rw [nON (by positivity)]
    have hr_le : r ≤ |ξ| := by
      rw [Set.mem_compl_iff, mem_Icc] at hξ
      by_contra hlt; push Not at hlt; exact hξ (abs_le.mp hlt.le)
    have hpow_le : |ξ| ^ (β - 1) ≤ r ^ (β - 1) :=
      rpl hr hr_le (by linarith)
    have hpsi_nn : 0 ≤ psiKernel t α (w 0) (w 1) ξ :=
      iNN (fun v => mNN (inn (fun _ _ => by positivity) _)
        (inn (fun _ _ => by positivity) _))
    have hsub : |psiKernel t α (w 0) (w 1) ξ - psiKernel t α (w 0) (w 1) 0| ≤
        psiKernel t α (w 0) (w 1) ξ + C0 := by
      calc |psiKernel t α (w 0) (w 1) ξ - psiKernel t α (w 0) (w 1) 0|
          ≤ |psiKernel t α (w 0) (w 1) ξ| + |psiKernel t α (w 0) (w 1) 0| := abs_sub _ _
        _ = psiKernel t α (w 0) (w 1) ξ + |psiKernel t α (w 0) (w 1) 0| := by
          rw [abs_of_nonneg hpsi_nn]
        _ ≤ psiKernel t α (w 0) (w 1) ξ + C0 := by linarith
    calc |ξ| ^ (β - 1) * |psiKernel t α (w 0) (w 1) ξ - psiKernel t α (w 0) (w 1) 0|
        ≤ |ξ| ^ (β - 1) * (psiKernel t α (w 0) (w 1) ξ + C0) :=
          mlml hsub (by positivity)
      _ = |ξ| ^ (β - 1) * psiKernel t α (w 0) (w 1) ξ + C0 * |ξ| ^ (β - 1) := by ring
      _ ≤ r ^ (β - 1) * psiKernel t α (w 0) (w 1) ξ + C0 * |ξ| ^ (β - 1) := by
          gcongr
  have hint_all : Integrable (fun ξ : ℝ =>
      |ξ| ^ (β - 1) * |psiKernel t α (w 0) (w 1) ξ - psiKernel t α (w 0) (w 1) 0|) volume := by
    rw [← integrableOn_univ, ← Set.union_compl_self (Icc (-r) r)]
    exact h1_int.union h2_int
  refine ⟨hint_all, ?_⟩
  rw [← integral_add_compl mIcc hint_all]
  have hle1 : ∫ ξ in Icc (-r) r,
        |ξ| ^ (β - 1) * |psiKernel t α (w 0) (w 1) ξ - psiKernel t α (w 0) (w 1) 0| ≤
      A1 * J1 + A2 * J2 := by
    have hdom := (hJ1_int.const_mul A1).add (hJ2_int.const_mul A2)
    calc ∫ ξ in Icc (-r) r,
          |ξ| ^ (β - 1) * |psiKernel t α (w 0) (w 1) ξ - psiKernel t α (w 0) (w 1) 0|
        ≤ ∫ ξ in Icc (-r) r, (A1 * |ξ| ^ β + A2 * |ξ| ^ (α / 2 + β - 1)) := by
          refine setIntegral_mono_ae_restrict h1_int hdom ?_
          filter_upwards [ae_restrict_mem mIcc] with ξ hξ
          by_cases hξ0 : ξ = 0
          · subst hξ0; simp; positivity
          · have hp1 : |ξ| ^ (β - 1) * |ξ| = |ξ| ^ β := by
              calc |ξ| ^ (β - 1) * |ξ| = |ξ| ^ (β - 1) * |ξ| ^ (1 : ℝ) := by rw [rpow_one]
                _ = |ξ| ^ ((β - 1) + 1) := (rpa (abs_pos.mpr hξ0) _ _).symm
                _ = |ξ| ^ β := by congr 1; ring
            have hp2 : |ξ| ^ (β - 1) * |ξ| ^ (α / 2) = |ξ| ^ (α / 2 + β - 1) := by
              rw [← rpa (abs_pos.mpr hξ0)]; congr 1; ring
            calc |ξ| ^ (β - 1) * |psiKernel t α (w 0) (w 1) ξ - psiKernel t α (w 0) (w 1) 0|
                ≤ |ξ| ^ (β - 1) * (A1 * |ξ| + A2 * |ξ| ^ (α / 2)) :=
                  mlml (hnear ξ hξ) (by positivity)
              _ = A1 * (|ξ| ^ (β - 1) * |ξ|) + A2 * (|ξ| ^ (β - 1) * |ξ| ^ (α / 2)) := by ring
              _ = A1 * |ξ| ^ β + A2 * |ξ| ^ (α / 2 + β - 1) := by rw [hp1, hp2]
      _ = A1 * J1 + A2 * J2 := by
          rw [integral_add (hJ1_int.const_mul A1) (hJ2_int.const_mul A2),
            icm, icm]
  have hle2 : ∫ ξ in (Icc (-r) r)ᶜ,
        |ξ| ^ (β - 1) * |psiKernel t α (w 0) (w 1) ξ - psiKernel t α (w 0) (w 1) 0| ≤
      r ^ (β - 1) * Iα ^ 2 + C0 * J3 := by
    have hdom := (hpsi_int.integrableOn.const_mul (r ^ (β - 1))).add (hJ3_int.const_mul C0)
    calc ∫ ξ in (Icc (-r) r)ᶜ,
          |ξ| ^ (β - 1) * |psiKernel t α (w 0) (w 1) ξ - psiKernel t α (w 0) (w 1) 0|
        ≤ ∫ ξ in (Icc (-r) r)ᶜ,
          (r ^ (β - 1) * psiKernel t α (w 0) (w 1) ξ + C0 * |ξ| ^ (β - 1)) := by
          refine setIntegral_mono_ae_restrict h2_int hdom ?_
          filter_upwards [ae_restrict_mem mIcc.compl] with ξ hξ
          have hr_le : r ≤ |ξ| := by
            rw [Set.mem_compl_iff, mem_Icc] at hξ
            by_contra hlt; push Not at hlt; exact hξ (abs_le.mp hlt.le)
          have hpow_le : |ξ| ^ (β - 1) ≤ r ^ (β - 1) :=
            rpl hr hr_le (by linarith)
          have hpsi_nn : 0 ≤ psiKernel t α (w 0) (w 1) ξ :=
            iNN (fun v => mNN (inn (fun _ _ => by positivity) _)
              (inn (fun _ _ => by positivity) _))
          have hsub : |psiKernel t α (w 0) (w 1) ξ - psiKernel t α (w 0) (w 1) 0| ≤
              psiKernel t α (w 0) (w 1) ξ + C0 := by
            calc |psiKernel t α (w 0) (w 1) ξ - psiKernel t α (w 0) (w 1) 0|
                ≤ |psiKernel t α (w 0) (w 1) ξ| + |psiKernel t α (w 0) (w 1) 0| := abs_sub _ _
              _ = psiKernel t α (w 0) (w 1) ξ + |psiKernel t α (w 0) (w 1) 0| := by
                rw [abs_of_nonneg hpsi_nn]
              _ ≤ psiKernel t α (w 0) (w 1) ξ + C0 := by linarith
          calc |ξ| ^ (β - 1) * |psiKernel t α (w 0) (w 1) ξ - psiKernel t α (w 0) (w 1) 0|
              ≤ |ξ| ^ (β - 1) * (psiKernel t α (w 0) (w 1) ξ + C0) :=
                mlml hsub (by positivity)
            _ = |ξ| ^ (β - 1) * psiKernel t α (w 0) (w 1) ξ + C0 * |ξ| ^ (β - 1) := by ring
            _ ≤ r ^ (β - 1) * psiKernel t α (w 0) (w 1) ξ + C0 * |ξ| ^ (β - 1) := by gcongr
      _ = r ^ (β - 1) * (∫ ξ in (Icc (-r) r)ᶜ, psiKernel t α (w 0) (w 1) ξ) + C0 * J3 := by
          rw [integral_add (hpsi_int.integrableOn.const_mul _) (hJ3_int.const_mul _),
            icm, icm]
      _ ≤ r ^ (β - 1) * (∫ ξ : ℝ, psiKernel t α (w 0) (w 1) ξ) + C0 * J3 := by
          have hle_psi : ∫ ξ in (Icc (-r) r)ᶜ, psiKernel t α (w 0) (w 1) ξ ≤
              ∫ ξ : ℝ, psiKernel t α (w 0) (w 1) ξ :=
            setIntegral_le_integral hpsi_int (eo fun ξ =>
              iNN (fun v => mNN (inn (fun _ _ => by positivity) _)
                (inn (fun _ _ => by positivity) _)))
          have := mlml hle_psi (rpn hr.le (β - 1))
          linarith
      _ ≤ r ^ (β - 1) * Iα ^ 2 + C0 * J3 := by gcongr
  dsimp only [C]; linarith
noncomputable def p_105 (t β w0 w1 u v : ℝ) : ℝ :=
  boxRiesz t β u v - boxRiesz t β w0 v - boxRiesz t β u w1 + boxRiesz t β w0 w1
lemma p_106 {t δ w u : ℝ} (hδ : 0 < δ) (h0 : δ ≤ |w|) (ht : δ ≤ |w - t|)
    (hu : |u - w| ≤ δ / 3) : u ∈ Ioo 0 t ↔ w ∈ Ioo 0 t := by
  have hu' := abs_le.mp hu
  constructor
  · intro ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · by_contra hle; push Not at hle
      rw [abs_of_nonpos hle] at h0; linarith
    · by_contra hge; push Not at hge
      have : 0 ≤ w - t := by linarith
      rw [abs_of_nonneg this] at ht; linarith
  · intro ⟨h1, h2⟩
    rw [abs_of_pos h1] at h0
    have hwt : w - t < 0 := by linarith
    rw [abs_of_neg hwt] at ht
    exact ⟨by linarith, by linarith⟩
lemma p_107 (t β : ℝ) : Measurable (fun p : ℝ × ℝ => boxRiesz t β p.1 p.2) := by
  have h : (fun p : ℝ × ℝ => boxRiesz t β p.1 p.2) =
      (Ioo 0 t ×ˢ Ioo 0 t).indicator (fun p : ℝ × ℝ => |p.1 - p.2| ^ (β - 1)) := by
    ext ⟨u, v⟩; simp only [boxRiesz, Set.indicator, mem_prod]
  rw [h]
  exact (by measurability : Measurable (fun p : ℝ × ℝ => |p.1 - p.2| ^ (β - 1))).indicator
    (mIoo.prod mIoo)
lemma p_108 (t β u v : ℝ) : 0 ≤ boxRiesz t β u v := by
  dsimp only [boxRiesz]; split_ifs <;> positivity
lemma p_109 {t β : ℝ} (ht : 0 < t) (hβ0 : 0 < β) :
    Integrable (fun p : ℝ × ℝ => boxRiesz t β p.1 p.2) (volume.prod volume) := by
  set Iβ : ℝ := ∫ y in Icc (-(t + t)) (t + t), |y| ^ (β - 1)
  rw [iPI (p_107 t β).aestronglyMeasurable]
  refine ⟨eo fun u => ?_, ?_⟩
  · by_cases hu : u ∈ Ioo 0 t
    · have hIu := (p_96 (p := β - 1) (t := t) (R := t) (c := u)
        (by linarith) ht ht.le (by rw [abs_of_pos hu.1]; exact hu.2.le)).1
      refine (hIu.integrable_indicator mIoo).congr (eo fun v => ?_)
      dsimp only [boxRiesz]
      by_cases hv : v ∈ Ioo 0 t
      · rw [iom hv, if_pos ⟨hu, hv⟩, aSC]
      · rw [ion hv, if_neg (fun h => hv h.2)]
    · have hz : (fun v : ℝ => boxRiesz t β u v) = 0 := by
        ext v; dsimp only [boxRiesz]; rw [if_neg (fun h => hu h.1)]; rfl
      rw [hz]; exact integrable_zero _ _ _
  · have hdom : Integrable ((Ioo 0 t).indicator (fun _ => Iβ)) volume :=
      (iOC (by rw [volume_Ioo]; exact eLT.ne)).integrable_indicator
        mIoo
    refine hdom.mono' (p_107 t β).norm.aestronglyMeasurable.integral_prod_right'
      (eo fun u => ?_)
    rw [nON (iNN (fun _ => nNN _))]
    by_cases hu : u ∈ Ioo 0 t
    · rw [iom hu]
      have hIu := p_96 (p := β - 1) (t := t) (R := t) (c := u)
        (by linarith) ht ht.le (by rw [abs_of_pos hu.1]; exact hu.2.le)
      have heq : ∫ v : ℝ, ‖boxRiesz t β u v‖ = ∫ v in Ioo 0 t, |v - u| ^ (β - 1) := by
        rw [← iInd mIoo]
        refine ica (eo fun v => ?_)
        dsimp only [boxRiesz]
        by_cases hv : v ∈ Ioo 0 t
        · rw [if_pos ⟨hu, hv⟩, iom hv, nON (by positivity), aSC]
        · rw [if_neg (fun h => hv h.2), ion hv, nZ]
      rw [heq]; exact hIu.2
    · rw [ion hu]
      have hz : ∀ v : ℝ, ‖boxRiesz t β u v‖ = 0 := fun v => by
        dsimp only [boxRiesz]; rw [if_neg (fun h => hu h.1), nZ]
      simp only [hz, iZr, le_refl]
lemma p_110 {p δ c : ℝ} (hp : p < -1) (hδ : 0 < δ) :
    Integrable (fun u : ℝ =>
      (Icc (-δ) δ)ᶜ.indicator (fun y : ℝ => |y| ^ p) (u - c)) volume ∧
    ∫ u : ℝ, (Icc (-δ) δ)ᶜ.indicator (fun y : ℝ => |y| ^ p) (u - c) =
      ∫ y in (Icc (-δ) δ)ᶜ, |y| ^ p := by
  have h1 := (p_97 hp hδ).integrable_indicator mIcc.compl
  exact ⟨h1.comp_sub_right c, by rw [integral_sub_right_eq_self, iInd mIcc.compl]⟩
lemma p_111 {p δ c : ℝ} (hp : -1 < p) (hδ : 0 ≤ δ) :
    Integrable (fun u : ℝ =>
      (Icc (-δ) δ).indicator (fun y : ℝ => |y| ^ p) (u - c)) volume ∧
    ∫ u : ℝ, (Icc (-δ) δ).indicator (fun y : ℝ => |y| ^ p) (u - c) =
      ∫ y in Icc (-δ) δ, |y| ^ p := by
  have h1 := (p_10 hp hδ).integrable_indicator mIcc
  exact ⟨h1.comp_sub_right c, by rw [integral_sub_right_eq_self, iInd mIcc]⟩
lemma p_112 {t α β δ : ℝ} (_ht : 0 < t) (_hα1 : -1 / 2 < α) (hα0 : α < 0)
    (hβ0 : 0 < β) (hβ1 : β < 1) (hαβ : 1 / 2 < α + β) (hδ : 0 < δ)
    {w0 w1 : ℝ} (hsep01 : δ ≤ |w0 - w1|) (hsep0 : δ ≤ |w0|) (hsep0t : δ ≤ |w0 - t|) :
    let r := δ / 3
    let Cshift : ℝ := ∫ y : ℝ, abs (|y - 1| ^ (β - 1) - |y| ^ (β - 1))
    let K_mid : ℝ := ∫ y in Icc (-r) r, |y| ^ (α / 2 + β - 1)
    let K_in : ℝ := ∫ y in Icc (-r) r, |y| ^ (α / 2)
    let K_out : ℝ := ∫ y in (Icc (-r) r)ᶜ, |y| ^ (α / 2 - 1)
    IntegrableOn (fun p : ℝ × ℝ =>
        |p_105 t β w0 w1 p.1 p.2| * |p.1 - w0| ^ (α / 2 - 1) * |p.2 - w1| ^ (α / 2 - 1))
      ({p : ℝ × ℝ | |p.1 - w0| ≤ r ∧ r < |p.2 - w1|}) (volume.prod volume) ∧
    ∫ p in {p : ℝ × ℝ | |p.1 - w0| ≤ r ∧ r < |p.2 - w1|},
        |p_105 t β w0 w1 p.1 p.2| * |p.1 - w0| ^ (α / 2 - 1) * |p.2 - w1| ^ (α / 2 - 1)
        ∂(volume.prod volume) ≤
      r ^ (α / 2 - 1) * Cshift * K_mid + |β - 1| * r ^ (β - 2) * K_in * K_out := by
  intro r Cshift K_mid K_in K_out
  have hr : 0 < r := by positivity
  set S2 : Set (ℝ × ℝ) := {p : ℝ × ℝ | |p.1 - w0| ≤ r ∧ r < |p.2 - w1|}
  have hS2_meas : MeasurableSet S2 := by
    dsimp only [S2]; rw [ofPred_and]
    exact (measurableSet_le (mf.sub mc).abs mc).inter
      (measurableSet_lt mc (ms.sub mc).abs)
  have hA_int : Integrable (fun p : ℝ × ℝ =>
      r ^ (α / 2 - 1) *
        ((Icc (-r) r).indicator (fun y : ℝ => |y| ^ (α / 2 - 1)) (p.1 - w0) *
          abs (|p.1 - p.2| ^ (β - 1) - |w0 - p.2| ^ (β - 1)))) (volume.prod volume) := by
    have hm : AESM (fun p : ℝ × ℝ =>
        (Icc (-r) r).indicator (fun y : ℝ => |y| ^ (α / 2 - 1)) (p.1 - w0) *
          abs (|p.1 - p.2| ^ (β - 1) - |w0 - p.2| ^ (β - 1))) (volume.prod volume) := by
      have hm1 : Measurable (fun p : ℝ × ℝ =>
          (Icc (-r) r).indicator (fun y : ℝ => |y| ^ (α / 2 - 1)) (p.1 - w0)) :=
        ((by measurability : Measurable (fun y : ℝ => |y| ^ (α / 2 - 1))).indicator
          mIcc).comp (mf.sub mc)
      exact (hm1.mul ((((mf.sub ms).abs.pow_const _).sub
      ((mc.sub ms).abs.pow_const _)).abs)).aestronglyMeasurable
    refine (Integrable.const_mul ?_ _)
    rw [iPI hm]
    refine ⟨eo fun u => ?_, ?_⟩
    · have hv : Integrable (fun v : ℝ => abs (|u - v| ^ (β - 1) - |w0 - v| ^ (β - 1))) volume := by
        by_cases hu : u = w0
        · subst hu; simp
        · set d := u - w0
          have hd : d ≠ 0 := sub_ne_zero.mpr hu
          have hbase := (p_61 hβ0 hβ1).comp_mul_left' (inv_ne_zero hd)
          have hsh := hbase.comp_sub_right w0
          refine (hsh.const_mul (|d| ^ (β - 1))).congr (eo fun v => ?_)
          dsimp only [Function.comp_apply]
          have h1 : |d⁻¹ * (v - w0) - 1| = |d|⁻¹ * |u - v| := by
            have : d⁻¹ * (v - w0) - 1 = d⁻¹ * (v - u) := by
              have h1 : (1 : ℝ) = d⁻¹ * d := (inv_mul_cancel₀ hd).symm
              rw [h1, ← mul_sub]; dsimp only [d]; congr 1; ring
            rw [this, abs_mul, abs_inv, aSC v u]
          have h2 : |d⁻¹ * (v - w0)| = |d|⁻¹ * |w0 - v| := by
            rw [abs_mul, abs_inv, aSC v w0]
          rw [h1, h2, Real.mul_rpow (inv_nonneg.mpr (aNN d)) (aNN _),
            Real.mul_rpow (inv_nonneg.mpr (aNN d)) (aNN _), ← mul_sub, abs_mul,
            abs_of_nonneg (rpn (inv_nonneg.mpr (aNN d)) _),
            Real.inv_rpow (aNN d), ← mul_assoc,
            mul_inv_cancel₀ (rpp (abs_pos.mpr hd) _).ne', one_mul]
      exact hv.const_mul ((Icc (-r) r).indicator (fun y : ℝ => |y| ^ (α / 2 - 1)) (u - w0))
    · have hdom := (p_111 (p := α / 2 + β - 1) (δ := r) (c := w0)
        (by linarith) hr.le).1.const_mul Cshift
      refine hdom.congr ?_
      filter_upwards [p_64 w0] with u hu
      have hnn : ∀ v : ℝ, ‖(Icc (-r) r).indicator (fun y : ℝ => |y| ^ (α / 2 - 1)) (u - w0) *
          abs (|u - v| ^ (β - 1) - |w0 - v| ^ (β - 1))‖ =
          (Icc (-r) r).indicator (fun y : ℝ => |y| ^ (α / 2 - 1)) (u - w0) *
          abs (|u - v| ^ (β - 1) - |w0 - v| ^ (β - 1)) := fun v =>
        nON (mNN (inn (fun _ _ => by positivity) _) (aNN _))
      simp_rw [hnn, icm, p_62 hβ0 hβ1 w0 u]
      dsimp only [Cshift]
      by_cases hm : u - w0 ∈ Icc (-r) r
      · rw [iom hm, iom hm]
        have hpos : 0 < |u - w0| := abs_pos.mpr (sub_ne_zero.mpr hu)
        have hpow : |u - w0| ^ (α / 2 - 1) * |u - w0| ^ β = |u - w0| ^ (α / 2 + β - 1) := by
          rw [← rpa hpos]; congr 1; ring
        calc Cshift * |u - w0| ^ (α / 2 + β - 1)
            = Cshift * (|u - w0| ^ (α / 2 - 1) * |u - w0| ^ β) := by rw [hpow]
          _ = |u - w0| ^ (α / 2 - 1) * (Cshift * |u - w0| ^ β) := by ring
      · rw [ion hm, ion hm, mZ, zM]
  have hB1 := p_111 (p := α / 2) (δ := r) (c := w0) (by linarith) hr.le
  have hB2 := p_110 (p := α / 2 - 1) (δ := r) (c := w1) (by linarith) hr
  have hB_int : Integrable (fun p : ℝ × ℝ =>
      (|β - 1| * r ^ (β - 2)) *
        ((Icc (-r) r).indicator (fun y : ℝ => |y| ^ (α / 2)) (p.1 - w0) *
         (Icc (-r) r)ᶜ.indicator (fun y : ℝ => |y| ^ (α / 2 - 1)) (p.2 - w1)))
      (volume.prod volume) := (hB1.1.mul_prod hB2.1).const_mul _
  have hpt : ∀ p : ℝ × ℝ, p ∈ S2 → p.1 ≠ w0 →
      |p_105 t β w0 w1 p.1 p.2| * |p.1 - w0| ^ (α / 2 - 1) * |p.2 - w1| ^ (α / 2 - 1) ≤
      r ^ (α / 2 - 1) *
        ((Icc (-r) r).indicator (fun y : ℝ => |y| ^ (α / 2 - 1)) (p.1 - w0) *
          abs (|p.1 - p.2| ^ (β - 1) - |w0 - p.2| ^ (β - 1))) +
      (|β - 1| * r ^ (β - 2)) *
        ((Icc (-r) r).indicator (fun y : ℝ => |y| ^ (α / 2)) (p.1 - w0) *
         (Icc (-r) r)ᶜ.indicator (fun y : ℝ => |y| ^ (α / 2 - 1)) (p.2 - w1)) := by
    intro ⟨u, v⟩ ⟨hu, hv⟩ hune
    dsimp only at hu hv hune ⊢
    have hmem_u : u - w0 ∈ Icc (-r) r := abs_le.mp hu
    have hmem_v : v - w1 ∈ (Icc (-r) r)ᶜ := fun h => not_le.mpr hv (abs_le.mpr h)
    rw [iom hmem_u, iom hmem_u, iom hmem_v]
    have hiff : u ∈ Ioo 0 t ↔ w0 ∈ Ioo 0 t := p_106 hδ hsep0 hsep0t hu
    have hpair1 : |boxRiesz t β u v - boxRiesz t β w0 v| ≤
        abs (|u - v| ^ (β - 1) - |w0 - v| ^ (β - 1)) := by
      dsimp only [boxRiesz]
      by_cases hw0 : w0 ∈ Ioo 0 t
      · by_cases hv0 : v ∈ Ioo 0 t
        · rw [if_pos ⟨hiff.mpr hw0, hv0⟩, if_pos ⟨hw0, hv0⟩]
        · rw [if_neg (fun h => hv0 h.2), if_neg (fun h => hv0 h.2), sub_self, abs_zero]; exact aNN _
      · rw [if_neg (fun h => hw0 (hiff.mp h.1)), if_neg (fun h => hw0 h.1), sub_self, abs_zero]
        exact aNN _
    have hpair2 : |boxRiesz t β u w1 - boxRiesz t β w0 w1| ≤
        |β - 1| * r ^ (β - 2) * |u - w0| := by
      dsimp only [boxRiesz]
      by_cases hw0 : w0 ∈ Ioo 0 t
      · by_cases hw1 : w1 ∈ Ioo 0 t
        · rw [if_pos ⟨hiff.mpr hw0, hw1⟩, if_pos ⟨hw0, hw1⟩]
          have huw1 : r ≤ |u - w1| := by
            have := abs_sub (u - w1) (u - w0)
            rw [show (u - w1) - (u - w0) = w0 - w1 by ring] at this
            dsimp only [r] at hu ⊢; linarith
          have hw01 : r ≤ |w0 - w1| := by dsimp only [r]; linarith
          have hsub := p_59 (p := β - 1) (r := r) (a := u - w1) (b := w0 - w1)
            (by linarith) hr huw1 hw01
          rwa [show (u - w1) - (w0 - w1) = u - w0 by ring, show β - 1 - 1 = β - 2 by ring] at hsub
        · rw [if_neg (fun h => hw1 h.2), if_neg (fun h => hw1 h.2), sub_self, abs_zero]; positivity
      · rw [if_neg (fun h => hw0 (hiff.mp h.1)), if_neg (fun h => hw0 h.1), sub_self, abs_zero]
        positivity
    have hD : |p_105 t β w0 w1 u v| ≤
        abs (|u - v| ^ (β - 1) - |w0 - v| ^ (β - 1)) + |β - 1| * r ^ (β - 2) * |u - w0| := by
      have hrew : p_105 t β w0 w1 u v =
          (boxRiesz t β u v - boxRiesz t β w0 v) - (boxRiesz t β u w1 - boxRiesz t β w0 w1) := by
        dsimp only [p_105]; ring
      rw [hrew]
      exact (abs_sub _ _).trans (add_le_add hpair1 hpair2)
    have hvpow : |v - w1| ^ (α / 2 - 1) ≤ r ^ (α / 2 - 1) :=
      rpl hr hv.le (by linarith)
    have hupow : |u - w0| * |u - w0| ^ (α / 2 - 1) = |u - w0| ^ (α / 2) := by
      have hpos : 0 < |u - w0| := abs_pos.mpr (sub_ne_zero.mpr hune)
      calc |u - w0| * |u - w0| ^ (α / 2 - 1)
          = |u - w0| ^ (1 : ℝ) * |u - w0| ^ (α / 2 - 1) := by rw [rpow_one]
        _ = |u - w0| ^ (1 + (α / 2 - 1)) := (rpa hpos _ _).symm
        _ = |u - w0| ^ (α / 2) := by congr 1; ring
    calc |p_105 t β w0 w1 u v| * |u - w0| ^ (α / 2 - 1) * |v - w1| ^ (α / 2 - 1)
        ≤ (abs (|u - v| ^ (β - 1) - |w0 - v| ^ (β - 1)) + |β - 1| * r ^ (β - 2) * |u - w0|) *
            |u - w0| ^ (α / 2 - 1) * |v - w1| ^ (α / 2 - 1) := by gcongr
      _ = |v - w1| ^ (α / 2 - 1) * (|u - w0| ^ (α / 2 - 1) *
        abs (|u - v| ^ (β - 1) - |w0 - v| ^ (β - 1))) +
          (|β - 1| * r ^ (β - 2)) *
            ((|u - w0| * |u - w0| ^ (α / 2 - 1)) * |v - w1| ^ (α / 2 - 1)) := by ring
      _ ≤ r ^ (α / 2 - 1) * (|u - w0| ^ (α / 2 - 1) *
        abs (|u - v| ^ (β - 1) - |w0 - v| ^ (β - 1))) +
          (|β - 1| * r ^ (β - 2)) *
            ((|u - w0| * |u - w0| ^ (α / 2 - 1)) * |v - w1| ^ (α / 2 - 1)) := by gcongr
      _ = r ^ (α / 2 - 1) * (|u - w0| ^ (α / 2 - 1) *
        abs (|u - v| ^ (β - 1) - |w0 - v| ^ (β - 1))) +
          (|β - 1| * r ^ (β - 2)) * (|u - w0| ^ (α / 2) * |v - w1| ^ (α / 2 - 1)) := by rw [hupow]
  have hm_D : Measurable (fun p : ℝ × ℝ =>
      |p_105 t β w0 w1 p.1 p.2| * |p.1 - w0| ^ (α / 2 - 1) * |p.2 - w1| ^ (α / 2 - 1)) := by
    have hb1 := p_107 t β
    have hb2 : Measurable (fun p : ℝ × ℝ => boxRiesz t β w0 p.2) :=
      hb1.comp (mc.prodMk ms)
    have hb3 : Measurable (fun p : ℝ × ℝ => boxRiesz t β p.1 w1) :=
      hb1.comp (mf.prodMk mc)
    have hd : Measurable (fun p : ℝ × ℝ => p_105 t β w0 w1 p.1 p.2) :=
      (((hb1.sub hb2).sub hb3).add mc)
    exact ((hd.abs).mul ((mf.sub mc).abs.pow_const _)).mul
      ((ms.sub mc).abs.pow_const _)
  have hae_ne : ∀ᵐ p : ℝ × ℝ ∂(volume.prod volume), p.1 ≠ w0 :=
    Measure.quasiMeasurePreserving_fst.ae (p_64 w0)
  have hint_S2 : IntegrableOn (fun p : ℝ × ℝ =>
      |p_105 t β w0 w1 p.1 p.2| * |p.1 - w0| ^ (α / 2 - 1) * |p.2 - w1| ^ (α / 2 - 1))
      S2 (volume.prod volume) := by
    refine (hA_int.add hB_int).integrableOn.mono' hm_D.aestronglyMeasurable.restrict ?_
    filter_upwards [ae_restrict_mem hS2_meas, ae_restrict_of_ae hae_ne] with p hp hne
    rw [nON (by positivity)]
    exact hpt p hp hne
  refine ⟨hint_S2, ?_⟩
  have hle1 : ∫ p in S2, |p_105 t β w0 w1 p.1 p.2| * |p.1 - w0| ^ (α / 2 - 1) * |p.2 -
    w1| ^ (α / 2 - 1)
        ∂(volume.prod volume) ≤
      ∫ p : ℝ × ℝ, (r ^ (α / 2 - 1) *
        ((Icc (-r) r).indicator (fun y : ℝ => |y| ^ (α / 2 - 1)) (p.1 - w0) *
          abs (|p.1 - p.2| ^ (β - 1) - |w0 - p.2| ^ (β - 1))) +
        (|β - 1| * r ^ (β - 2)) *
        ((Icc (-r) r).indicator (fun y : ℝ => |y| ^ (α / 2)) (p.1 - w0) *
         (Icc (-r) r)ᶜ.indicator (fun y : ℝ => |y| ^ (α / 2 - 1)) (p.2 - w1)))
        ∂(volume.prod volume) := by
    calc ∫ p in S2, |p_105 t β w0 w1 p.1 p.2| * |p.1 - w0| ^ (α / 2 - 1) * |p.2 - w1| ^ (α / 2 - 1)
          ∂(volume.prod volume)
        ≤ ∫ p in S2, (r ^ (α / 2 - 1) *
            ((Icc (-r) r).indicator (fun y : ℝ => |y| ^ (α / 2 - 1)) (p.1 - w0) *
              abs (|p.1 - p.2| ^ (β - 1) - |w0 - p.2| ^ (β - 1))) +
            (|β - 1| * r ^ (β - 2)) *
            ((Icc (-r) r).indicator (fun y : ℝ => |y| ^ (α / 2)) (p.1 - w0) *
             (Icc (-r) r)ᶜ.indicator (fun y : ℝ => |y| ^ (α / 2 - 1)) (p.2 - w1)))
            ∂(volume.prod volume) := by
          refine setIntegral_mono_ae_restrict hint_S2 (hA_int.add hB_int).integrableOn ?_
          filter_upwards [ae_restrict_mem hS2_meas, ae_restrict_of_ae hae_ne] with p hp hne
          exact hpt p hp hne
      _ ≤ _ := setIntegral_le_integral (hA_int.add hB_int) (eo fun p =>
          add_nonneg (mNN (by positivity) (mNN (inn (fun _ _ => by positivity) _) (aNN _)))
            (mNN (by positivity) (mNN (inn (fun _ _ => by positivity) _)
              (inn (fun _ _ => by positivity) _))))
  refine hle1.trans_eq ?_
  rw [integral_add hA_int hB_int, icm, icm]
  have hvalA : ∫ p : ℝ × ℝ,
      (Icc (-r) r).indicator (fun y : ℝ => |y| ^ (α / 2 - 1)) (p.1 - w0) *
        abs (|p.1 - p.2| ^ (β - 1) - |w0 - p.2| ^ (β - 1)) ∂(volume.prod volume) =
      Cshift * K_mid := by
    have hA0 : Integrable (fun p : ℝ × ℝ =>
        (Icc (-r) r).indicator (fun y : ℝ => |y| ^ (α / 2 - 1)) (p.1 - w0) *
          abs (|p.1 - p.2| ^ (β - 1) - |w0 - p.2| ^ (β - 1))) (volume.prod volume) := by
      have hne : r ^ (α / 2 - 1) ≠ 0 := (rpp hr _).ne'
      exact (hA_int.const_mul (r ^ (α / 2 - 1))⁻¹).congr
        (eo fun p => by dsimp only; rw [inv_mul_cancel_left₀ hne])
    rw [integral_prod _ hA0]
    have hcongr : ∫ u : ℝ, ∫ v : ℝ,
        (Icc (-r) r).indicator (fun y : ℝ => |y| ^ (α / 2 - 1)) (u - w0) *
          abs (|u - v| ^ (β - 1) - |w0 - v| ^ (β - 1)) =
        ∫ u : ℝ, Cshift * (Icc (-r) r).indicator (fun y : ℝ => |y| ^ (α / 2 + β - 1)) (u - w0) := by
      refine ica ?_
      filter_upwards [p_64 w0] with u hu
      rw [icm, p_62 hβ0 hβ1 w0 u]
      dsimp only [Cshift]
      by_cases hm : u - w0 ∈ Icc (-r) r
      · rw [iom hm, iom hm]
        have hpos : 0 < |u - w0| := abs_pos.mpr (sub_ne_zero.mpr hu)
        have hpow : |u - w0| ^ (α / 2 - 1) * |u - w0| ^ β = |u - w0| ^ (α / 2 + β - 1) := by
          rw [← rpa hpos]; congr 1; ring
        calc |u - w0| ^ (α / 2 - 1) * (Cshift * |u - w0| ^ β)
            = Cshift * (|u - w0| ^ (α / 2 - 1) * |u - w0| ^ β) := by ring
          _ = Cshift * |u - w0| ^ (α / 2 + β - 1) := by rw [hpow]
      · rw [ion hm, ion hm, zM, mZ]
    rw [hcongr, icm, (p_111 (p := α / 2 + β - 1) (δ := r) (c := w0)
      (by linarith) hr.le).2]
  have hvalB : ∫ p : ℝ × ℝ,
      (Icc (-r) r).indicator (fun y : ℝ => |y| ^ (α / 2)) (p.1 - w0) *
        (Icc (-r) r)ᶜ.indicator (fun y : ℝ => |y| ^ (α / 2 - 1)) (p.2 - w1)
      ∂(volume.prod volume) = K_in * K_out := by
    rw [iPM (f := fun u : ℝ => (Icc (-r) r).indicator (fun y : ℝ => |y| ^ (α / 2)) (u - w0))
      (g := fun v : ℝ => (Icc (-r) r)ᶜ.indicator (fun y : ℝ => |y| ^ (α / 2 - 1)) (v - w1)),
      hB1.2, hB2.2]
  rw [hvalA, hvalB]; ring
lemma p_113 {t α β δ : ℝ} (_ht : 0 < t) (hα1 : -1 / 2 < α) (hα0 : α < 0)
    (_hβ0 : 0 < β) (hβ1 : β < 1) (hδ : 0 < δ) {w : E2}
    (hsep01 : δ ≤ |w 0 - w 1|) (hsep0 : δ ≤ |w 0|) (hsep0t : δ ≤ |w 0 - t|)
    (hsep1 : δ ≤ |w 1|) (hsep1t : δ ≤ |w 1 - t|) :
    let r := δ / 3
    let K_in : ℝ := ∫ y in Icc (-r) r, |y| ^ (α / 2)
    IntegrableOn (fun p : ℝ × ℝ =>
        |p_105 t β (w 0) (w 1) p.1 p.2| * |p.1 - w 0| ^ (α / 2 - 1) * |p.2 - w 1| ^ (α / 2 - 1))
      {p : ℝ × ℝ | |p.1 - w 0| ≤ r ∧ |p.2 - w 1| ≤ r} (volume.prod volume) ∧
    ∫ p in {p : ℝ × ℝ | |p.1 - w 0| ≤ r ∧ |p.2 - w 1| ≤ r},
        |p_105 t β (w 0) (w 1) p.1 p.2| * |p.1 - w 0| ^ (α / 2 - 1) * |p.2 - w 1| ^ (α / 2 - 1)
        ∂(volume.prod volume) ≤
      |(β - 1) * (β - 2)| * r ^ (β - 3) * K_in ^ 2 := by
  intro r K_in
  have hr : 0 < r := by positivity
  set C1 : ℝ := |(β - 1) * (β - 2)| * r ^ (β - 3) * K_in ^ 2
  set f : ℝ × ℝ → ℝ := fun p =>
    |p_105 t β (w 0) (w 1) p.1 p.2| * |p.1 - w 0| ^ (α / 2 - 1) * |p.2 - w 1| ^ (α / 2 - 1)
  have hm_f : Measurable f := by
    have hb1 := p_107 t β
    have hd : Measurable (fun p : ℝ × ℝ => p_105 t β (w 0) (w 1) p.1 p.2) :=
      (((hb1.sub (hb1.comp (mc.prodMk ms))).sub
        (hb1.comp (mf.prodMk mc))).add mc)
    exact ((hd.abs).mul ((mf.sub mc).abs.pow_const _)).mul
      ((ms.sub mc).abs.pow_const _)
  set S1 : Set (ℝ × ℝ) := {p : ℝ × ℝ | |p.1 - w 0| ≤ r ∧ |p.2 - w 1| ≤ r}
  have hS1m : MeasurableSet S1 := by
    dsimp only [S1]; rw [ofPred_and]
    exact (measurableSet_le (mf.sub mc).abs mc).inter
      (measurableSet_le (ms.sub mc).abs mc)
  have hBox1 : IntegrableOn f S1 (volume.prod volume) ∧ ∫ p in S1,
    f p ∂(volume.prod volume) ≤ C1 := by
    have h1a := p_111 (p := α / 2) (δ := r) (c := w 0) (by linarith) hr.le
    have h1b := p_111 (p := α / 2) (δ := r) (c := w 1) (by linarith) hr.le
    have hdom := (h1a.1.mul_prod h1b.1).const_mul (|(β - 1) * (β - 2)| * r ^ (β - 3))
    have hpt1 : ∀ p : ℝ × ℝ, p ∈ S1 → p.1 ≠ w 0 → p.2 ≠ w 1 →
        f p ≤ (|(β - 1) * (β - 2)| * r ^ (β - 3)) *
          ((Icc (-r) r).indicator (fun y : ℝ => |y| ^ (α / 2)) (p.1 - w 0) *
           (Icc (-r) r).indicator (fun y : ℝ => |y| ^ (α / 2)) (p.2 - w 1)) := by
      intro ⟨u, v⟩ ⟨hu, hv⟩ hune hvne
      dsimp only [f] at hu hv hune hvne ⊢
      have hmu : u - w 0 ∈ Icc (-r) r := abs_le.mp hu
      have hmv : v - w 1 ∈ Icc (-r) r := abs_le.mp hv
      rw [iom hmu, iom hmv]
      have hiff0 := p_106 hδ hsep0 hsep0t hu
      have hiff1 := p_106 hδ hsep1 hsep1t hv
      have hD1 : |p_105 t β (w 0) (w 1) u v| ≤
          |(β - 1) * (β - 2)| * r ^ (β - 3) * |u - w 0| * |v - w 1| := by
        dsimp only [p_105, boxRiesz]
        by_cases hw0 : w 0 ∈ Ioo 0 t
        · by_cases hw1 : w 1 ∈ Ioo 0 t
          · rw [if_pos ⟨hiff0.mpr hw0, hiff1.mpr hw1⟩, if_pos ⟨hw0, hiff1.mpr hw1⟩,
              if_pos ⟨hiff0.mpr hw0, hw1⟩, if_pos ⟨hw0, hw1⟩]
            have hsep_box : ∀ s ∈ uIcc (w 0) u, ∀ y ∈ uIcc (w 1) v, r ≤ |s - y| := by
              intro s hs y hy
              have hsu : |s - w 0| ≤ r := by
                rcases le_or_gt (w 0) u with hle | hgt
                · rw [Set.uIcc_of_le hle] at hs; rw [abs_le] at hu ⊢
                  exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
                · rw [Set.uIcc_of_ge hgt.le] at hs; rw [abs_le] at hu ⊢
                  exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
              have hyv : |y - w 1| ≤ r := by
                rcases le_or_gt (w 1) v with hle | hgt
                · rw [Set.uIcc_of_le hle] at hy; rw [abs_le] at hv ⊢
                  exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
                · rw [Set.uIcc_of_ge hgt.le] at hy; rw [abs_le] at hv ⊢
                  exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
              have htri : |w 0 - w 1| ≤ |s - w 0| + |s - y| + |y - w 1| := by
                have : w 0 - w 1 = -(s - w 0) + (s - y) + (y - w 1) := by ring
                rw [this]
                calc |-(s - w 0) + (s - y) + (y - w 1)|
                    ≤ |-(s - w 0) + (s - y)| + |y - w 1| := abs_add_le _ _
                  _ ≤ (|-(s - w 0)| + |s - y|) + |y - w 1| := by gcongr; exact abs_add_le _ _
                  _ = |s - w 0| + |s - y| + |y - w 1| := by rw [abs_neg]
              dsimp only [r] at hsu hyv ⊢; linarith
            have hm := p_60 (p := β - 1) (r := r) (by linarith) hr hsep_box
            rwa [show β - 1 - 1 = β - 2 by ring, show β - 1 - 2 = β - 3 by ring] at hm
          · rw [if_neg (fun h => hw1 (hiff1.mp h.2)), if_neg (fun h => hw1 (hiff1.mp h.2)),
              if_neg (fun h => hw1 h.2), if_neg (fun h => hw1 h.2)]; simp; positivity
        · rw [if_neg (fun h => hw0 (hiff0.mp h.1)), if_neg (fun h => hw0 h.1),
            if_neg (fun h => hw0 (hiff0.mp h.1)), if_neg (fun h => hw0 h.1)]; simp; positivity
      have hpu : |u - w 0| * |u - w 0| ^ (α / 2 - 1) = |u - w 0| ^ (α / 2) := by
        have hpos : 0 < |u - w 0| := abs_pos.mpr (sub_ne_zero.mpr hune)
        calc |u - w 0| * |u - w 0| ^ (α / 2 - 1) = |u - w 0| ^ (1 : ℝ) * |u - w 0| ^ (α / 2 -
            1) := by rw [rpow_one]
          _ = |u - w 0| ^ (1 + (α / 2 - 1)) := (rpa hpos _ _).symm
          _ = |u - w 0| ^ (α / 2) := by congr 1; ring
      have hpv : |v - w 1| * |v - w 1| ^ (α / 2 - 1) = |v - w 1| ^ (α / 2) := by
        have hpos : 0 < |v - w 1| := abs_pos.mpr (sub_ne_zero.mpr hvne)
        calc |v - w 1| * |v - w 1| ^ (α / 2 - 1) = |v - w 1| ^ (1 : ℝ) * |v - w 1| ^ (α / 2 -
            1) := by rw [rpow_one]
          _ = |v - w 1| ^ (1 + (α / 2 - 1)) := (rpa hpos _ _).symm
          _ = |v - w 1| ^ (α / 2) := by congr 1; ring
      calc |p_105 t β (w 0) (w 1) u v| * |u - w 0| ^ (α / 2 - 1) * |v - w 1| ^ (α / 2 - 1)
          ≤ (|(β - 1) * (β - 2)| * r ^ (β - 3) * |u - w 0| * |v - w 1|) *
              |u - w 0| ^ (α / 2 - 1) * |v - w 1| ^ (α / 2 - 1) := by gcongr
        _ = (|(β - 1) * (β - 2)| * r ^ (β - 3)) *
              ((|u - w 0| * |u - w 0| ^ (α / 2 - 1)) * (|v - w 1| * |v - w 1| ^ (α / 2 - 1))) := by
                ring
        _ = (|(β - 1) * (β - 2)| * r ^ (β - 3)) * (|u - w 0| ^ (α / 2) * |v - w 1| ^ (α / 2)) := by
            rw [hpu, hpv]
    have hae1 : ∀ᵐ p : ℝ × ℝ ∂(volume.prod volume), p.1 ≠ w 0 ∧ p.2 ≠ w 1 :=
      (Measure.quasiMeasurePreserving_fst.ae (p_64 (w 0))).and
        (Measure.quasiMeasurePreserving_snd.ae (p_64 (w 1)))
    have hi1 : IntegrableOn f S1 (volume.prod volume) := by
      refine hdom.integrableOn.mono' hm_f.aestronglyMeasurable.restrict ?_
      filter_upwards [ae_restrict_mem hS1m, ae_restrict_of_ae hae1] with p hp ⟨h1, h2⟩
      rw [nON (by positivity)]; exact hpt1 p hp h1 h2
    refine ⟨hi1, ?_⟩
    calc ∫ p in S1, f p ∂(volume.prod volume)
        ≤ ∫ p in S1, (|(β - 1) * (β - 2)| * r ^ (β - 3)) *
            ((Icc (-r) r).indicator (fun y : ℝ => |y| ^ (α / 2)) (p.1 - w 0) *
             (Icc (-r) r).indicator (fun y : ℝ => |y| ^ (α / 2)) (p.2 - w 1))
            ∂(volume.prod volume) := by
          refine setIntegral_mono_ae_restrict hi1 hdom.integrableOn ?_
          filter_upwards [ae_restrict_mem hS1m, ae_restrict_of_ae hae1] with p hp ⟨h1, h2⟩
          exact hpt1 p hp h1 h2
      _ ≤ ∫ p : ℝ × ℝ, (|(β - 1) * (β - 2)| * r ^ (β - 3)) *
            ((Icc (-r) r).indicator (fun y : ℝ => |y| ^ (α / 2)) (p.1 - w 0) *
             (Icc (-r) r).indicator (fun y : ℝ => |y| ^ (α / 2)) (p.2 - w 1))
            ∂(volume.prod volume) :=
          setIntegral_le_integral hdom (eo fun p =>
            mNN (by positivity) (mNN (inn (fun _ _ => by positivity) _)
              (inn (fun _ _ => by positivity) _)))
      _ = C1 := by
          rw [icm,
            iPM (f := fun u : ℝ => (Icc (-r) r).indicator (fun y : ℝ => |y| ^ (α / 2)) (u - w 0))
              (g := fun v : ℝ => (Icc (-r) r).indicator (fun y : ℝ => |y| ^ (α / 2)) (v - w 1)),
            h1a.2, h1b.2]; dsimp only [C1, K_in]; ring
  exact hBox1
lemma p_114 {t α β δ RK : ℝ} (ht : 0 < t) (hα1 : -1 / 2 < α) (hα0 : α < 0)
    (hβ0 : 0 < β) (hβ1 : β < 1) (hδ : 0 < δ) (hRK : 0 < RK) {w : E2}
    (hsep01 : δ ≤ |w 0 - w 1|) (hRKw : |w 0| ≤ RK ∧ |w 1| ≤ RK) :
    let r := δ / 3
    let K_out : ℝ := ∫ y in (Icc (-r) r)ᶜ, |y| ^ (α / 2 - 1)
    let IβK : ℝ := ∫ y in Icc (-(t + RK)) (t + RK), |y| ^ (β - 1)
    let Ibox : ℝ := ∫ p : ℝ × ℝ, boxRiesz t β p.1 p.2 ∂(volume.prod volume)
    IntegrableOn (fun p : ℝ × ℝ =>
        |p_105 t β (w 0) (w 1) p.1 p.2| * |p.1 - w 0| ^ (α / 2 - 1) * |p.2 - w 1| ^ (α / 2 - 1))
      {p : ℝ × ℝ | r < |p.1 - w 0| ∧ r < |p.2 - w 1|} (volume.prod volume) ∧
    ∫ p in {p : ℝ × ℝ | r < |p.1 - w 0| ∧ r < |p.2 - w 1|},
        |p_105 t β (w 0) (w 1) p.1 p.2| * |p.1 - w 0| ^ (α / 2 - 1) * |p.2 - w 1| ^ (α / 2 - 1)
        ∂(volume.prod volume) ≤
      (r ^ (α / 2 - 1)) ^ 2 * Ibox + 2 * r ^ (α / 2 - 1) * IβK * K_out + δ ^ (β - 1) *
        K_out ^ 2 := by
  intro r K_out IβK Ibox
  have hr : 0 < r := by positivity
  have hKout_nn : 0 ≤ K_out := sINN mIcc.compl (fun _ _ => by positivity)
  set C4 : ℝ := (r ^ (α / 2 - 1)) ^ 2 * Ibox + 2 * r ^ (α / 2 - 1) * IβK * K_out + δ ^ (β - 1) *
    K_out ^ 2
  set f : ℝ × ℝ → ℝ := fun p =>
    |p_105 t β (w 0) (w 1) p.1 p.2| * |p.1 - w 0| ^ (α / 2 - 1) * |p.2 - w 1| ^ (α / 2 - 1)
  have hm_f : Measurable f := by
    have hb1 := p_107 t β
    have hd : Measurable (fun p : ℝ × ℝ => p_105 t β (w 0) (w 1) p.1 p.2) :=
      (((hb1.sub (hb1.comp (mc.prodMk ms))).sub
        (hb1.comp (mf.prodMk mc))).add mc)
    exact ((hd.abs).mul ((mf.sub mc).abs.pow_const _)).mul
      ((ms.sub mc).abs.pow_const _)
  set S4 : Set (ℝ × ℝ) := {p : ℝ × ℝ | r < |p.1 - w 0| ∧ r < |p.2 - w 1|}
  have hS4m : MeasurableSet S4 := by
    dsimp only [S4]; rw [ofPred_and]
    exact (measurableSet_lt mc (mf.sub mc).abs).inter
      (measurableSet_lt mc (ms.sub mc).abs)
  have hBox4 : IntegrableOn f S4 (volume.prod volume) ∧ ∫ p in S4,
    f p ∂(volume.prod volume) ≤ C4 := by
    have h4a := p_110 (p := α / 2 - 1) (δ := r) (c := w 0) (by linarith) hr
    have h4b := p_110 (p := α / 2 - 1) (δ := r) (c := w 1) (by linarith) hr
    have hI0 := p_96 (p := β - 1) (t := t) (R := RK) (c := w 0) (by linarith) ht hRK.le hRKw.1
    have hI1 := p_96 (p := β - 1) (t := t) (R := RK) (c := w 1) (by linarith) ht hRK.le hRKw.2
    set g1 : ℝ × ℝ → ℝ := fun p => (r ^ (α / 2 - 1)) ^ 2 * boxRiesz t β p.1 p.2
    set g2 : ℝ × ℝ → ℝ := fun p => r ^ (α / 2 - 1) *
      ((Icc (-r) r)ᶜ.indicator (fun y : ℝ => |y| ^ (α / 2 - 1)) (p.1 - w 0) *
        (Ioo 0 t).indicator (fun v : ℝ => |v - w 0| ^ (β - 1)) p.2)
    set g3 : ℝ × ℝ → ℝ := fun p => r ^ (α / 2 - 1) *
      ((Ioo 0 t).indicator (fun u : ℝ => |u - w 1| ^ (β - 1)) p.1 *
        (Icc (-r) r)ᶜ.indicator (fun y : ℝ => |y| ^ (α / 2 - 1)) (p.2 - w 1))
    set g4 : ℝ × ℝ → ℝ := fun p => δ ^ (β - 1) *
      ((Icc (-r) r)ᶜ.indicator (fun y : ℝ => |y| ^ (α / 2 - 1)) (p.1 - w 0) *
        (Icc (-r) r)ᶜ.indicator (fun y : ℝ => |y| ^ (α / 2 - 1)) (p.2 - w 1))
    have hg1 : Integrable g1 (volume.prod volume) := (p_109 ht hβ0).const_mul _
    have hg2 : Integrable g2 (volume.prod volume) :=
      (h4a.1.mul_prod (hI0.1.integrable_indicator mIoo)).const_mul _
    have hg3 : Integrable g3 (volume.prod volume) :=
      ((hI1.1.integrable_indicator mIoo).mul_prod h4b.1).const_mul _
    have hg4 : Integrable g4 (volume.prod volume) := (h4a.1.mul_prod h4b.1).const_mul _
    have hdom4 : Integrable (fun p : ℝ × ℝ => g1 p + g2 p + g3 p + g4 p) (volume.prod volume) :=
      ((hg1.add hg2).add hg3).add hg4
    have hpt4 : ∀ p : ℝ × ℝ, p ∈ S4 → f p ≤ g1 p + g2 p + g3 p + g4 p := by
      intro ⟨u, v⟩ ⟨hu, hv⟩
      dsimp only [f, g1, g2, g3, g4] at hu hv ⊢
      have hmem_u : u - w 0 ∈ (Icc (-r) r)ᶜ := fun h => not_le.mpr hu (abs_le.mpr h)
      have hmem_v : v - w 1 ∈ (Icc (-r) r)ᶜ := fun h => not_le.mpr hv (abs_le.mpr h)
      rw [iom hmem_u, iom hmem_v]
      have hpu : |u - w 0| ^ (α / 2 - 1) ≤ r ^ (α / 2 - 1) :=
        rpl hr hu.le (by linarith)
      have hpv : |v - w 1| ^ (α / 2 - 1) ≤ r ^ (α / 2 - 1) :=
        rpl hr hv.le (by linarith)
      have hD4 : |p_105 t β (w 0) (w 1) u v| ≤
          boxRiesz t β u v + boxRiesz t β (w 0) v + boxRiesz t β u (w 1) +
            boxRiesz t β (w 0) (w 1) := by
        dsimp only [p_105]
        have b1 := p_108 t β u v; have b2 := p_108 t β (w 0) v
        have b3 := p_108 t β u (w 1); have b4 := p_108 t β (w 0) (w 1)
        calc |boxRiesz t β u v - boxRiesz t β (w 0) v - boxRiesz t β u (w 1) +
            boxRiesz t β (w 0) (w 1)|
            ≤ |boxRiesz t β u v - boxRiesz t β (w 0) v -
              boxRiesz t β u (w 1)| + |boxRiesz t β (w 0) (w 1)| :=
              abs_add_le _ _
          _ ≤ (|boxRiesz t β u v -
            boxRiesz t β (w 0) v| + |boxRiesz t β u (w 1)|) + |boxRiesz t β (w 0) (w 1)| := by
              gcongr; exact abs_sub _ _
          _ ≤ ((|boxRiesz t β u v| + |boxRiesz t β (w 0) v|) + |boxRiesz t β u (w 1)|) + |boxRiesz t
            β (w 0) (w 1)| := by
              gcongr; exact abs_sub _ _
          _ = boxRiesz t β u v + boxRiesz t β (w 0) v + boxRiesz t β u (w 1) +
            boxRiesz t β (w 0) (w 1) := by
              rw [abs_of_nonneg b1, abs_of_nonneg b2, abs_of_nonneg b3, abs_of_nonneg b4]
      have ht2 : boxRiesz t β (w 0) v ≤ (Ioo 0 t).indicator (fun v : ℝ => |v - w 0| ^ (β -
        1)) v := by
        dsimp only [boxRiesz]; by_cases h : w 0 ∈ Ioo 0 t ∧ v ∈ Ioo 0 t
        · rw [if_pos h, iom h.2, aSC]
        · rw [if_neg h]; exact inn (fun _ _ => by positivity) _
      have ht3 : boxRiesz t β u (w 1) ≤ (Ioo 0 t).indicator (fun u : ℝ => |u - w 1| ^ (β -
        1)) u := by
        dsimp only [boxRiesz]; by_cases h : u ∈ Ioo 0 t ∧ w 1 ∈ Ioo 0 t
        · rw [if_pos h, iom h.1]
        · rw [if_neg h]; exact inn (fun _ _ => by positivity) _
      have ht4 : boxRiesz t β (w 0) (w 1) ≤ δ ^ (β - 1) := by
        dsimp only [boxRiesz]; split_ifs
        · exact rpl hδ hsep01 (by linarith)
        · positivity
      have h1 : boxRiesz t β u v * |u - w 0| ^ (α / 2 - 1) * |v - w 1| ^ (α / 2 - 1) ≤
          (r ^ (α / 2 - 1)) ^ 2 * boxRiesz t β u v := by
        have hm := mul_le_mul hpu hpv (by positivity) (by positivity)
        have := mlml hm (p_108 t β u v)
        linarith [show boxRiesz t β u v * (r ^ (α / 2 - 1) * r ^ (α / 2 - 1)) =
          (r ^ (α / 2 - 1)) ^ 2 * boxRiesz t β u v by ring]
      have h2 : boxRiesz t β (w 0) v * |u - w 0| ^ (α / 2 - 1) * |v - w 1| ^ (α / 2 - 1) ≤
          r ^ (α / 2 - 1) * (|u - w 0| ^ (α / 2 - 1) *
            (Ioo 0 t).indicator (fun v : ℝ => |v - w 0| ^ (β - 1)) v) := by
        calc boxRiesz t β (w 0) v * |u - w 0| ^ (α / 2 - 1) * |v - w 1| ^ (α / 2 - 1)
            ≤ (Ioo 0 t).indicator (fun v : ℝ => |v - w 0| ^ (β - 1)) v *
                |u - w 0| ^ (α / 2 - 1) * r ^ (α / 2 - 1) := by
                gcongr; exact mNN (inn (fun _ _ => by positivity) _) (by positivity)
          _ = r ^ (α / 2 - 1) * (|u - w 0| ^ (α / 2 - 1) *
                (Ioo 0 t).indicator (fun v : ℝ => |v - w 0| ^ (β - 1)) v) := by ring
      have h3 : boxRiesz t β u (w 1) * |u - w 0| ^ (α / 2 - 1) * |v - w 1| ^ (α / 2 - 1) ≤
          r ^ (α / 2 - 1) * ((Ioo 0 t).indicator (fun u : ℝ => |u - w 1| ^ (β - 1)) u *
            |v - w 1| ^ (α / 2 - 1)) := by
        calc boxRiesz t β u (w 1) * |u - w 0| ^ (α / 2 - 1) * |v - w 1| ^ (α / 2 - 1)
            ≤ (Ioo 0 t).indicator (fun u : ℝ => |u - w 1| ^ (β - 1)) u *
                r ^ (α / 2 - 1) * |v - w 1| ^ (α / 2 - 1) := by
                gcongr; exact inn (fun _ _ => by positivity) _
          _ = r ^ (α / 2 - 1) * ((Ioo 0 t).indicator (fun u : ℝ => |u - w 1| ^ (β - 1)) u *
                |v - w 1| ^ (α / 2 - 1)) := by ring
      have h4 : boxRiesz t β (w 0) (w 1) * |u - w 0| ^ (α / 2 - 1) * |v - w 1| ^ (α / 2 - 1) ≤
          δ ^ (β - 1) * (|u - w 0| ^ (α / 2 - 1) * |v - w 1| ^ (α / 2 - 1)) := by
        rw [mul_assoc]; exact mlmr ht4 (by positivity)
      calc |p_105 t β (w 0) (w 1) u v| * |u - w 0| ^ (α / 2 - 1) * |v - w 1| ^ (α / 2 - 1)
          ≤ (boxRiesz t β u v + boxRiesz t β (w 0) v + boxRiesz t β u (w 1) +
            boxRiesz t β (w 0) (w 1)) *
              |u - w 0| ^ (α / 2 - 1) * |v - w 1| ^ (α / 2 - 1) := by gcongr
        _ = boxRiesz t β u v * |u - w 0| ^ (α / 2 - 1) * |v - w 1| ^ (α / 2 - 1) +
            boxRiesz t β (w 0) v * |u - w 0| ^ (α / 2 - 1) * |v - w 1| ^ (α / 2 - 1) +
            boxRiesz t β u (w 1) * |u - w 0| ^ (α / 2 - 1) * |v - w 1| ^ (α / 2 - 1) +
            boxRiesz t β (w 0) (w 1) * |u - w 0| ^ (α / 2 - 1) * |v - w 1| ^ (α / 2 - 1) := by ring
        _ ≤ _ := by linarith
    have hi4 : IntegrableOn f S4 (volume.prod volume) := by
      refine hdom4.integrableOn.mono' hm_f.aestronglyMeasurable.restrict ?_
      filter_upwards [ae_restrict_mem hS4m] with p hp
      rw [nON (by positivity)]; exact hpt4 p hp
    refine ⟨hi4, ?_⟩
    have h12 : Integrable (fun p : ℝ × ℝ => g1 p + g2 p) (volume.prod volume) := hg1.add hg2
    have h123 : Integrable (fun p : ℝ × ℝ => g1 p + g2 p + g3 p) (volume.prod volume) := h12.add hg3
    calc ∫ p in S4, f p ∂(volume.prod volume)
        ≤ ∫ p in S4, (g1 p + g2 p + g3 p + g4 p) ∂(volume.prod volume) := by
          refine setIntegral_mono_ae_restrict hi4 hdom4.integrableOn ?_
          filter_upwards [ae_restrict_mem hS4m] with p hp; exact hpt4 p hp
      _ ≤ ∫ p : ℝ × ℝ, (g1 p + g2 p + g3 p + g4 p) ∂(volume.prod volume) :=
          setIntegral_le_integral hdom4 (eo fun p => by
            dsimp only [Pi.zero_apply, g1, g2, g3, g4]
            have h1 : 0 ≤ (r ^ (α / 2 - 1)) ^ 2 * boxRiesz t β p.1 p.2 :=
              mNN (sq_nonneg _) (p_108 _ _ _ _)
            have h2 : 0 ≤ r ^ (α / 2 - 1) *
                ((Icc (-r) r)ᶜ.indicator (fun y : ℝ => |y| ^ (α / 2 - 1)) (p.1 - w 0) *
                  (Ioo 0 t).indicator (fun v : ℝ => |v - w 0| ^ (β - 1)) p.2) :=
              mNN (by positivity) (mNN (inn (fun _ _ => by positivity) _)
                (inn (fun _ _ => by positivity) _))
            have h3 : 0 ≤ r ^ (α / 2 - 1) *
                ((Ioo 0 t).indicator (fun u : ℝ => |u - w 1| ^ (β - 1)) p.1 *
                  (Icc (-r) r)ᶜ.indicator (fun y : ℝ => |y| ^ (α / 2 - 1)) (p.2 - w 1)) :=
              mNN (by positivity) (mNN (inn (fun _ _ => by positivity) _)
                (inn (fun _ _ => by positivity) _))
            have h4 : 0 ≤ δ ^ (β - 1) *
                ((Icc (-r) r)ᶜ.indicator (fun y : ℝ => |y| ^ (α / 2 - 1)) (p.1 - w 0) *
                  (Icc (-r) r)ᶜ.indicator (fun y : ℝ => |y| ^ (α / 2 - 1)) (p.2 - w 1)) :=
              mNN (by positivity) (mNN (inn (fun _ _ => by positivity) _)
                (inn (fun _ _ => by positivity) _))
            linarith)
      _ = (∫ p, g1 p ∂(volume.prod volume)) + (∫ p, g2 p ∂(volume.prod volume)) +
          (∫ p, g3 p ∂(volume.prod volume)) + (∫ p, g4 p ∂(volume.prod volume)) := by
          rw [integral_add h123 hg4, integral_add h12 hg3, integral_add hg1 hg2]
      _ ≤ C4 := by
          have v1 : ∫ p, g1 p ∂(volume.prod volume) = (r ^ (α / 2 - 1)) ^ 2 * Ibox := by
            dsimp only [g1, Ibox]; rw [icm]
          have v2 : ∫ p, g2 p ∂(volume.prod volume) ≤ r ^ (α / 2 - 1) * IβK * K_out := by
            dsimp only [g2]
            rw [icm,
              iPM (f := fun u : ℝ =>
                (Icc (-r) r)ᶜ.indicator (fun y : ℝ => |y| ^ (α / 2 - 1)) (u - w 0))
                (g := fun v : ℝ => (Ioo 0 t).indicator (fun v : ℝ => |v - w 0| ^ (β - 1)) v),
              h4a.2, iInd mIoo]
            have := mlml hI0.2 hKout_nn
            have := mlml this (rpn hr.le (α / 2 - 1))
            linarith [show r ^ (α / 2 - 1) * (K_out * IβK) = r ^ (α / 2 - 1) * IβK * K_out by ring]
          have v3 : ∫ p, g3 p ∂(volume.prod volume) ≤ r ^ (α / 2 - 1) * IβK * K_out := by
            dsimp only [g3]
            rw [icm,
              iPM (f := fun u : ℝ => (Ioo 0 t).indicator (fun u : ℝ => |u - w 1| ^ (β - 1)) u)
                (g := fun v : ℝ =>
                  (Icc (-r) r)ᶜ.indicator (fun y : ℝ => |y| ^ (α / 2 - 1)) (v - w 1)),
              iInd mIoo, h4b.2]
            have := mlmr hI1.2 hKout_nn
            have := mlml this (rpn hr.le (α / 2 - 1))
            linarith [show r ^ (α / 2 - 1) * (IβK * K_out) = r ^ (α / 2 - 1) * IβK * K_out by ring]
          have v4 : ∫ p, g4 p ∂(volume.prod volume) = δ ^ (β - 1) * K_out ^ 2 := by
            dsimp only [g4]
            rw [icm,
              iPM (f := fun u : ℝ =>
                (Icc (-r) r)ᶜ.indicator (fun y : ℝ => |y| ^ (α / 2 - 1)) (u - w 0))
                (g := fun v : ℝ =>
                  (Icc (-r) r)ᶜ.indicator (fun y : ℝ => |y| ^ (α / 2 - 1)) (v - w 1)),
              h4a.2, h4b.2]; dsimp only [K_out]; ring
          dsimp only [C4]; linarith
  exact hBox4
lemma p_115 {t α β : ℝ} (ht : 0 < t) (hα1 : -1 / 2 < α) (hα0 : α < 0)
    (hβ0 : 0 < β) (hβ1 : β < 1) (hαβ : 1 / 2 < α + β)
    {K : Set E2} (hK : IsCompact K) (hKsub : K ⊆ p_57 t) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ w ∈ K,
      Integrable (fun p : ℝ × ℝ =>
        |p_105 t β (w 0) (w 1) p.1 p.2| * |p.1 - w 0| ^ (α / 2 - 1) * |p.2 - w 1| ^ (α / 2 - 1))
        (volume.prod volume) ∧
      ∫ p : ℝ × ℝ, |p_105 t β (w 0) (w 1) p.1 p.2| * |p.1 - w 0| ^ (α / 2 - 1) * |p.2 -
        w 1| ^ (α / 2 - 1)
        ∂(volume.prod volume) ≤ C := by
  obtain ⟨δ, hδ, hsep⟩ := p_58 hK hKsub
  obtain ⟨RK, hRK, hRKbd⟩ := p_95 hK
  set r := δ / 3
  have hr : 0 < r := by positivity
  set Cshift : ℝ := ∫ y : ℝ, abs (|y - 1| ^ (β - 1) - |y| ^ (β - 1))
  set K_mid : ℝ := ∫ y in Icc (-r) r, |y| ^ (α / 2 + β - 1)
  set K_in : ℝ := ∫ y in Icc (-r) r, |y| ^ (α / 2)
  set K_out : ℝ := ∫ y in (Icc (-r) r)ᶜ, |y| ^ (α / 2 - 1)
  set IβK : ℝ := ∫ y in Icc (-(t + RK)) (t + RK), |y| ^ (β - 1)
  set Ibox : ℝ := ∫ p : ℝ × ℝ, boxRiesz t β p.1 p.2 ∂(volume.prod volume)
  have hCshift_nn : 0 ≤ Cshift := iNN (fun _ => aNN _)
  have hKmid_nn : 0 ≤ K_mid := sINN mIcc (fun _ _ => by positivity)
  have hKin_nn : 0 ≤ K_in := sINN mIcc (fun _ _ => by positivity)
  have hKout_nn : 0 ≤ K_out := sINN mIcc.compl (fun _ _ => by positivity)
  have hIβK_nn : 0 ≤ IβK := sINN mIcc (fun _ _ => by positivity)
  have hIbox_nn : 0 ≤ Ibox := iNN (fun p => p_108 t β p.1 p.2)
  set C1 : ℝ := |(β - 1) * (β - 2)| * r ^ (β - 3) * K_in ^ 2
  set C2 : ℝ := r ^ (α / 2 - 1) * Cshift * K_mid + |β - 1| * r ^ (β - 2) * K_in * K_out
  set C4 : ℝ := (r ^ (α / 2 - 1)) ^ 2 * Ibox + 2 * r ^ (α / 2 - 1) * IβK * K_out + δ ^ (β - 1) *
    K_out ^ 2
  refine ⟨C1 + 2 * C2 + C4, by positivity, fun w hw => ?_⟩
  obtain ⟨hsep01, hsep0, hsep0t, hsep1, hsep1t⟩ := hsep w hw
  have hRKw := hRKbd w hw
  set f : ℝ × ℝ → ℝ := fun p =>
    |p_105 t β (w 0) (w 1) p.1 p.2| * |p.1 - w 0| ^ (α / 2 - 1) * |p.2 - w 1| ^ (α / 2 - 1)
  set S1 : Set (ℝ × ℝ) := {p : ℝ × ℝ | |p.1 - w 0| ≤ r ∧ |p.2 - w 1| ≤ r}
  set S2 : Set (ℝ × ℝ) := {p : ℝ × ℝ | |p.1 - w 0| ≤ r ∧ r < |p.2 - w 1|}
  set S3 : Set (ℝ × ℝ) := {p : ℝ × ℝ | r < |p.1 - w 0| ∧ |p.2 - w 1| ≤ r}
  set S4 : Set (ℝ × ℝ) := {p : ℝ × ℝ | r < |p.1 - w 0| ∧ r < |p.2 - w 1|}
  have hS2m : MeasurableSet S2 := by
    dsimp only [S2]; rw [ofPred_and]
    exact (measurableSet_le (mf.sub mc).abs mc).inter
      (measurableSet_lt mc (ms.sub mc).abs)
  have hS3m : MeasurableSet S3 := by
    dsimp only [S3]; rw [ofPred_and]
    exact (measurableSet_lt mc (mf.sub mc).abs).inter
      (measurableSet_le (ms.sub mc).abs mc)
  have hS4m : MeasurableSet S4 := by
    dsimp only [S4]; rw [ofPred_and]
    exact (measurableSet_lt mc (mf.sub mc).abs).inter
      (measurableSet_lt mc (ms.sub mc).abs)
  have hBox1 := p_113 ht hα1 hα0 hβ0 hβ1 hδ hsep01 hsep0 hsep0t hsep1 hsep1t
  have hBox2 := p_112 ht hα1 hα0 hβ0 hβ1 hαβ hδ hsep01 hsep0 hsep0t
  have hBox3 : IntegrableOn f S3 (volume.prod volume) ∧ ∫ p in S3,
    f p ∂(volume.prod volume) ≤ C2 := by
    have hsep10 : δ ≤ |w 1 - w 0| := by rwa [aSC]
    have hB3' := p_112 ht hα1 hα0 hβ0 hβ1 hαβ hδ hsep10 hsep1 hsep1t
    set S3' : Set (ℝ × ℝ) := {p : ℝ × ℝ | |p.1 - w 1| ≤ r ∧ r < |p.2 - w 0|}
    have hswap_mp : MeasurePreserving Prod.swap (volume.prod volume : Measure (ℝ × ℝ))
        (volume.prod volume) := Measure.measurePreserving_swap
    have hpre : Prod.swap ⁻¹' S3' = S3 := by
      ext ⟨u, v⟩; simp [S3, S3', and_comm]
    have hbox_sym : ∀ u v : ℝ, boxRiesz t β u v = boxRiesz t β v u := fun u v => by
      dsimp only [boxRiesz]; by_cases h : u ∈ Ioo 0 t ∧ v ∈ Ioo 0 t
      · rw [if_pos h, if_pos ⟨h.2, h.1⟩, aSC]
      · rw [if_neg h, if_neg (fun h' => h ⟨h'.2, h'.1⟩)]
    have hf_sym : ∀ p : ℝ × ℝ, f p =
        |p_105 t β (w 1) (w 0) p.2 p.1| * |p.2 - w 1| ^ (α / 2 - 1) * |p.1 - w 0| ^ (α / 2 -
          1) := by
      intro ⟨u, v⟩; dsimp only [f, p_105]
      rw [hbox_sym u v, hbox_sym (w 0) v, hbox_sym u (w 1), hbox_sym (w 0) (w 1)]
      have : boxRiesz t β v u - boxRiesz t β v (w 0) - boxRiesz t β (w 1) u +
        boxRiesz t β (w 1) (w 0) =
          boxRiesz t β v u - boxRiesz t β (w 1) u - boxRiesz t β v (w 0) +
            boxRiesz t β (w 1) (w 0) := by ring
      rw [this]; ring
    have hi3 : IntegrableOn f S3 (volume.prod volume) := by
      rw [← hpre]
      exact ((hswap_mp.integrableOn_comp_preimage (MeasurableEquiv.prodComm).measurableEmbedding
        (f := fun q : ℝ × ℝ =>
          |p_105 t β (w 1) (w 0) q.1 q.2| * |q.1 - w 1| ^ (α / 2 - 1) * |q.2 - w 0| ^ (α / 2 - 1))
        (s := S3')).mpr hB3'.1).congr_fun (fun p _ => (hf_sym p).symm) (by rw [hpre]; exact hS3m)
    refine ⟨hi3, ?_⟩
    have heq3 : ∫ p in S3, f p ∂(volume.prod volume) =
        ∫ q in S3', |p_105 t β (w 1) (w 0) q.1 q.2| * |q.1 - w 1| ^ (α / 2 - 1) * |q.2 -
          w 0| ^ (α / 2 - 1)
          ∂(volume.prod volume) := by
      rw [← hpre, ← hswap_mp.setIntegral_preimage_emb (MeasurableEquiv.prodComm).measurableEmbedding
        (g := fun q : ℝ × ℝ =>
          |p_105 t β (w 1) (w 0) q.1 q.2| * |q.1 - w 1| ^ (α / 2 - 1) * |q.2 - w 0| ^ (α / 2 - 1))
        (s := S3')]
      exact sICF (by rw [hpre]; exact hS3m) (fun p _ => hf_sym p)
    rw [heq3]; exact hB3'.2
  have hBox4 := p_114 ht hα1 hα0 hβ0 hβ1 hδ hRK hsep01 hRKw
  have hunion : (S1 ∪ S2) ∪ (S3 ∪ S4) = univ := by
    ext ⟨u, v⟩; simp only [Set.mem_union, Set.mem_univ, iff_true, S1, S2, S3, S4, mem_ofPred_eq]
    rcases le_or_gt |u - w 0| r with h1 | h1 <;> rcases le_or_gt |v - w 1| r with h2 | h2
    · exact Or.inl (Or.inl ⟨h1, h2⟩)
    · exact Or.inl (Or.inr ⟨h1, h2⟩)
    · exact Or.inr (Or.inl ⟨h1, h2⟩)
    · exact Or.inr (Or.inr ⟨h1, h2⟩)
  have hd12 : Disjoint S1 S2 := Set.disjoint_left.mpr fun _ h1 h2 => not_lt.mpr h1.2 h2.2
  have hd34 : Disjoint S3 S4 := Set.disjoint_left.mpr fun _ h1 h2 => not_lt.mpr h1.2 h2.2
  have hd12_34 : Disjoint (S1 ∪ S2) (S3 ∪ S4) :=
    Set.disjoint_left.mpr fun _ h1 h2 => by
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> exact not_lt.mpr h1.1 h2.1
  have hint_all : Integrable f (volume.prod volume) := by
    rw [← integrableOn_univ, ← hunion]
    exact (hBox1.1.union hBox2.1).union (hBox3.1.union hBox4.1)
  refine ⟨hint_all, ?_⟩
  rw [← setIntegral_univ, ← hunion,
    setIntegral_union hd12_34 (hS3m.union hS4m) (hBox1.1.union hBox2.1) (hBox3.1.union hBox4.1),
    setIntegral_union hd12 hS2m hBox1.1 hBox2.1,
    setIntegral_union hd34 hS4m hBox3.1 hBox4.1]
  linarith [hBox1.2, hBox2.2, hBox3.2, hBox4.2]
lemma p_116 (t α : ℝ) :
    Measurable (fun q : (ℝ × ℝ) × ℝ => psiKernel t α q.1.1 q.1.2 q.2) := by
  dsimp only [psiKernel]
  have hm1 : Measurable (fun z : ((ℝ × ℝ) × ℝ) × ℝ =>
      (Ioo 0 t).indicator (fun s => |s - z.1.1.1| ^ (α / 2 - 1)) (z.2 + z.1.2)) := by
    have heq : (fun z : ((ℝ × ℝ) × ℝ) × ℝ =>
        (Ioo 0 t).indicator (fun s => |s - z.1.1.1| ^ (α / 2 - 1)) (z.2 + z.1.2)) =
        (fun z => (Ioo 0 t).indicator (fun _ => (1 : ℝ)) (z.2 + z.1.2) *
          |(z.2 + z.1.2) - z.1.1.1| ^ (α / 2 - 1)) := by
      ext z; by_cases h : z.2 + z.1.2 ∈ Ioo 0 t <;> simp [h]
    rw [heq]
    exact ((mc.indicator mIoo).comp
      (ms.add (ms.comp mf))).mul
      (((ms.add (ms.comp mf)).sub
        ((mf.comp mf).comp mf)).abs.pow_const _)
  have hm2 : Measurable (fun z : ((ℝ × ℝ) × ℝ) × ℝ =>
      (Ioo 0 t).indicator (fun s => |s - z.1.1.2| ^ (α / 2 - 1)) z.2) := by
    have heq : (fun z : ((ℝ × ℝ) × ℝ) × ℝ =>
        (Ioo 0 t).indicator (fun s => |s - z.1.1.2| ^ (α / 2 - 1)) z.2) =
        (fun z => (Ioo 0 t).indicator (fun _ => (1 : ℝ)) z.2 *
          |z.2 - z.1.1.2| ^ (α / 2 - 1)) := by
      ext z; by_cases h : z.2 ∈ Ioo 0 t <;> simp [h]
    rw [heq]
    exact ((mc.indicator mIoo).comp ms).mul
      ((ms.sub ((ms.comp mf).comp mf)).abs.pow_const _)
  exact (hm1.mul hm2).stronglyMeasurable.integral_prod_right.measurable
noncomputable def p_117 : (ℝ × ℝ) × (ℝ × ℝ) ≃ᵐ (ℝ × ℝ) × (ℝ × ℝ) :=
  (MeasurableEquiv.prodAssoc).trans
    (((MeasurableEquiv.refl ℝ).prodCongr
      (((MeasurableEquiv.prodAssoc : (ℝ × ℝ) × ℝ ≃ᵐ ℝ × (ℝ × ℝ)).symm).trans
        (((MeasurableEquiv.prodComm : ℝ × ℝ ≃ᵐ ℝ × ℝ).prodCongr (MeasurableEquiv.refl ℝ)).trans
          (MeasurableEquiv.prodAssoc : (ℝ × ℝ) × ℝ ≃ᵐ ℝ × (ℝ × ℝ))))).trans
      (MeasurableEquiv.prodAssoc).symm)
noncomputable def p_118 : (ℝ × ℝ) × (ℝ × ℝ) ≃ᵐ (ℝ × ℝ) × (ℝ × ℝ) :=
  (p_117.trans
    (MeasurableEquiv.prodCongr (MeasurableEquiv.prodComm) (MeasurableEquiv.refl (ℝ × ℝ)))).trans
    p_117.symm
noncomputable def p_119 : (ℝ × ℝ) × (ℝ × ℝ) ≃ᵐ (ℝ × ℝ) × (ℝ × ℝ) :=
  (p_117.trans
    (MeasurableEquiv.prodCongr (MeasurableEquiv.refl (ℝ × ℝ)) (MeasurableEquiv.prodComm))).trans
    p_117.symm
lemma p_120 (u v w1 w2 : ℝ) : p_118 ((u, v), (w1, w2)) = ((w1, v), (u, w2)) := rfl
lemma p_121 (u v w1 w2 : ℝ) : p_119 ((u, v), (w1, w2)) = ((u, w2), (w1, v)) := rfl
lemma p_122 {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
    (μ : Measure α) (ν : Measure β) (ξ : Measure γ) [SFinite μ] [SFinite ν] [SFinite ξ] :
    MeasurePreserving (MeasurableEquiv.prodAssoc : (α × β) × γ ≃ᵐ α × (β × γ))
      ((μ.prod ν).prod ξ) (μ.prod (ν.prod ξ)) := by
  refine ⟨MeasurableEquiv.prodAssoc.measurable, Measure.ext fun S hS => ?_⟩
  have hmS : Measurable (S.indicator (1 : α × (β × γ) → ℝ≥0∞)) := measurable_one.indicator hS
  have hmP : Measurable ((MeasurableEquiv.prodAssoc ⁻¹' S).indicator (1 : (α × β) × γ → ℝ≥0∞)) :=
    measurable_one.indicator (MeasurableEquiv.prodAssoc.measurable hS)
  rw [Measure.map_apply MeasurableEquiv.prodAssoc.measurable hS,
    ← lintegral_indicator_one (MeasurableEquiv.prodAssoc.measurable hS),
    ← lintegral_indicator_one hS,
    lintegral_prod _ hmP.aemeasurable, lintegral_prod _ hmS.aemeasurable]
  have hR : ∀ a : α, ∫⁻ q : β × γ, S.indicator 1 (a, q) ∂(ν.prod ξ) =
      ∫⁻ b : β, ∫⁻ c : γ, S.indicator 1 (a, b, c) ∂ξ ∂ν := fun a =>
    lintegral_prod _ (hmS.comp (mc.prodMk measurable_id)).aemeasurable
  simp_rw [hR]
  rw [lintegral_prod _ hmP.lintegral_prod_right'.aemeasurable]
  rfl
lemma p_123 :
    MeasurePreserving p_117
      ((volume.prod volume).prod (volume.prod volume))
      ((volume.prod volume).prod (volume.prod volume)) := by
  have mp_assoc := p_122 (volume : Measure ℝ) (volume : Measure ℝ)
    ((volume : Measure ℝ).prod (volume : Measure ℝ))
  have mp_assoc_symm := mp_assoc.symm
  have mp_mid1 := (p_122 (volume : Measure ℝ) (volume : Measure ℝ) (volume : Measure ℝ)).symm
  have mp_mid2 : MeasurePreserving (MeasurableEquiv.prodCongr (MeasurableEquiv.prodComm : ℝ × ℝ ≃ᵐ ℝ
    × ℝ)
      (MeasurableEquiv.refl ℝ))
      ((volume.prod volume).prod volume) ((volume.prod volume).prod volume) :=
    Measure.measurePreserving_swap.prod (MeasurePreserving.id volume)
  have mp_mid3 := p_122 (volume : Measure ℝ) (volume : Measure ℝ) (volume : Measure ℝ)
  exact mp_assoc_symm.comp (((MeasurePreserving.id volume).prod (mp_mid3.comp (mp_mid2.comp
    mp_mid1))).comp mp_assoc)
lemma p_124 :
    MeasurePreserving p_118
      ((volume.prod volume).prod (volume.prod volume))
      ((volume.prod volume).prod (volume.prod volume)) :=
  (p_123.symm).comp
    ((Measure.measurePreserving_swap.prod (MeasurePreserving.id _)).comp p_123)
lemma p_125 :
    MeasurePreserving p_119
      ((volume.prod volume).prod (volume.prod volume))
      ((volume.prod volume).prod (volume.prod volume)) :=
  (p_123.symm).comp
    (((MeasurePreserving.id _).prod Measure.measurePreserving_swap).comp p_123)
lemma p_126 (t α β : ℝ) :
    AESM (fun w : E2 => explicitFourier t α β w) volume := by
  have hm0 : Measurable (fun w : E2 =>
    w 0) := (EuclideanSpace.proj (0 : Fin 2)).continuous.measurable
  have hm1 : Measurable (fun w : E2 =>
    w 1) := (EuclideanSpace.proj (1 : Fin 2)).continuous.measurable
  dsimp only [explicitFourier]
  by_cases h1 : 0 < α ∧ 0 < β
  · simp only [if_pos h1]
    have hm_uv : Measurable (fun z : E2 × ℝ × ℝ =>
        |z.2.1 - z.2.2| ^ (β - 1) * |z.2.1 - z.1 0| ^ (α / 2 - 1) * |z.2.2 - z.1 1| ^ (α / 2 -
          1)) :=
      (((mf.comp ms).sub (ms.comp ms)).abs.pow_const _).mul
        (((mf.comp ms).sub (hm0.comp mf)).abs.pow_const _) |>.mul
        (((ms.comp ms).sub (hm1.comp mf)).abs.pow_const _)
    have hm_v : Measurable (fun z : E2 × ℝ =>
        ∫ v in Ioo 0 t, |z.2 - v| ^ (β - 1) * |z.2 - z.1 0| ^ (α / 2 - 1) * |v - z.1 1| ^ (α / 2 -
          1)) := by
      have hcomp : Measurable (fun q : (E2 × ℝ) × ℝ =>
          |q.1.2 - q.2| ^ (β - 1) * |q.1.2 - q.1.1 0| ^ (α / 2 - 1) * |q.2 - q.1.1 1| ^ (α / 2 -
            1)) :=
        hm_uv.comp ((mf.comp mf).prodMk ((ms.comp mf).prodMk ms))
      exact hcomp.stronglyMeasurable.integral_prod_right.measurable
    exact (mc.mul hm_v.stronglyMeasurable.integral_prod_right.measurable).aestronglyMeasurable
  · simp only [if_neg h1]
    by_cases h2 : 0 < α ∧ β = 0
    · simp only [if_pos h2]
      have hm_u : Measurable (fun q : E2 × ℝ => |q.2 - q.1 0| ^ (α / 2 - 1) * |q.2 -
        q.1 1| ^ (α / 2 - 1)) :=
        ((ms.sub (hm0.comp mf)).abs.pow_const _).mul
          ((ms.sub (hm1.comp mf)).abs.pow_const _)
      exact (mc.mul hm_u.stronglyMeasurable.integral_prod_right.measurable).aestronglyMeasurable
    · simp only [if_neg h2]
      by_cases h3 : α = 0 ∧ 0 < β
      · simp only [if_pos h3]
        exact (mc.mul ((p_107 t β).comp (hm0.prodMk hm1))).aestronglyMeasurable
      · simp only [if_neg h3]
        by_cases h4 : 0 < α ∧ β < 0
        · simp only [if_pos h4]
          have hm_q : Measurable (fun q : E2 × ℝ =>
              (psiKernel t α (q.1 0) (q.1 1) q.2 - psiKernel t α (q.1 0) (q.1 1) 0) * |q.2| ^ (β -
                1)) := by
            have hp1 : Measurable (fun q : E2 × ℝ => psiKernel t α (q.1 0) (q.1 1) q.2) :=
              (p_116 t α).comp (((hm0.comp mf).prodMk (hm1.comp mf)).prodMk ms)
            have hp0 : Measurable (fun q : E2 × ℝ => psiKernel t α (q.1 0) (q.1 1) 0) :=
              (p_116 t α).comp (((hm0.comp mf).prodMk (hm1.comp mf)).prodMk mc)
            exact (hp1.sub hp0).mul (ms.abs.pow_const _)
          exact (mc.mul hm_q.stronglyMeasurable.integral_prod_right.measurable).aestronglyMeasurable
        · simp only [if_neg h4]
          have hm_uv : Measurable (Function.uncurry fun (q : E2 × ℝ) (v : ℝ) =>
              (boxRiesz t β q.2 v - boxRiesz t β (q.1 0) v - boxRiesz t β q.2 (q.1 1) +
                boxRiesz t β (q.1 0) (q.1 1)) *
              |q.2 - q.1 0| ^ (α / 2 - 1) * |v - q.1 1| ^ (α / 2 - 1)) := by
            have hb := p_107 t β
            have hd : Measurable (fun z : (E2 × ℝ) × ℝ =>
                boxRiesz t β z.1.2 z.2 - boxRiesz t β (z.1.1 0) z.2 - boxRiesz t β z.1.2 (z.1.1 1) +
                  boxRiesz t β (z.1.1 0) (z.1.1 1)) :=
              (((hb.comp ((ms.comp mf).prodMk ms)).sub
                (hb.comp ((hm0.comp (mf.comp mf)).prodMk ms))).sub
                (hb.comp ((ms.comp mf).prodMk (hm1.comp (mf.comp mf))))).add
                (hb.comp ((hm0.comp (mf.comp mf)).prodMk (hm1.comp (mf.comp mf))))
            exact (hd.mul (((ms.comp mf).sub (hm0.comp (mf.comp mf))).abs.pow_const _)).mul
              ((ms.sub (hm1.comp (mf.comp mf))).abs.pow_const _)
          have hm_v : Measurable (fun q : E2 × ℝ =>
              ∫ v : ℝ, (boxRiesz t β q.2 v - boxRiesz t β (q.1 0) v - boxRiesz t β q.2 (q.1 1) +
                boxRiesz t β (q.1 0) (q.1 1)) *
                |q.2 - q.1 0| ^ (α / 2 - 1) * |v - q.1 1| ^ (α / 2 - 1)) :=
            hm_uv.stronglyMeasurable.integral_prod_right.measurable
          exact (mc.mul hm_v.stronglyMeasurable.integral_prod_right.measurable).aestronglyMeasurable
lemma p_127 {t α β ε : ℝ} {φ : E2 → ℝ} (ht : 0 < t) (_hα1 : -1 / 2 < α) (hα0 : α < 0)
    (hβ0 : 0 < β) (hε : 0 < ε) (hφ_sm : ContDiff ℝ (⊤ : ℕ∞) φ) (hφ_cpt : HCS φ) :
    let μ4 : Measure ((ℝ × ℝ) × (ℝ × ℝ)) := (volume.prod volume).prod (volume.prod volume)
    let S : Set ((ℝ × ℝ) × (ℝ × ℝ)) := {z | ε < |z.1.1 - z.2.1| ∧ ε < |z.1.2 - z.2.2|}
    ∫ z in S, ((boxRiesz t β z.1.1 z.1.2 * |z.1.1 - z.2.1| ^ (α / 2 - 1) *
        |z.1.2 - z.2.2| ^ (α / 2 - 1) : ℝ) : ℂ) *
        (p_47 φ z.2.1 z.2.2 - p_47 φ z.1.1 z.2.2 - p_47 φ z.2.1 z.1.2 + p_47 φ z.1.1 z.1.2) ∂μ4 =
      ∫ z in S, ((p_105 t β z.2.1 z.2.2 z.1.1 z.1.2 * |z.1.1 - z.2.1| ^ (α / 2 - 1) *
        |z.1.2 - z.2.2| ^ (α / 2 - 1) : ℝ) : ℂ) * p_47 φ z.2.1 z.2.2 ∂μ4 := by
  intro μ4 S
  obtain ⟨⟨R, hR, hsupp⟩, ⟨M, hM_nn, hM⟩, _, _⟩ := p_56 hφ_sm hφ_cpt
  have hSm : MeasurableSet S := by
    dsimp only [S]; rw [ofPred_and]
    exact (measurableSet_lt mc ((mf.comp mf).sub
        (mf.comp ms)).abs).inter
      (measurableSet_lt mc ((ms.comp mf).sub
        (ms.comp ms)).abs)
  have hbox_int : Integrable (fun p : ℝ × ℝ => boxRiesz t β p.1 p.2) (volume.prod volume) :=
    p_109 ht hβ0
  have hphi_int : Integrable (fun q : ℝ × ℝ => ‖p_47 φ q.1 q.2‖) (volume.prod volume) := by
    have h1 : Integrable ((Icc (-R) R).indicator (fun _ => (1 : ℝ))) volume :=
      (iOC (by rw [volume_Icc]; exact eLT.ne)).integrable_indicator
        mIcc
    refine ((h1.mul_prod h1).const_mul M).mono' (p_70 hφ_sm).norm.aestronglyMeasurable
      (eo fun ⟨w1, w2⟩ => ?_)
    dsimp only; rw [nON (nNN _)]
    by_cases hw1 : w1 ∈ Icc (-R) R
    · by_cases hw2 : w2 ∈ Icc (-R) R
      · rw [iom hw1, iom hw2, one_mul, mul_one]; exact hM w1 w2
      · rw [ion hw2, mZ, mZ]
        have hgt : R < |w2| := by
          rw [mem_Icc] at hw2; by_contra hle; push Not at hle; exact hw2 (abs_le.mp hle)
        rw [hsupp w1 w2 (Or.inr hgt), nZ]
    · rw [ion hw1, zM, mZ]
      have hgt : R < |w1| := by
        rw [mem_Icc] at hw1; by_contra hle; push Not at hle; exact hw1 (abs_le.mp hle)
      rw [hsupp w1 w2 (Or.inl hgt), nZ]
  set Kout : ℝ := ∫ y in (Icc (-ε) ε)ᶜ, |y| ^ (α / 2 - 1)
  have hKout_nn : 0 ≤ Kout := sINN mIcc.compl (fun _ _ => by positivity)
  set W : (ℝ × ℝ) × (ℝ × ℝ) → ℂ := fun z =>
    ((boxRiesz t β z.1.1 z.1.2 * |z.1.1 - z.2.1| ^ (α / 2 - 1) * |z.1.2 - z.2.2| ^ (α / 2 -
      1) : ℝ) : ℂ)
  have hmW : Measurable W := by
    have h1 : Measurable (fun z : (ℝ × ℝ) × (ℝ × ℝ) => boxRiesz t β z.1.1 z.1.2) :=
      (p_107 t β).comp mf
    have h2 : Measurable (fun z : (ℝ × ℝ) × (ℝ × ℝ) => |z.1.1 - z.2.1| ^ (α / 2 - 1)) :=
      ((mf.comp mf).sub (mf.comp ms)).abs.pow_const _
    have h3 : Measurable (fun z : (ℝ × ℝ) × (ℝ × ℝ) => |z.1.2 - z.2.2| ^ (α / 2 - 1)) :=
      ((ms.comp mf).sub (ms.comp ms)).abs.pow_const _
    exact cM.comp ((h1.mul h2).mul h3)
  set T1 : (ℝ × ℝ) × (ℝ × ℝ) → ℂ := fun z => W z * p_47 φ z.2.1 z.2.2
  set T2 : (ℝ × ℝ) × (ℝ × ℝ) → ℂ := fun z => W z * p_47 φ z.1.1 z.2.2
  set T3 : (ℝ × ℝ) × (ℝ × ℝ) → ℂ := fun z => W z * p_47 φ z.2.1 z.1.2
  set T4 : (ℝ × ℝ) × (ℝ × ℝ) → ℂ := fun z => W z * p_47 φ z.1.1 z.1.2
  have hT1 : IntegrableOn T1 S μ4 := by
    have hdom := (hbox_int.mul_prod hphi_int).const_mul ((ε ^ (α / 2 - 1)) ^ 2)
    refine hdom.integrableOn.mono'
      (hmW.mul ((p_70 hφ_sm).comp ms)).aestronglyMeasurable.restrict ?_
    filter_upwards [ae_restrict_mem hSm] with ⟨⟨u, v⟩, ⟨w1, w2⟩⟩ ⟨h1, h2⟩
    dsimp only [T1, W] at h1 h2 ⊢
    rw [nM, cnr, nON (mNN
      (mNN (p_108 t β u v) (by positivity)) (by positivity))]
    have hp1 : |u - w1| ^ (α / 2 - 1) ≤ ε ^ (α / 2 - 1) :=
      rpl hε h1.le (by linarith)
    have hp2 : |v - w2| ^ (α / 2 - 1) ≤ ε ^ (α / 2 - 1) :=
      rpl hε h2.le (by linarith)
    calc boxRiesz t β u v * |u - w1| ^ (α / 2 - 1) * |v - w2| ^ (α / 2 - 1) * ‖p_47 φ w1 w2‖
        ≤ boxRiesz t β u v * ε ^ (α / 2 - 1) * ε ^ (α / 2 - 1) * ‖p_47 φ w1 w2‖ := by
          refine mlmr ?_ (nNN _)
          exact mul_le_mul (mlml hp1 (p_108 _ _ _ _)) hp2
            (by positivity) (mNN (p_108 _ _ _ _) (by positivity))
      _ = (ε ^ (α / 2 - 1)) ^ 2 * (boxRiesz t β u v * ‖p_47 φ w1 w2‖) := by ring
  have hT2 : IntegrableOn T2 S μ4 := by
    have hm2 : Measurable T2 :=
      hmW.mul ((p_70 hφ_sm).comp
        ((mf.comp mf).prodMk (ms.comp ms)))
    rw [← iII hSm, iPI (hm2.indicator hSm).aestronglyMeasurable]
    have hpt2 : ∀ u v w1 w2 : ℝ,
        ‖S.indicator T2 ((u, v), (w1, w2))‖ ≤
          (boxRiesz t β u v * ε ^ (α / 2 - 1)) *
            ((Icc (-ε) ε)ᶜ.indicator (fun y : ℝ => |y| ^ (α / 2 - 1)) (w1 - u) *
             (Icc (-R) R).indicator (fun _ => M) w2) := by
      intro u v w1 w2
      by_cases hmem : ((u, v), (w1, w2)) ∈ S
      · rw [iom hmem]
        dsimp only [T2, W]
        have h1m : w1 - u ∈ (Icc (-ε) ε)ᶜ := fun h => by
          have := abs_le.mpr h; rw [aSC] at this; exact not_lt.mpr this hmem.1
        rw [iom h1m]
        by_cases hw2 : w2 ∈ Icc (-R) R
        · rw [iom hw2, nM, cnr,
            nON (mNN (mNN (p_108 t β u v) (by positivity)) (by positivity)),
            aSC w1 u]
          have hp2 : |v - w2| ^ (α / 2 - 1) ≤ ε ^ (α / 2 - 1) :=
            rpl hε hmem.2.le (by linarith)
          calc boxRiesz t β u v * |u - w1| ^ (α / 2 - 1) * |v - w2| ^ (α / 2 - 1) * ‖p_47 φ u w2‖
              ≤ boxRiesz t β u v * |u - w1| ^ (α / 2 - 1) * ε ^ (α / 2 - 1) * M := by
                exact mul_le_mul
                  (mlml hp2 (mNN (p_108 _ _ _ _) (by positivity)))
                  (hM u w2) (nNN _)
                  (mNN (mNN (p_108 _ _ _ _) (by positivity)) (by positivity))
            _ = (boxRiesz t β u v * ε ^ (α / 2 - 1)) * (|u - w1| ^ (α / 2 - 1) * M) := by ring
        · rw [ion hw2, mZ, mZ]
          have hgt : R < |w2| := by
            rw [mem_Icc] at hw2; by_contra hle; push Not at hle; exact hw2 (abs_le.mp hle)
          rw [hsupp u w2 (Or.inr hgt), mZ, nZ]
      · rw [ion hmem, nZ]
        exact mNN (mNN (p_108 _ _ _ _) (by positivity))
          (mNN (inn (fun _ _ => by positivity) _)
            (inn (fun _ _ => hM_nn) _))
    refine ⟨eo fun ⟨u, v⟩ => ?_, ?_⟩
    · have h1 := (p_110 (p := α / 2 - 1) (δ := ε) (c := u) (by linarith) hε).1
      have h2 : Integrable ((Icc (-R) R).indicator (fun _ => M)) volume :=
        (iOC (by rw [volume_Icc]; exact eLT.ne)).integrable_indicator
          mIcc
      exact ((h1.mul_prod h2).const_mul (boxRiesz t β u v * ε ^ (α / 2 - 1))).mono'
        (((hm2.indicator hSm).comp (mc.prodMk measurable_id)).aestronglyMeasurable)
        (eo fun ⟨w1, w2⟩ => hpt2 u v w1 w2)
    · refine (hbox_int.const_mul (ε ^ (α / 2 - 1) * (Kout * (2 * R * M)))).mono'
        (hm2.indicator hSm).norm.stronglyMeasurable.integral_prod_right.aestronglyMeasurable
        (eo fun ⟨u, v⟩ => ?_)
      rw [nON (iNN (fun _ => nNN _))]
      have h1 := p_110 (p := α / 2 - 1) (δ := ε) (c := u) (by linarith) hε
      have h2 : Integrable ((Icc (-R) R).indicator (fun _ => M)) volume :=
        (iOC (by rw [volume_Icc]; exact eLT.ne)).integrable_indicator
          mIcc
      have hdom := (h1.1.mul_prod h2).const_mul (boxRiesz t β u v * ε ^ (α / 2 - 1))
      have hint_s : Integrable (fun q : ℝ × ℝ => ‖S.indicator T2 ((u, v),
        q)‖) (volume.prod volume) :=
        (hdom.mono' (((hm2.indicator hSm).comp (mc.prodMk measurable_id)).aestronglyMeasurable)
          (eo fun ⟨w1, w2⟩ => hpt2 u v w1 w2)).norm
      calc ∫ q : ℝ × ℝ, ‖S.indicator T2 ((u, v), q)‖ ∂(volume.prod volume)
          ≤ ∫ q : ℝ × ℝ, (boxRiesz t β u v * ε ^ (α / 2 - 1)) *
              ((Icc (-ε) ε)ᶜ.indicator (fun y : ℝ => |y| ^ (α / 2 - 1)) (q.1 - u) *
               (Icc (-R) R).indicator (fun _ => M) q.2) ∂(volume.prod volume) :=
            iMA hint_s hdom (eo fun ⟨w1, w2⟩ => hpt2 u v w1 w2)
        _ = (boxRiesz t β u v * ε ^ (α / 2 - 1)) * (Kout * (2 * R * M)) := by
            rw [icm,
              iPM (f := fun w1 => (Icc (-ε) ε)ᶜ.indicator (fun y : ℝ => |y| ^ (α / 2 - 1)) (w1 - u))
                (g := (Icc (-R) R).indicator (fun _ => M)),
              h1.2, iInd mIcc, setIntegral_const, smul_eq_mul,
              Measure.real_def, volume_Icc, show R - -R = 2 * R by ring,
              eTR (by positivity)]
        _ = ε ^ (α / 2 - 1) * (Kout * (2 * R * M)) * boxRiesz t β u v := by ring
  have hT3 : IntegrableOn T3 S μ4 := by
    have hm3 : Measurable T3 :=
      hmW.mul ((p_70 hφ_sm).comp
        ((mf.comp ms).prodMk (ms.comp mf)))
    rw [← iII hSm, iPI (hm3.indicator hSm).aestronglyMeasurable]
    have hpt3 : ∀ u v w1 w2 : ℝ,
        ‖S.indicator T3 ((u, v), (w1, w2))‖ ≤
          (boxRiesz t β u v * ε ^ (α / 2 - 1)) *
            ((Icc (-R) R).indicator (fun _ => M) w1 *
             (Icc (-ε) ε)ᶜ.indicator (fun y : ℝ => |y| ^ (α / 2 - 1)) (w2 - v)) := by
      intro u v w1 w2
      by_cases hmem : ((u, v), (w1, w2)) ∈ S
      · rw [iom hmem]
        dsimp only [T3, W]
        have h2m : w2 - v ∈ (Icc (-ε) ε)ᶜ := fun h => by
          have := abs_le.mpr h; rw [aSC] at this; exact not_lt.mpr this hmem.2
        rw [iom h2m]
        by_cases hw1 : w1 ∈ Icc (-R) R
        · rw [iom hw1, nM, cnr,
            nON (mNN (mNN (p_108 t β u v) (by positivity)) (by positivity)),
            aSC w2 v]
          have hp1 : |u - w1| ^ (α / 2 - 1) ≤ ε ^ (α / 2 - 1) :=
            rpl hε hmem.1.le (by linarith)
          calc boxRiesz t β u v * |u - w1| ^ (α / 2 - 1) * |v - w2| ^ (α / 2 - 1) * ‖p_47 φ w1 v‖
              ≤ boxRiesz t β u v * ε ^ (α / 2 - 1) * |v - w2| ^ (α / 2 - 1) * M := by
                exact mul_le_mul
                  (mlmr (mlml hp1 (p_108 _ _ _ _)) (by positivity))
                  (hM w1 v) (nNN _)
                  (mNN (mNN (p_108 _ _ _ _) (by positivity)) (by positivity))
            _ = (boxRiesz t β u v * ε ^ (α / 2 - 1)) * (M * |v - w2| ^ (α / 2 - 1)) := by ring
        · rw [ion hw1, zM, mZ]
          have hgt : R < |w1| := by
            rw [mem_Icc] at hw1; by_contra hle; push Not at hle; exact hw1 (abs_le.mp hle)
          rw [hsupp w1 v (Or.inl hgt), mZ, nZ]
      · rw [ion hmem, nZ]
        exact mNN (mNN (p_108 _ _ _ _) (by positivity))
          (mNN (inn (fun _ _ => hM_nn) _)
            (inn (fun _ _ => by positivity) _))
    refine ⟨eo fun ⟨u, v⟩ => ?_, ?_⟩
    · have h1 : Integrable ((Icc (-R) R).indicator (fun _ => M)) volume :=
        (iOC (by rw [volume_Icc]; exact eLT.ne)).integrable_indicator
          mIcc
      have h2 := (p_110 (p := α / 2 - 1) (δ := ε) (c := v) (by linarith) hε).1
      exact ((h1.mul_prod h2).const_mul (boxRiesz t β u v * ε ^ (α / 2 - 1))).mono'
        (((hm3.indicator hSm).comp (mc.prodMk measurable_id)).aestronglyMeasurable)
        (eo fun ⟨w1, w2⟩ => hpt3 u v w1 w2)
    · refine (hbox_int.const_mul (ε ^ (α / 2 - 1) * (2 * R * M * Kout))).mono'
        (hm3.indicator hSm).norm.stronglyMeasurable.integral_prod_right.aestronglyMeasurable
        (eo fun ⟨u, v⟩ => ?_)
      rw [nON (iNN (fun _ => nNN _))]
      have h1 : Integrable ((Icc (-R) R).indicator (fun _ => M)) volume :=
        (iOC (by rw [volume_Icc]; exact eLT.ne)).integrable_indicator
          mIcc
      have h2 := p_110 (p := α / 2 - 1) (δ := ε) (c := v) (by linarith) hε
      have hdom := (h1.mul_prod h2.1).const_mul (boxRiesz t β u v * ε ^ (α / 2 - 1))
      have hint_s : Integrable (fun q : ℝ × ℝ => ‖S.indicator T3 ((u, v),
        q)‖) (volume.prod volume) :=
        (hdom.mono' (((hm3.indicator hSm).comp (mc.prodMk measurable_id)).aestronglyMeasurable)
          (eo fun ⟨w1, w2⟩ => hpt3 u v w1 w2)).norm
      calc ∫ q : ℝ × ℝ, ‖S.indicator T3 ((u, v), q)‖ ∂(volume.prod volume)
          ≤ ∫ q : ℝ × ℝ, (boxRiesz t β u v * ε ^ (α / 2 - 1)) *
              ((Icc (-R) R).indicator (fun _ => M) q.1 *
               (Icc (-ε) ε)ᶜ.indicator (fun y : ℝ => |y| ^ (α / 2 - 1)) (q.2 -
                 v)) ∂(volume.prod volume) :=
            iMA hint_s hdom (eo fun ⟨w1, w2⟩ => hpt3 u v w1 w2)
        _ = (boxRiesz t β u v * ε ^ (α / 2 - 1)) * (2 * R * M * Kout) := by
            rw [icm,
              iPM (f := (Icc (-R) R).indicator (fun _ => M))
                (g := fun w2 => (Icc (-ε) ε)ᶜ.indicator (fun y : ℝ => |y| ^ (α / 2 - 1)) (w2 - v)),
              h2.2, iInd mIcc, setIntegral_const, smul_eq_mul,
              Measure.real_def, volume_Icc, show R - -R = 2 * R by ring,
              eTR (by positivity)]
        _ = ε ^ (α / 2 - 1) * (2 * R * M * Kout) * boxRiesz t β u v := by ring
  have hT4 : IntegrableOn T4 S μ4 := by
    have hm4 : Measurable T4 := hmW.mul ((p_70 hφ_sm).comp mf)
    rw [← iII hSm, iPI (hm4.indicator hSm).aestronglyMeasurable]
    have hpt4 : ∀ u v w1 w2 : ℝ,
        ‖S.indicator T4 ((u, v), (w1, w2))‖ ≤
          (boxRiesz t β u v * M) *
            ((Icc (-ε) ε)ᶜ.indicator (fun y : ℝ => |y| ^ (α / 2 - 1)) (w1 - u) *
             (Icc (-ε) ε)ᶜ.indicator (fun y : ℝ => |y| ^ (α / 2 - 1)) (w2 - v)) := by
      intro u v w1 w2
      by_cases hmem : ((u, v), (w1, w2)) ∈ S
      · rw [iom hmem]
        dsimp only [T4, W]
        have h1m : w1 - u ∈ (Icc (-ε) ε)ᶜ := fun h => by
          have := abs_le.mpr h; rw [aSC] at this; exact not_lt.mpr this hmem.1
        have h2m : w2 - v ∈ (Icc (-ε) ε)ᶜ := fun h => by
          have := abs_le.mpr h; rw [aSC] at this; exact not_lt.mpr this hmem.2
        rw [iom h1m, iom h2m, nM, cnr,
          nON (mNN (mNN (p_108 t β u v) (by positivity)) (by positivity)),
          aSC w1 u, aSC w2 v]
        calc boxRiesz t β u v * |u - w1| ^ (α / 2 - 1) * |v - w2| ^ (α / 2 - 1) * ‖p_47 φ u v‖
            ≤ boxRiesz t β u v * |u - w1| ^ (α / 2 - 1) * |v - w2| ^ (α / 2 - 1) * M := by
              exact mlml (hM u v)
                (mNN (mNN (p_108 _ _ _ _) (by positivity)) (by positivity))
          _ = (boxRiesz t β u v * M) * (|u - w1| ^ (α / 2 - 1) * |v - w2| ^ (α / 2 - 1)) := by ring
      · rw [ion hmem, nZ]
        exact mNN (mNN (p_108 _ _ _ _) hM_nn)
          (mNN (inn (fun _ _ => by positivity) _)
            (inn (fun _ _ => by positivity) _))
    refine ⟨eo fun ⟨u, v⟩ => ?_, ?_⟩
    · have h1 := (p_110 (p := α / 2 - 1) (δ := ε) (c := u) (by linarith) hε).1
      have h2 := (p_110 (p := α / 2 - 1) (δ := ε) (c := v) (by linarith) hε).1
      exact ((h1.mul_prod h2).const_mul (boxRiesz t β u v * M)).mono'
        (((hm4.indicator hSm).comp (mc.prodMk measurable_id)).aestronglyMeasurable)
        (eo fun ⟨w1, w2⟩ => hpt4 u v w1 w2)
    · refine (hbox_int.const_mul (M * Kout ^ 2)).mono'
        (hm4.indicator hSm).norm.stronglyMeasurable.integral_prod_right.aestronglyMeasurable
        (eo fun ⟨u, v⟩ => ?_)
      rw [nON (iNN (fun _ => nNN _))]
      have h1 := p_110 (p := α / 2 - 1) (δ := ε) (c := u) (by linarith) hε
      have h2 := p_110 (p := α / 2 - 1) (δ := ε) (c := v) (by linarith) hε
      have hdom := (h1.1.mul_prod h2.1).const_mul (boxRiesz t β u v * M)
      have hint_s : Integrable (fun q : ℝ × ℝ => ‖S.indicator T4 ((u, v),
        q)‖) (volume.prod volume) :=
        (hdom.mono' (((hm4.indicator hSm).comp (mc.prodMk measurable_id)).aestronglyMeasurable)
          (eo fun ⟨w1, w2⟩ => hpt4 u v w1 w2)).norm
      calc ∫ q : ℝ × ℝ, ‖S.indicator T4 ((u, v), q)‖ ∂(volume.prod volume)
          ≤ ∫ q : ℝ × ℝ, (boxRiesz t β u v * M) *
              ((Icc (-ε) ε)ᶜ.indicator (fun y : ℝ => |y| ^ (α / 2 - 1)) (q.1 - u) *
               (Icc (-ε) ε)ᶜ.indicator (fun y : ℝ => |y| ^ (α / 2 - 1)) (q.2 -
                 v)) ∂(volume.prod volume) :=
            iMA hint_s hdom (eo fun ⟨w1, w2⟩ => hpt4 u v w1 w2)
        _ = (boxRiesz t β u v * M) * (Kout * Kout) := by
            rw [icm,
              iPM (f := fun w1 => (Icc (-ε) ε)ᶜ.indicator (fun y : ℝ => |y| ^ (α / 2 - 1)) (w1 - u))
                (g := fun w2 => (Icc (-ε) ε)ᶜ.indicator (fun y : ℝ => |y| ^ (α / 2 - 1)) (w2 - v)),
              h1.2, h2.2]
        _ = M * Kout ^ 2 * boxRiesz t β u v := by ring
  have hS_U : p_118 ⁻¹' S = S := by
    ext ⟨⟨u, v⟩, ⟨w1, w2⟩⟩; rw [mem_preimage, p_120]
    simp only [S, mem_ofPred_eq]; rw [aSC w1 u]
  have hS_V : p_119 ⁻¹' S = S := by
    ext ⟨⟨u, v⟩, ⟨w1, w2⟩⟩; rw [mem_preimage, p_121]
    simp only [S, mem_ofPred_eq]; rw [aSC w2 v]
  have hS_UV : Prod.swap ⁻¹' S = S := by
    ext ⟨⟨u, v⟩, ⟨w1, w2⟩⟩; simp only [mem_preimage, S, mem_ofPred_eq, Prod.swap]
    rw [aSC w1 u, aSC w2 v]
  have hI2 : ∫ z in S, T2 z ∂μ4 = ∫ z in S, T2 (p_118 z) ∂μ4 := by
    have := p_124.setIntegral_preimage_emb p_118.measurableEmbedding T2 S
    rw [hS_U] at this; exact this.symm
  have hI3 : ∫ z in S, T3 z ∂μ4 = ∫ z in S, T3 (p_119 z) ∂μ4 := by
    have := p_125.setIntegral_preimage_emb p_119.measurableEmbedding T3 S
    rw [hS_V] at this; exact this.symm
  have hI4 : ∫ z in S, T4 z ∂μ4 = ∫ z in S, T4 (Prod.swap z) ∂μ4 := by
    have := (Measure.measurePreserving_swap (μ := volume.prod volume) (ν := volume.prod
      volume)).setIntegral_preimage_emb
      (MeasurableEquiv.prodComm).measurableEmbedding T4 S
    rw [hS_UV] at this; exact this.symm
  have hT2U : IntegrableOn (fun z => T2 (p_118 z)) S μ4 := by
    have := (p_124.integrableOn_comp_preimage p_118.measurableEmbedding
      (f := T2) (s := S)).mpr hT2
    rwa [hS_U] at this
  have hT3V : IntegrableOn (fun z => T3 (p_119 z)) S μ4 := by
    have := (p_125.integrableOn_comp_preimage p_119.measurableEmbedding
      (f := T3) (s := S)).mpr hT3
    rwa [hS_V] at this
  have hT4UV : IntegrableOn (fun z => T4 (Prod.swap z)) S μ4 := by
    have := ((Measure.measurePreserving_swap (μ := volume.prod volume)
      (ν := volume.prod volume)).integrableOn_comp_preimage
      (MeasurableEquiv.prodComm).measurableEmbedding (f := T4) (s := S)).mpr hT4
    rwa [hS_UV] at this
  have h12 : IntegrableOn (fun z => T1 z - T2 z) S μ4 := hT1.sub hT2
  have h123 : IntegrableOn (fun z => T1 z - T2 z - T3 z) S μ4 := h12.sub hT3
  have h12U : IntegrableOn (fun z => T1 z - T2 (p_118 z)) S μ4 := hT1.sub hT2U
  have h123UV : IntegrableOn (fun z => T1 z - T2 (p_118 z) - T3 (p_119 z)) S μ4 := h12U.sub hT3V
  have hLHS_rew : (fun z =>
    W z * (p_47 φ z.2.1 z.2.2 - p_47 φ z.1.1 z.2.2 - p_47 φ z.2.1 z.1.2 + p_47 φ z.1.1 z.1.2)) =
      fun z => T1 z - T2 z - T3 z + T4 z := by ext z; dsimp only [T1, T2, T3, T4]; ring
  change ∫ z in S,
    W z * (p_47 φ z.2.1 z.2.2 - p_47 φ z.1.1 z.2.2 - p_47 φ z.2.1 z.1.2 +
    p_47 φ z.1.1 z.1.2) ∂μ4 = _
  rw [hLHS_rew, integral_add h123 hT4, integral_sub h12 hT3,
    integral_sub hT1 hT2, hI2, hI3, hI4, ← integral_sub hT1 hT2U,
    ← integral_sub h12U hT3V, ← integral_add h123UV hT4UV]
  refine sICF hSm fun ⟨⟨u, v⟩, ⟨w1, w2⟩⟩ _ => ?_
  dsimp only [T1, T2, T3, T4, W, p_105, Prod.swap]
  rw [p_120, p_121]
  dsimp only
  rw [aSC w1 u, aSC w2 v]
  push_cast; ring
lemma p_128 {t α β : ℝ} {φ : E2 → ℝ} (ht : 0 < t) (hα1 : -1 / 2 < α) (hα0 : α < 0)
    (hβ0 : 0 < β) (hβ1 : β < 1) (hαβ : 1 / 2 < α + β)
    (hφ_sm : ContDiff ℝ (⊤ : ℕ∞) φ) (hφ_cpt : HCS φ)
    (hφ_sub : tsupport φ ⊆ p_57 t) :
    ∫ ξ : ℝ, ((|ξ| ^ (β - 1) : ℝ) : ℂ) * p_50 t α φ ξ =
      (((rieszConst (α / 2)) ^ 2 : ℝ) : ℂ) *
        ∫ w1 : ℝ, ∫ w2 : ℝ,
          ((∫ u : ℝ, ∫ v : ℝ,
              p_105 t β w1 w2 u v * |u - w1| ^ (α / 2 - 1) * |v - w2| ^ (α / 2 - 1) : ℝ) : ℂ) *
            p_47 φ w1 w2 := by
  set μ4 : Measure ((ℝ × ℝ) × (ℝ × ℝ)) := (volume.prod volume).prod (volume.prod volume)
  set FLHS : (ℝ × ℝ) × (ℝ × ℝ) → ℂ := fun z =>
    ((boxRiesz t β z.1.1 z.1.2 * |z.1.1 - z.2.1| ^ (α / 2 - 1) * |z.1.2 - z.2.2| ^ (α / 2 -
      1) : ℝ) : ℂ) *
      (p_47 φ z.2.1 z.2.2 - p_47 φ z.1.1 z.2.2 - p_47 φ z.2.1 z.1.2 + p_47 φ z.1.1 z.1.2)
  set FRHS : (ℝ × ℝ) × (ℝ × ℝ) → ℂ := fun z =>
    ((p_105 t β z.2.1 z.2.2 z.1.1 z.1.2 * |z.1.1 - z.2.1| ^ (α / 2 - 1) *
      |z.1.2 - z.2.2| ^ (α / 2 - 1) : ℝ) : ℂ) * p_47 φ z.2.1 z.2.2
  obtain ⟨⟨R, hR, hsupp⟩, ⟨M, hM_nn, hM⟩, ⟨L1, hL1_nn, hL1a, hL1b⟩, ⟨L2, hL2_nn, hL2⟩⟩ :=
    p_56 hφ_sm hφ_cpt
  have hFLHS_int : Integrable FLHS μ4 := by
    set η : ℝ → ℝ := fun y =>
      (Icc (-1 : ℝ) 1).indicator (fun y => |y| ^ (α / 2)) y +
      (Icc (-1 : ℝ) 1)ᶜ.indicator (fun y => |y| ^ (α / 2 - 1)) y
    have hη_int : Integrable η volume :=
      (p_10 (p := α / 2) (R := 1) (by linarith) zL1).integrable_indicator mIcc |>.add
        ((p_97 (p := α / 2 - 1) (δ := 1) (by linarith) zero_lt_one).integrable_indicator
          mIcc.compl)
    set Iη : ℝ := ∫ y : ℝ, η y
    set Kmix : ℝ := max L2 (max (2 * L1) (4 * M))
    have hKmix_nn : 0 ≤ Kmix := le_trans hL2_nn (le_max_left _ _)
    have hmL : Measurable FLHS := by
      have h1 : Measurable (fun z : (ℝ × ℝ) × (ℝ × ℝ) => boxRiesz t β z.1.1 z.1.2) :=
        (p_107 t β).comp mf
      have h2 : Measurable (fun z : (ℝ × ℝ) × (ℝ × ℝ) => |z.1.1 - z.2.1| ^ (α / 2 - 1)) :=
        ((mf.comp mf).sub (mf.comp ms)).abs.pow_const _
      have h3 : Measurable (fun z : (ℝ × ℝ) × (ℝ × ℝ) => |z.1.2 - z.2.2| ^ (α / 2 - 1)) :=
        ((ms.comp mf).sub (ms.comp ms)).abs.pow_const _
      have hp1 : Measurable (fun z : (ℝ × ℝ) × (ℝ × ℝ) => p_47 φ z.2.1 z.2.2) :=
        (p_70 hφ_sm).comp ms
      have hp2 : Measurable (fun z : (ℝ × ℝ) × (ℝ × ℝ) => p_47 φ z.1.1 z.2.2) :=
        (p_70 hφ_sm).comp
          ((mf.comp mf).prodMk (ms.comp ms))
      have hp3 : Measurable (fun z : (ℝ × ℝ) × (ℝ × ℝ) => p_47 φ z.2.1 z.1.2) :=
        (p_70 hφ_sm).comp
          ((mf.comp ms).prodMk (ms.comp mf))
      have hp4 : Measurable (fun z : (ℝ × ℝ) × (ℝ × ℝ) => p_47 φ z.1.1 z.1.2) :=
        (p_70 hφ_sm).comp mf
      exact (cM.comp ((h1.mul h2).mul h3)).mul (((hp1.sub hp2).sub hp3).add hp4)
    have hptL : ∀ u v w1 w2 : ℝ,
        ‖FLHS ((u, v), (w1, w2))‖ ≤ (Kmix * boxRiesz t β u v) * (η (w1 - u) * η (w2 - v)) := by
      intro u v w1 w2
      dsimp only [FLHS, η]
      rw [nM, cnr, nON (mNN
        (mNN (p_108 t β u v) (by positivity)) (by positivity))]
      have hsub1 : ∀ a b c : ℝ, ‖p_47 φ b c - p_47 φ a c‖ ≤ L1 * |b - a| := fun a b c => hL1a a b c
      have hsub2 : ∀ a b c : ℝ, ‖p_47 φ a c - p_47 φ a b‖ ≤ L1 * |c - b| := fun a b c => hL1b a b c
      have h1 : |u - w1| = |w1 - u| := aSC u w1
      have h2 : |v - w2| = |w2 - v| := aSC v w2
      rw [h1, h2]
      by_cases hy1 : w1 - u ∈ Icc (-1 : ℝ) 1 <;> by_cases hy2 : w2 - v ∈ Icc (-1 : ℝ) 1
      · rw [iom hy1, ion (notMem_compl_iff.mpr hy1), add_zero,
          iom hy2, ion (notMem_compl_iff.mpr hy2), add_zero]
        by_cases h10 : w1 - u = 0
        · have heq : w1 = u := sub_eq_zero.mp h10; rw [heq]
          have hz : p_47 φ u w2 - p_47 φ u w2 - p_47 φ u v + p_47 φ u v = 0 := by ring
          rw [hz, nZ, mZ]
          exact mNN (mNN hKmix_nn (p_108 _ _ _ _)) (by positivity)
        · by_cases h20 : w2 - v = 0
          · have heq : w2 = v := sub_eq_zero.mp h20; rw [heq]
            have hz : p_47 φ w1 v - p_47 φ u v - p_47 φ w1 v + p_47 φ u v = 0 := by ring
            rw [hz, nZ, mZ]
            exact mNN (mNN hKmix_nn (p_108 _ _ _ _)) (by positivity)
          · have hp1 : |w1 - u| ^ (α / 2 - 1) * |w1 - u| = |w1 - u| ^ (α / 2) := by
              calc |w1 - u| ^ (α / 2 - 1) * |w1 - u| = |w1 - u| ^ (α / 2 - 1) * |w1 -
                  u| ^ (1 : ℝ) := by rw [rpow_one]
                _ = |w1 - u| ^ ((α / 2 - 1) + 1) := (rpa (abs_pos.mpr h10) _ _).symm
                _ = |w1 - u| ^ (α / 2) := by congr 1; ring
            have hp2 : |w2 - v| ^ (α / 2 - 1) * |w2 - v| = |w2 - v| ^ (α / 2) := by
              calc |w2 - v| ^ (α / 2 - 1) * |w2 - v| = |w2 - v| ^ (α / 2 - 1) * |w2 -
                  v| ^ (1 : ℝ) := by rw [rpow_one]
                _ = |w2 - v| ^ ((α / 2 - 1) + 1) := (rpa (abs_pos.mpr h20) _ _).symm
                _ = |w2 - v| ^ (α / 2) := by congr 1; ring
            have hmx := hL2 u w1 v w2
            have hKL : L2 ≤ Kmix := le_max_left _ _
            calc boxRiesz t β u v * |w1 - u| ^ (α / 2 - 1) * |w2 - v| ^ (α / 2 - 1) *
                  ‖p_47 φ w1 w2 - p_47 φ u w2 - p_47 φ w1 v + p_47 φ u v‖
                ≤ boxRiesz t β u v * |w1 - u| ^ (α / 2 - 1) * |w2 - v| ^ (α / 2 - 1) *
                    (Kmix * |w1 - u| * |w2 - v|) := by
                  exact mlml (hmx.trans (by gcongr))
                    (mNN (mNN (p_108 _ _ _ _) (by positivity)) (by positivity))
              _ = (Kmix * boxRiesz t β u v) *
                    ((|w1 - u| ^ (α / 2 - 1) * |w1 - u|) *
                      (|w2 - v| ^ (α / 2 - 1) * |w2 - v|)) := by ring
              _ = (Kmix * boxRiesz t β u v) * (|w1 - u| ^ (α / 2) * |w2 - v| ^ (α / 2)) := by
                rw [hp1, hp2]
      · rw [iom hy1, ion (notMem_compl_iff.mpr hy1), add_zero,
          ion hy2, iom (mem_compl hy2), zero_add]
        by_cases h10 : w1 - u = 0
        · have heq : w1 = u := sub_eq_zero.mp h10; rw [heq]
          have hz : p_47 φ u w2 - p_47 φ u w2 - p_47 φ u v + p_47 φ u v = 0 := by ring
          rw [hz, nZ, mZ]
          exact mNN (mNN hKmix_nn (p_108 _ _ _ _)) (by positivity)
        · have hp1 : |w1 - u| ^ (α / 2 - 1) * |w1 - u| = |w1 - u| ^ (α / 2) := by
            calc |w1 - u| ^ (α / 2 - 1) * |w1 - u| = |w1 - u| ^ (α / 2 - 1) * |w1 -
                u| ^ (1 : ℝ) := by rw [rpow_one]
              _ = |w1 - u| ^ ((α / 2 - 1) + 1) := (rpa (abs_pos.mpr h10) _ _).symm
              _ = |w1 - u| ^ (α / 2) := by congr 1; ring
          have hbd : ‖p_47 φ w1 w2 - p_47 φ u w2 - p_47 φ w1 v + p_47 φ u v‖ ≤ Kmix * |w1 - u| := by
            have hr : p_47 φ w1 w2 - p_47 φ u w2 - p_47 φ w1 v + p_47 φ u v =
                (p_47 φ w1 w2 - p_47 φ u w2) - (p_47 φ w1 v - p_47 φ u v) := by ring
            rw [hr]
            calc ‖(p_47 φ w1 w2 - p_47 φ u w2) - (p_47 φ w1 v - p_47 φ u v)‖
                ≤ ‖p_47 φ w1 w2 - p_47 φ u w2‖ + ‖p_47 φ w1 v - p_47 φ u v‖ := norm_sub_le _ _
              _ ≤ L1 * |w1 - u| + L1 * |w1 - u| := add_le_add (hsub1 u w1 w2) (hsub1 u w1 v)
              _ = (2 * L1) * |w1 - u| := by ring
              _ ≤ Kmix * |w1 - u| := mlmr
                  (le_trans (le_max_left _ _) (le_max_right _ _)) (aNN _)
          calc boxRiesz t β u v * |w1 - u| ^ (α / 2 - 1) * |w2 - v| ^ (α / 2 - 1) *
                ‖p_47 φ w1 w2 - p_47 φ u w2 - p_47 φ w1 v + p_47 φ u v‖
              ≤ boxRiesz t β u v * |w1 - u| ^ (α / 2 - 1) * |w2 - v| ^ (α / 2 - 1) *
                (Kmix * |w1 - u|) := by
                exact mlml hbd
                  (mNN (mNN (p_108 _ _ _ _) (by positivity)) (by positivity))
            _ = (Kmix * boxRiesz t β u v) *
              ((|w1 - u| ^ (α / 2 - 1) * |w1 - u|) * |w2 - v| ^ (α / 2 - 1)) := by ring
            _ = (Kmix * boxRiesz t β u v) * (|w1 - u| ^ (α / 2) * |w2 - v| ^ (α / 2 - 1)) := by
              rw [hp1]
      · rw [ion hy1, iom (mem_compl hy1), zero_add,
          iom hy2, ion (notMem_compl_iff.mpr hy2), add_zero]
        by_cases h20 : w2 - v = 0
        · have heq : w2 = v := sub_eq_zero.mp h20; rw [heq]
          have hz : p_47 φ w1 v - p_47 φ u v - p_47 φ w1 v + p_47 φ u v = 0 := by ring
          rw [hz, nZ, mZ]
          exact mNN (mNN hKmix_nn (p_108 _ _ _ _)) (by positivity)
        · have hp2 : |w2 - v| ^ (α / 2 - 1) * |w2 - v| = |w2 - v| ^ (α / 2) := by
            calc |w2 - v| ^ (α / 2 - 1) * |w2 - v| = |w2 - v| ^ (α / 2 - 1) * |w2 -
                v| ^ (1 : ℝ) := by rw [rpow_one]
              _ = |w2 - v| ^ ((α / 2 - 1) + 1) := (rpa (abs_pos.mpr h20) _ _).symm
              _ = |w2 - v| ^ (α / 2) := by congr 1; ring
          have hbd : ‖p_47 φ w1 w2 - p_47 φ u w2 - p_47 φ w1 v + p_47 φ u v‖ ≤ Kmix * |w2 - v| := by
            have hr : p_47 φ w1 w2 - p_47 φ u w2 - p_47 φ w1 v + p_47 φ u v =
                (p_47 φ w1 w2 - p_47 φ w1 v) - (p_47 φ u w2 - p_47 φ u v) := by ring
            rw [hr]
            calc ‖(p_47 φ w1 w2 - p_47 φ w1 v) - (p_47 φ u w2 - p_47 φ u v)‖
                ≤ ‖p_47 φ w1 w2 - p_47 φ w1 v‖ + ‖p_47 φ u w2 - p_47 φ u v‖ := norm_sub_le _ _
              _ ≤ L1 * |w2 - v| + L1 * |w2 - v| := add_le_add (hsub2 w1 v w2) (hsub2 u v w2)
              _ = (2 * L1) * |w2 - v| := by ring
              _ ≤ Kmix * |w2 - v| := mlmr
                  (le_trans (le_max_left _ _) (le_max_right _ _)) (aNN _)
          calc boxRiesz t β u v * |w1 - u| ^ (α / 2 - 1) * |w2 - v| ^ (α / 2 - 1) *
                ‖p_47 φ w1 w2 - p_47 φ u w2 - p_47 φ w1 v + p_47 φ u v‖
              ≤ boxRiesz t β u v * |w1 - u| ^ (α / 2 - 1) * |w2 - v| ^ (α / 2 - 1) *
                (Kmix * |w2 - v|) := by
                exact mlml hbd
                  (mNN (mNN (p_108 _ _ _ _) (by positivity)) (by positivity))
            _ = (Kmix * boxRiesz t β u v) * (|w1 - u| ^ (α / 2 - 1) *
              (|w2 - v| ^ (α / 2 - 1) * |w2 - v|)) := by ring
            _ = (Kmix * boxRiesz t β u v) * (|w1 - u| ^ (α / 2 - 1) * |w2 - v| ^ (α / 2)) := by
              rw [hp2]
      · rw [ion hy1, iom (mem_compl hy1), zero_add,
          ion hy2, iom (mem_compl hy2), zero_add]
        have hbd : ‖p_47 φ w1 w2 - p_47 φ u w2 - p_47 φ w1 v + p_47 φ u v‖ ≤ Kmix := by
          have h4M : ‖p_47 φ w1 w2 - p_47 φ u w2 - p_47 φ w1 v + p_47 φ u v‖ ≤ 4 * M := by
            calc ‖p_47 φ w1 w2 - p_47 φ u w2 - p_47 φ w1 v + p_47 φ u v‖
                ≤ ‖p_47 φ w1 w2 - p_47 φ u w2 - p_47 φ w1 v‖ + ‖p_47 φ u v‖ := norm_add_le _ _
              _ ≤ (‖p_47 φ w1 w2 - p_47 φ u w2‖ + ‖p_47 φ w1 v‖) + ‖p_47 φ u v‖ := by
                gcongr; exact norm_sub_le _ _
              _ ≤ ((‖p_47 φ w1 w2‖ + ‖p_47 φ u w2‖) + ‖p_47 φ w1 v‖) + ‖p_47 φ u v‖ := by
                gcongr; exact norm_sub_le _ _
              _ ≤ ((M + M) + M) + M := by gcongr <;> exact hM _ _
              _ = 4 * M := by ring
          exact h4M.trans (le_trans (le_max_right _ _) (le_max_right _ _))
        calc boxRiesz t β u v * |w1 - u| ^ (α / 2 - 1) * |w2 - v| ^ (α / 2 - 1) *
              ‖p_47 φ w1 w2 - p_47 φ u w2 - p_47 φ w1 v + p_47 φ u v‖
            ≤ boxRiesz t β u v * |w1 - u| ^ (α / 2 - 1) * |w2 - v| ^ (α / 2 - 1) * Kmix := by
              exact mlml hbd
                (mNN (mNN (p_108 _ _ _ _) (by positivity)) (by positivity))
          _ = (Kmix * boxRiesz t β u v) * (|w1 - u| ^ (α / 2 - 1) * |w2 - v| ^ (α / 2 - 1)) := by
            ring
    rw [iPI hmL.aestronglyMeasurable]
    refine ⟨eo fun ⟨u, v⟩ => ?_, ?_⟩
    · have hdom := ((hη_int.comp_sub_right u).mul_prod (hη_int.comp_sub_right v)).const_mul (Kmix *
        boxRiesz t β u v)
      exact hdom.mono' (hmL.comp (mc.prodMk measurable_id)).aestronglyMeasurable
        (eo fun ⟨w1, w2⟩ => hptL u v w1 w2)
    · refine ((p_109 ht hβ0).const_mul (Kmix * Iη ^ 2)).mono'
        hmL.norm.stronglyMeasurable.integral_prod_right.aestronglyMeasurable
        (eo fun ⟨u, v⟩ => ?_)
      rw [nON (iNN (fun _ => nNN _))]
      have hdom := ((hη_int.comp_sub_right u).mul_prod (hη_int.comp_sub_right v)).const_mul (Kmix *
        boxRiesz t β u v)
      have hint_s : Integrable (fun q : ℝ × ℝ => ‖FLHS ((u, v), q)‖) (volume.prod volume) :=
        (hdom.mono' (hmL.comp (mc.prodMk measurable_id)).aestronglyMeasurable
          (eo fun ⟨w1, w2⟩ => hptL u v w1 w2)).norm
      calc ∫ q : ℝ × ℝ, ‖FLHS ((u, v), q)‖ ∂(volume.prod volume)
          ≤ ∫ q : ℝ × ℝ,
            (Kmix * boxRiesz t β u v) * (η (q.1 - u) * η (q.2 - v)) ∂(volume.prod volume) :=
            iMA hint_s hdom (eo fun ⟨w1, w2⟩ => hptL u v w1 w2)
        _ = Kmix * Iη ^ 2 * boxRiesz t β u v := by
            rw [icm,
              iPM (f := fun w1 => η (w1 - u)) (g := fun w2 => η (w2 - v)),
              integral_sub_right_eq_self, integral_sub_right_eq_self]; dsimp only [Iη]; ring
  have hFRHS_int : Integrable FRHS μ4 := by
    obtain ⟨CR, hCR_nn, hCR⟩ := p_115 ht hα1 hα0 hβ0 hβ1 hαβ hφ_cpt hφ_sub
    have hmR : Measurable FRHS := by
      have hb := p_107 t β
      have hd : Measurable (fun z : (ℝ × ℝ) × (ℝ × ℝ) => p_105 t β z.2.1 z.2.2 z.1.1 z.1.2) :=
        (((hb.comp mf).sub
          (hb.comp ((mf.comp ms).prodMk (ms.comp mf)))).sub
          (hb.comp ((mf.comp mf).prodMk (ms.comp ms)))).add
          (hb.comp ms)
      have h2 : Measurable (fun z : (ℝ × ℝ) × (ℝ × ℝ) => |z.1.1 - z.2.1| ^ (α / 2 - 1)) :=
        ((mf.comp mf).sub (mf.comp ms)).abs.pow_const _
      have h3 : Measurable (fun z : (ℝ × ℝ) × (ℝ × ℝ) => |z.1.2 - z.2.2| ^ (α / 2 - 1)) :=
        ((ms.comp mf).sub (ms.comp ms)).abs.pow_const _
      exact (cM.comp ((hd.mul h2).mul h3)).mul
        ((p_70 hφ_sm).comp ms)
    rw [integrable_prod_iff' hmR.aestronglyMeasurable]
    refine ⟨eo fun ⟨w1, w2⟩ => ?_, ?_⟩
    · by_cases hw : p_1.symm (w1, w2) ∈ tsupport φ
      · have h0 : (p_1.symm (w1, w2)) 0 = w1 := rfl
        have h1' : (p_1.symm (w1, w2)) 1 = w2 := rfl
        have h1 := (hCR (p_1.symm (w1, w2)) hw).1
        simp only [h0, h1'] at h1
        refine (h1.const_mul ‖p_47 φ w1 w2‖).mono'
          (hmR.comp (measurable_id.prodMk mc)).aestronglyMeasurable
          (eo fun ⟨u, v⟩ => ?_)
        dsimp only [FRHS]
        rw [nM, cnr, nea, abs_mul, abs_mul,
          abs_of_nonneg (rpn (aNN _) _),
          abs_of_nonneg (rpn (aNN _) _), mul_comm]
      · have hz : p_47 φ w1 w2 = 0 := by
          dsimp only [p_47]; rw [image_eq_zero_of_notMem_tsupport hw, oZ]
        have hfun : (fun p : ℝ × ℝ => FRHS (p, (w1, w2))) = 0 := by
          ext ⟨u, v⟩; dsimp only [FRHS]; rw [hz, mZ]; rfl
        rw [hfun]; exact integrable_zero _ _ _
    · have h1 : Integrable ((Icc (-R) R).indicator (fun _ => (1 : ℝ))) volume :=
        (iOC (by rw [volume_Icc]; exact eLT.ne)).integrable_indicator
          mIcc
      refine ((h1.mul_prod h1).const_mul (M * CR)).mono'
        hmR.norm.stronglyMeasurable.integral_prod_left.aestronglyMeasurable (eo fun ⟨w1, w2⟩ => ?_)
      rw [nON (iNN (fun _ => nNN _))]
      by_cases hw : p_1.symm (w1, w2) ∈ tsupport φ
      · have h0 : (p_1.symm (w1, w2)) 0 = w1 := rfl
        have h1' : (p_1.symm (w1, w2)) 1 = w2 := rfl
        have hCRw := hCR (p_1.symm (w1, w2)) hw
        simp only [h0, h1'] at hCRw
        by_cases hw1 : w1 ∈ Icc (-R) R
        · by_cases hw2 : w2 ∈ Icc (-R) R
          · rw [iom hw1, iom hw2, one_mul, mul_one]
            have hcongr : ∫ p : ℝ × ℝ, ‖FRHS (p, (w1, w2))‖ ∂(volume.prod volume) =
                ‖p_47 φ w1 w2‖ * ∫ p : ℝ × ℝ, |p_105 t β w1 w2 p.1 p.2| * |p.1 - w1| ^ (α / 2 - 1) *
                  |p.2 - w2| ^ (α / 2 - 1) ∂(volume.prod volume) := by
              rw [← icm]
              refine ica (eo fun ⟨u, v⟩ => ?_)
              dsimp only [FRHS]
              rw [nM, cnr, nea, abs_mul, abs_mul,
                abs_of_nonneg (rpn (aNN _) _),
                abs_of_nonneg (rpn (aNN _) _), mul_comm]
            rw [hcongr]
            exact mul_le_mul (hM w1 w2) hCRw.2 (iNN (fun _ => by positivity)) hM_nn
          · have hgt : R < |w2| := by
              rw [mem_Icc] at hw2; by_contra hle; push Not at hle; exact hw2 (abs_le.mp hle)
            have hz : ∀ p : ℝ × ℝ, ‖FRHS (p, (w1, w2))‖ = 0 := fun p => by
              dsimp only [FRHS]; rw [hsupp w1 w2 (Or.inr hgt), mZ, nZ]
            simp only [hz, iZr, ion hw2, mZ, le_refl]
        · have hgt : R < |w1| := by
            rw [mem_Icc] at hw1; by_contra hle; push Not at hle; exact hw1 (abs_le.mp hle)
          have hz : ∀ p : ℝ × ℝ, ‖FRHS (p, (w1, w2))‖ = 0 := fun p => by
            dsimp only [FRHS]; rw [hsupp w1 w2 (Or.inl hgt), mZ, nZ]
          simp only [hz, iZr, ion hw1, zM, mZ, le_refl]
      · have hz : ∀ p : ℝ × ℝ, ‖FRHS (p, (w1, w2))‖ = 0 := fun p => by
          dsimp only [FRHS, p_47]; rw [image_eq_zero_of_notMem_tsupport hw, oZ, mZ, nZ]
        simp only [hz, iZr]
        exact mNN (mNN hM_nn hCR_nn) (mNN (inn (fun _ _ => zL1) _)
          (inn (fun _ _ => zL1) _))
  have hEQ : ∫ z, FLHS z ∂μ4 = ∫ z, FRHS z ∂μ4 := by
    set S : ℕ → Set ((ℝ × ℝ) × (ℝ × ℝ)) := fun n =>
      {z | ((n : ℝ) + 1)⁻¹ < |z.1.1 - z.2.1| ∧ ((n : ℝ) + 1)⁻¹ < |z.1.2 - z.2.2|}
    have hSm : ∀ n : ℕ, MeasurableSet (S n) := fun n => by
      dsimp only [S]; rw [ofPred_and]
      exact (measurableSet_lt mc ((mf.comp mf).sub
          (mf.comp ms)).abs).inter
        (measurableSet_lt mc ((ms.comp mf).sub
          (ms.comp ms)).abs)
    have hae_ne : ∀ᵐ z : (ℝ × ℝ) × (ℝ × ℝ) ∂μ4, z.1.1 ≠ z.2.1 ∧ z.1.2 ≠ z.2.2 := by
      have h1 : ∀ᵐ z : (ℝ × ℝ) × (ℝ × ℝ) ∂μ4, z.1.1 ≠ z.2.1 := by
        have hm : MeasurableSet {z : (ℝ × ℝ) × (ℝ × ℝ) | z.1.1 = z.2.1} :=
          measurableSet_eq_fun (mf.comp mf) (mf.comp ms)
        rw [ae_iff]
        have hcomp : {z : (ℝ × ℝ) × (ℝ × ℝ) | ¬z.1.1 ≠ z.2.1} = {z | z.1.1 = z.2.1} := by
          ext z; simp
        rw [hcomp, Measure.prod_apply hm]
        have hslice : ∀ p : ℝ × ℝ,
          (volume.prod volume) (Prod.mk p ⁻¹' {z | z.1.1 = z.2.1}) = 0 := fun ⟨u, v⟩ => by
          have : Prod.mk (u,
            v) ⁻¹' {z : (ℝ × ℝ) × (ℝ × ℝ) | z.1.1 = z.2.1} = ({u} : Set ℝ) ×ˢ univ := by
            ext ⟨w1, w2⟩; simp [eq_comm]
          rw [this, Measure.prod_prod, measure_singleton, zM]
        simp_rw [hslice]; simp
      have h2 : ∀ᵐ z : (ℝ × ℝ) × (ℝ × ℝ) ∂μ4, z.1.2 ≠ z.2.2 := by
        have hm : MeasurableSet {z : (ℝ × ℝ) × (ℝ × ℝ) | z.1.2 = z.2.2} :=
          measurableSet_eq_fun (ms.comp mf) (ms.comp ms)
        rw [ae_iff]
        have hcomp : {z : (ℝ × ℝ) × (ℝ × ℝ) | ¬z.1.2 ≠ z.2.2} = {z | z.1.2 = z.2.2} := by
          ext z; simp
        rw [hcomp, Measure.prod_apply hm]
        have hslice : ∀ p : ℝ × ℝ,
          (volume.prod volume) (Prod.mk p ⁻¹' {z | z.1.2 = z.2.2}) = 0 := fun ⟨u, v⟩ => by
          have : Prod.mk (u,
            v) ⁻¹' {z : (ℝ × ℝ) × (ℝ × ℝ) | z.1.2 = z.2.2} = univ ×ˢ ({v} : Set ℝ) := by
            ext ⟨w1, w2⟩; simp [eq_comm]
          rw [this, Measure.prod_prod, measure_singleton, mZ]
        simp_rw [hslice]; simp
      exact h1.and h2
    have htend : ∀ (F : (ℝ × ℝ) × (ℝ × ℝ) → ℂ), Integrable F μ4 →
        Tendsto (fun n : ℕ => ∫ z in S n, F z ∂μ4) atTop (𝓝 (∫ z, F z ∂μ4)) := by
      intro F hF
      simp_rw [← iInd (hSm _)]
      refine tendsto_integral_of_dominated_convergence (fun z => ‖F z‖)
        (fun n => hF.aestronglyMeasurable.indicator (hSm n)) hF.norm
        (fun n => eo fun z => by
          by_cases h : z ∈ S n
          · rw [iom h]
          · rw [ion h, nZ]; exact nNN _) ?_
      filter_upwards [hae_ne] with z ⟨h1, h2⟩
      have hd1 : 0 < |z.1.1 - z.2.1| := abs_pos.mpr (sub_ne_zero.mpr h1)
      have hd2 : 0 < |z.1.2 - z.2.2| := abs_pos.mpr (sub_ne_zero.mpr h2)
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt (lt_min hd1 hd2)
      refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨N, fun n hn => ?_⟩)
      have hlt : ((n : ℝ) + 1)⁻¹ < min |z.1.1 - z.2.1| |z.1.2 - z.2.2| := by
        have hle : ((n : ℝ) + 1)⁻¹ ≤ ((N : ℝ) + 1)⁻¹ :=
          inv_anti₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right hn 1)
        rw [one_div] at hN; exact lt_of_le_of_lt hle hN
      have hmem : z ∈ S n := ⟨lt_of_lt_of_le hlt (min_le_left _ _),
        lt_of_lt_of_le hlt (min_le_right _ _)⟩
      dsimp only; rw [iom hmem]
    have hL := htend FLHS hFLHS_int
    have hR := htend FRHS hFRHS_int
    have heq_n : (fun n : ℕ => ∫ z in S n, FLHS z ∂μ4) = (fun n : ℕ => ∫ z in S n, FRHS z ∂μ4) := by
      ext n; exact p_127 ht hα1 hα0 hβ0 (by positivity) hφ_sm hφ_cpt
    rw [heq_n] at hL
    exact tendsto_nhds_unique hL hR
  have hLHS_id : ∫ ξ : ℝ, ((|ξ| ^ (β - 1) : ℝ) : ℂ) * p_50 t α φ ξ =
      (((rieszConst (α / 2)) ^ 2 : ℝ) : ℂ) * ∫ z, FLHS z ∂μ4 := by
    have hkc := p_74 hα1 (by linarith) hφ_sm hφ_cpt
    obtain ⟨⟨K0, hK0_nn, hK0⟩, _⟩ := p_75 hα1 (by linarith) hφ_sm hφ_cpt
    have hprod_ξv : Integrable (fun q : ℝ × ℝ =>
        ((|q.1| ^ (β - 1) : ℝ) : ℂ) *
          ((Ioo 0 t).indicator (fun _ => (1 : ℂ)) (q.2 + q.1) *
           (Ioo 0 t).indicator (fun _ => (1 : ℂ)) q.2 * p_49 α φ (q.2 + q.1) q.2))
        (volume.prod volume) := by
      have h1 : Integrable ((Icc (-t) t).indicator (fun ξ : ℝ => |ξ| ^ (β - 1))) volume :=
        (p_10 (p := β - 1) (R := t) (by linarith) ht.le).integrable_indicator
          mIcc
      have h2 : Integrable ((Ioo 0 t).indicator (fun _ => (1 : ℝ))) volume :=
        (iOC (by rw [volume_Ioo]; exact eLT.ne)).integrable_indicator
          mIoo
      have hm : AESM (fun q : ℝ × ℝ =>
          ((|q.1| ^ (β - 1) : ℝ) : ℂ) *
            ((Ioo 0 t).indicator (fun _ => (1 : ℂ)) (q.2 + q.1) *
             (Ioo 0 t).indicator (fun _ => (1 : ℂ)) q.2 * p_49 α φ (q.2 + q.1) q.2))
          (volume.prod volume) := by
        have hm0 : Measurable (fun q : ℝ × ℝ => ((|q.1| ^ (β - 1) : ℝ) : ℂ)) :=
          cM.comp (mf.abs.pow_const _)
        have hm1 : Measurable (fun q : ℝ × ℝ => (Ioo 0 t).indicator (fun _ =>
          (1 : ℂ)) (q.2 + q.1)) :=
          (mc.indicator mIoo).comp (ms.add mf)
        have hm2 : Measurable (fun q : ℝ × ℝ => (Ioo 0 t).indicator (fun _ => (1 : ℂ)) q.2) :=
          (mc.indicator mIoo).comp ms
        exact hm0.aestronglyMeasurable.mul ((hm1.mul hm2).aestronglyMeasurable.mul
          (hkc.comp ((continuous_snd.add continuous_fst).prodMk
            continuous_snd)).aestronglyMeasurable)
      refine ((h1.mul_prod h2).const_mul K0).mono' hm (eo fun ⟨ξ, v⟩ => ?_)
      dsimp only
      by_cases hv : v ∈ Ioo 0 t
      · by_cases hvξ : v + ξ ∈ Ioo 0 t
        · have hξ : ξ ∈ Icc (-t) t := ⟨by linarith [hv.2, hvξ.1], by linarith [hv.1, hvξ.2]⟩
          rw [iom hvξ, iom hv, iom hξ,
            iom hv, one_mul, one_mul, mul_one, nM, cnr,
            nON (by positivity), mul_comm K0]
          exact mlml (hK0 (v + ξ) v) (by positivity)
        · rw [ion hvξ, zM, zM, mZ, nZ]
          exact mNN hK0_nn (mNN (inn (fun _ _ => by positivity) _)
            (inn (fun _ _ => zL1) _))
      · rw [ion hv, mZ, zM, mZ, nZ]
        exact mNN hK0_nn (mNN (inn (fun _ _ => by positivity) _)
          (inn (fun _ _ => zL1) _))
    have hbox_k_int : Integrable (fun p : ℝ × ℝ =>
      ((boxRiesz t β p.1 p.2 : ℝ) : ℂ) * p_49 α φ p.1 p.2)
        (volume.prod volume) := by
      refine ((p_109 ht hβ0).const_mul K0).mono'
        ((cM.comp (p_107 t β)).aestronglyMeasurable.mul
          hkc.aestronglyMeasurable) (eo fun ⟨u, v⟩ => ?_)
      dsimp only
      rw [nM, cnr, nON (p_108 t β u v), mul_comm K0]
      exact mlml (hK0 u v) (p_108 t β u v)
    have hpull : ∫ ξ : ℝ, ((|ξ| ^ (β - 1) : ℝ) : ℂ) * p_50 t α φ ξ =
        ∫ ξ : ℝ, ∫ v : ℝ, ((|ξ| ^ (β - 1) : ℝ) : ℂ) *
          ((Ioo 0 t).indicator (fun _ => (1 : ℂ)) (v + ξ) *
           (Ioo 0 t).indicator (fun _ => (1 : ℂ)) v * p_49 α φ (v + ξ) v) := by
      refine ica (eo fun ξ => ?_)
      dsimp only [p_50]; rw [icm]
    rw [hpull, iIS hprod_ξv]
    have hto_uv : ∫ v : ℝ, ∫ ξ : ℝ, ((|ξ| ^ (β - 1) : ℝ) : ℂ) *
          ((Ioo 0 t).indicator (fun _ => (1 : ℂ)) (v + ξ) *
           (Ioo 0 t).indicator (fun _ => (1 : ℂ)) v * p_49 α φ (v + ξ) v) =
        ∫ v : ℝ, ∫ u : ℝ, ((boxRiesz t β u v : ℝ) : ℂ) * p_49 α φ u v := by
      refine ica (eo fun v => ?_)
      dsimp only
      rw [← integral_add_left_eq_self (μ := (volume : Measure ℝ))
        (fun u : ℝ => ((boxRiesz t β u v : ℝ) : ℂ) * p_49 α φ u v) v]
      refine ica (eo fun ξ => ?_)
      dsimp only [boxRiesz]
      by_cases hv : v ∈ Ioo 0 t
      · by_cases hvξ : v + ξ ∈ Ioo 0 t
        · rw [iom hvξ, iom hv, if_pos ⟨hvξ, hv⟩,
            show v + ξ - v = ξ by ring, one_mul, one_mul]
        · rw [ion hvξ, if_neg (fun h => hvξ h.1), zM, zM,
            mZ, oZ, zM]
      · rw [ion hv, if_neg (fun h => hv h.2), mZ, zM,
          mZ, oZ, zM]
    rw [hto_uv, ← iIS hbox_k_int, ← integral_prod _ hbox_k_int,
      integral_prod _ hFLHS_int, ← icm]
    refine ica ?_
    have hae := ((iPI hFLHS_int.aestronglyMeasurable).mp hFLHS_int).1
    filter_upwards [hae] with ⟨u, v⟩ hFL_uv
    dsimp only
    by_cases huv : u ∈ Ioo 0 t ∧ v ∈ Ioo 0 t
    · have hne : ((boxRiesz t β u v : ℝ) : ℂ) ≠ 0 ∨ u = v := by
        by_cases he : u = v
        · exact Or.inr he
        · left; dsimp only [boxRiesz]; rw [if_pos huv]
          exact_mod_cast (rpp (abs_pos.mpr (sub_ne_zero.mpr he)) (β - 1)).ne'
      rcases hne with hne | heq
      · have hI_q : Integrable (fun q : ℝ × ℝ =>
            ((|u - q.1| ^ (α / 2 - 1) * |v - q.2| ^ (α / 2 - 1) : ℝ) : ℂ) *
              (p_47 φ q.1 q.2 - p_47 φ u q.2 - p_47 φ q.1 v +
                p_47 φ u v)) (volume.prod volume) := by
          have hrew : (fun q : ℝ × ℝ => FLHS ((u, v), q)) = fun q : ℝ × ℝ =>
              ((boxRiesz t β u v : ℝ) : ℂ) *
                (((|u - q.1| ^ (α / 2 - 1) * |v - q.2| ^ (α / 2 - 1) : ℝ) : ℂ) *
                  (p_47 φ q.1 q.2 - p_47 φ u q.2 - p_47 φ q.1 v + p_47 φ u v)) := by
            ext ⟨w1, w2⟩; dsimp only [FLHS]; push_cast; ring
          rw [hrew] at hFL_uv
          exact (hFL_uv.const_mul ((boxRiesz t β u v : ℝ) : ℂ)⁻¹).congr
            (eo fun q => by dsimp only; rw [inv_mul_cancel_left₀ hne])
        have h1 : ∀ q : ℝ × ℝ, FLHS ((u, v), q) = ((boxRiesz t β u v : ℝ) : ℂ) *
            (((|u - q.1| ^ (α / 2 - 1) * |v - q.2| ^ (α / 2 - 1) : ℝ) : ℂ) *
              (p_47 φ q.1 q.2 - p_47 φ u q.2 - p_47 φ q.1 v + p_47 φ u v)) := fun ⟨w1, w2⟩ => by
          dsimp only [FLHS]; push_cast; ring
        simp_rw [h1, icm, integral_prod _ hI_q,
          p_91 hα1 hα0 hφ_sm hφ_cpt u v]; ring
      · subst heq
        have hbz : boxRiesz t β u u = 0 := by
          dsimp only [boxRiesz]; rw [if_pos huv, sub_self, abs_zero, zero_rpow (by linarith)]
        have hz : ∀ q : ℝ × ℝ, FLHS ((u, u), q) = 0 := fun q => by
          dsimp only [FLHS]; rw [hbz, zM, zM, oZ, zM]
        simp only [hbz, hz, oZ, zM, iZr, mZ]
    · have hbz : boxRiesz t β u v = 0 := by dsimp only [boxRiesz]; rw [if_neg huv]
      have hz : ∀ q : ℝ × ℝ, FLHS ((u, v), q) = 0 := fun q => by
        dsimp only [FLHS]; rw [hbz, zM, zM, oZ, zM]
      simp only [hbz, hz, oZ, zM, iZr, mZ]
  have hRHS_id : ∫ z, FRHS z ∂μ4 =
      ∫ w1 : ℝ, ∫ w2 : ℝ,
        ((∫ u : ℝ, ∫ v : ℝ,
            p_105 t β w1 w2 u v * |u - w1| ^ (α / 2 - 1) * |v - w2| ^ (α / 2 - 1) : ℝ) : ℂ) *
          p_47 φ w1 w2 := by
    rw [integral_prod_symm _ hFRHS_int, integral_prod _ hFRHS_int.integral_prod_right]
    refine ica (eo fun w1 => ?_)
    refine ica (eo fun w2 => ?_)
    dsimp only [FRHS]
    rw [integral_mul_const]
    have hof : (∫ p : ℝ × ℝ, ((p_105 t β w1 w2 p.1 p.2 * |p.1 - w1| ^ (α / 2 - 1) *
          |p.2 - w2| ^ (α / 2 - 1) : ℝ) : ℂ) ∂(volume.prod volume)) =
        ((∫ p : ℝ × ℝ, p_105 t β w1 w2 p.1 p.2 * |p.1 - w1| ^ (α / 2 - 1) *
          |p.2 - w2| ^ (α / 2 - 1) ∂(volume.prod volume) : ℝ) : ℂ) := integral_ofReal
    rw [hof]
    by_cases hw : p_1.symm (w1, w2) ∈ tsupport φ
    · obtain ⟨_, _, hCR⟩ := p_115 ht hα1 hα0 hβ0 hβ1 hαβ hφ_cpt hφ_sub
      have h0 : (p_1.symm (w1, w2)) 0 = w1 := rfl
      have h1' : (p_1.symm (w1, w2)) 1 = w2 := rfl
      have hI := (hCR (p_1.symm (w1, w2)) hw).1
      simp only [h0, h1'] at hI
      have hI_raw : Integrable (fun p : ℝ × ℝ =>
          p_105 t β w1 w2 p.1 p.2 * |p.1 - w1| ^ (α / 2 - 1) * |p.2 - w2| ^ (α / 2 - 1))
          (volume.prod volume) := by
        have hb := p_107 t β
        have hd : Measurable (fun p : ℝ × ℝ => p_105 t β w1 w2 p.1 p.2) :=
          (((hb.sub (hb.comp (mc.prodMk ms))).sub
            (hb.comp (mf.prodMk mc))).add mc)
        have hm : Measurable (fun p : ℝ × ℝ =>
            p_105 t β w1 w2 p.1 p.2 * |p.1 - w1| ^ (α / 2 - 1) * |p.2 - w2| ^ (α / 2 - 1)) :=
          (hd.mul ((mf.sub mc).abs.pow_const _)).mul
            ((ms.sub mc).abs.pow_const _)
        refine hI.mono' hm.aestronglyMeasurable (eo fun ⟨u, v⟩ => ?_)
        dsimp only
        rw [nea, abs_mul, abs_mul,
          abs_of_nonneg (rpn (aNN _) _),
          abs_of_nonneg (rpn (aNN _) _)]
      rw [integral_prod _ hI_raw]
    · dsimp only [p_47]; rw [image_eq_zero_of_notMem_tsupport hw, oZ, mZ, mZ]
  rw [hLHS_id, hEQ, hRHS_id]
lemma p_129 {t α β : ℝ} (ht : 0 < t)
    (hα1 : -1 / 2 < α) (hα0 : α < 0) (hβ0 : 0 < β) (hβ2 : β < 1) (hαβ : 1 / 2 < α + β)
    {K : Set E2} (hK : IsCompact K) (hKsub : K ⊆ p_57 t) :
    ∃ C : ℝ, ∀ w ∈ K,
      |(rieszConst (α / 2)) ^ 2 * rieszConst β *
        ∫ u : ℝ, ∫ v : ℝ,
          (boxRiesz t β u v - boxRiesz t β (w 0) v - boxRiesz t β u (w 1) +
            boxRiesz t β (w 0) (w 1)) *
          |u - w 0| ^ (α / 2 - 1) * |v - w 1| ^ (α / 2 - 1)| ≤ C := by
  obtain ⟨C, _, hC⟩ := p_115 ht hα1 hα0 hβ0 hβ2 hαβ hK hKsub
  refine ⟨|(rieszConst (α / 2)) ^ 2 * rieszConst β| * C, fun w hw => ?_⟩
  rw [abs_mul]; refine mlml ?_ (aNN _)
  have hI := (hC w hw).1
  have hI_raw : Integrable (fun p : ℝ × ℝ =>
      p_105 t β (w 0) (w 1) p.1 p.2 * |p.1 - w 0| ^ (α / 2 - 1) * |p.2 - w 1| ^ (α / 2 - 1))
      (volume.prod volume) := by
    have hb := p_107 t β
    have hd : Measurable (fun p : ℝ × ℝ => p_105 t β (w 0) (w 1) p.1 p.2) :=
      (((hb.sub (hb.comp (mc.prodMk ms))).sub
        (hb.comp (mf.prodMk mc))).add mc)
    have hm : Measurable (fun p : ℝ × ℝ =>
        p_105 t β (w 0) (w 1) p.1 p.2 * |p.1 - w 0| ^ (α / 2 - 1) * |p.2 - w 1| ^ (α / 2 - 1)) :=
      (hd.mul ((mf.sub mc).abs.pow_const _)).mul
        ((ms.sub mc).abs.pow_const _)
    refine hI.mono' hm.aestronglyMeasurable (eo fun ⟨u, v⟩ => ?_)
    dsimp only
    rw [nea, abs_mul, abs_mul,
      abs_of_nonneg (rpn (aNN _) _),
      abs_of_nonneg (rpn (aNN _) _)]
  have hrew : (∫ u : ℝ, ∫ v : ℝ, (boxRiesz t β u v - boxRiesz t β (w 0) v -
        boxRiesz t β u (w 1) + boxRiesz t β (w 0) (w 1)) *
        |u - w 0| ^ (α / 2 - 1) * |v - w 1| ^ (α / 2 - 1)) =
      ∫ p : ℝ × ℝ, p_105 t β (w 0) (w 1) p.1 p.2 * |p.1 - w 0| ^ (α / 2 - 1) *
        |p.2 - w 1| ^ (α / 2 - 1) ∂(volume.prod volume) := (integral_prod _ hI_raw).symm
  rw [hrew]
  refine ((nea _).symm.trans_le (norm_integral_le_integral_norm _)).trans ?_
  have hcongr : ∫ p : ℝ × ℝ, ‖p_105 t β (w 0) (w 1) p.1 p.2 * |p.1 - w 0| ^ (α / 2 - 1) *
        |p.2 - w 1| ^ (α / 2 - 1)‖ ∂(volume.prod volume) =
      ∫ p : ℝ × ℝ, |p_105 t β (w 0) (w 1) p.1 p.2| * |p.1 - w 0| ^ (α / 2 - 1) *
        |p.2 - w 1| ^ (α / 2 - 1) ∂(volume.prod volume) := by
    refine ica (eo fun ⟨u, v⟩ => ?_)
    dsimp only
    rw [nea, abs_mul, abs_mul,
      abs_of_nonneg (rpn (aNN _) _),
      abs_of_nonneg (rpn (aNN _) _)]
  rw [hcongr]; exact (hC w hw).2
lemma explicitFourier_locallyIntegrableOn {t α β : ℝ} (ht : 0 < t)
    (hα1 : -1 / 2 < α) (hα2 : α < 1) (hβ1 : -1 / 2 < β) (hβ2 : β < 1) (hαβ : 1 / 2 < α + β) :
    LIO (fun w : E2 => (explicitFourier t α β w : ℂ)) (p_57 t) volume := by
  refine p_93 (p_126 t α β) ?_
  intro K hK hKsub
  dsimp only [explicitFourier]
  by_cases h1 : 0 < α ∧ 0 < β
  · simp only [if_pos h1]
    obtain ⟨C, _, hC⟩ := p_101 ht h1.1 hα2 h1.2 hβ2 hK hKsub
    refine ⟨|(rieszConst (α / 2)) ^ 2 * rieszConst β| * C, fun w hw => ?_⟩
    rw [abs_mul]; exact mlml (hC w hw).2.2 (aNN _)
  · simp only [if_neg h1]
    by_cases h2 : 0 < α ∧ β = 0
    · simp only [if_pos h2]
      obtain ⟨δ, hδ, hsep⟩ := p_58 hK hKsub
      obtain ⟨RK, hRK, hRKbd⟩ := p_95 hK
      set Iα : ℝ := ∫ y in Icc (-(t + RK)) (t + RK), |y| ^ (α / 2 - 1)
      refine ⟨|2 * π * (rieszConst (α / 2)) ^ 2| * (2 * (δ / 2) ^ (α / 2 - 1) * Iα), fun w hw => ?_⟩
      rw [abs_mul]
      have hpsi := (p_102 ht h2.1 hα2 hRK hδ (hsep w hw).1 (hRKbd w hw)).2.1
      have heq : ∫ u in Ioo 0 t, |u - w 0| ^ (α / 2 - 1) * |u - w 1| ^ (α / 2 - 1) =
          psiKernel t α (w 0) (w 1) 0 := by
        dsimp only [psiKernel]; simp_rw [add_zero]; rw [← iInd mIoo]
        refine ica (eo fun u => ?_)
        dsimp only
        by_cases hu : u ∈ Ioo 0 t
        · rw [iom hu, iom hu, iom hu]
        · rw [ion hu, ion hu, ion hu, zM]
      rw [heq]; exact mlml hpsi (aNN _)
    · simp only [if_neg h2]
      by_cases h3 : α = 0 ∧ 0 < β
      · simp only [if_pos h3]
        obtain ⟨δ, hδ, hsep⟩ := p_58 hK hKsub
        refine ⟨|(2 * π) ^ 2 * rieszConst β| * δ ^ (β - 1), fun w hw => ?_⟩
        rw [abs_mul]; refine mlml ?_ (aNN _)
        rw [abs_of_nonneg (p_108 t β (w 0) (w 1))]
        dsimp only [boxRiesz]; split_ifs
        · exact rpl hδ (hsep w hw).1 (by linarith)
        · positivity
      · simp only [if_neg h3]
        by_cases h4 : 0 < α ∧ β < 0
        · simp only [if_pos h4]
          obtain ⟨C, _, hC⟩ := p_104 ht h4.1 hα2 hβ1 h4.2 hαβ hK hKsub
          refine ⟨|(rieszConst (α / 2)) ^ 2 * rieszConst β| * C, fun w hw => ?_⟩
          rw [abs_mul]; refine mlml ?_ (aNN _)
          have hle : |∫ ξ : ℝ,
            (psiKernel t α (w 0) (w 1) ξ - psiKernel t α (w 0) (w 1) 0) * |ξ| ^ (β - 1)| ≤
              ∫ ξ : ℝ, |ξ| ^ (β - 1) * |psiKernel t α (w 0) (w 1) ξ -
                psiKernel t α (w 0) (w 1) 0| := by
            refine ((nea _).symm.trans_le (norm_integral_le_integral_norm _)).trans_eq ?_
            refine ica (eo fun ξ => ?_)
            dsimp only
            rw [nea, abs_mul, abs_of_nonneg (rpn (aNN ξ) (β - 1)), mul_comm]
          exact hle.trans (hC w hw).2
        · simp only [if_neg h4]
          have hα0 : α < 0 := by
            by_contra hge; push Not at hge
            rcases lt_or_eq_of_le hge with hpos | rfl
            · rcases lt_trichotomy β 0 with hb | rfl | hb
              · exact h4 ⟨hpos, hb⟩
              · exact h2 ⟨hpos, rfl⟩
              · exact h1 ⟨hpos, hb⟩
            · exact h3 ⟨rfl, by linarith⟩
          exact p_129 ht hα1 hα0 (by linarith) hβ2 hαβ hK hKsub
lemma p_131 {t α β : ℝ} (ht : 0 < t)
    (hα1 : -1 / 2 < α) (hα2 : α < 1) (hβ2 : β < 1) (h1 : 0 < α ∧ 0 < β)
    {φ : E2 → ℝ} (hφ_sm : ContDiff ℝ (⊤ : ℕ∞) φ) (hφ_cpt : HCS φ)
    (hφ_sub : tsupport φ ⊆ p_57 t) :
    ∫ u : ℝ, ((|u| ^ (-β) : ℝ) : ℂ) *
        (∫ ξ : ℝ, cE (-cI * (u : ℂ) * (ξ : ℂ)) * p_50 t α φ ξ) =
      ∫ w1 : ℝ, ∫ w2 : ℝ, (explicitFourier t α β (p_1.symm (w1, w2)) : ℂ) * p_47 φ w1 w2 := by
  obtain ⟨⟨R, hR, hsupp⟩, ⟨M, hM_nn, hM⟩, _, _⟩ := p_56 hφ_sm hφ_cpt
  have hIccR : Integrable ((Icc (-R) R).indicator (fun _ => (1 : ℝ))) volume :=
    (iOC (by rw [volume_Icc]; exact eLT.ne)).integrable_indicator
      mIcc
  rw [p_80 ht hα1 hα2 h1.2 hβ2 hφ_sm hφ_cpt]
  simp_rw [p_99 ht h1.1 hα2 hφ_sm hφ_cpt]
  obtain ⟨C1, hC1_nn, hC1⟩ := p_101 ht h1.1 hα2 h1.2 hβ2 hφ_cpt hφ_sub
  have hprod1 : Integrable (fun q : ℝ × (ℝ × ℝ) =>
      ((|q.1| ^ (β - 1) * psiKernel t α q.2.1 q.2.2 q.1 : ℝ) : ℂ) * p_47 φ q.2.1 q.2.2)
      (volume.prod (volume.prod volume)) := by
    have hm : Measurable (fun q : ℝ × (ℝ × ℝ) =>
        ((|q.1| ^ (β - 1) * psiKernel t α q.2.1 q.2.2 q.1 : ℝ) : ℂ) * p_47 φ q.2.1 q.2.2) :=
      (cM.comp ((mf.abs.pow_const _).mul
        ((p_116 t α).comp (ms.prodMk mf)))).mul
        ((p_70 hφ_sm).comp ms)
    rw [integrable_prod_iff' hm.aestronglyMeasurable]
    refine ⟨eo fun ⟨w1, w2⟩ => ?_, ?_⟩
    · by_cases hw : p_1.symm (w1, w2) ∈ tsupport φ
      · have h0 : (p_1.symm (w1, w2)) 0 = w1 := rfl
        have h1' : (p_1.symm (w1, w2)) 1 = w2 := rfl
        have hI := (hC1 (p_1.symm (w1, w2)) hw).1.integral_prod_left
        simp only [h0, h1'] at hI
        have hI' : Integrable (fun ξ : ℝ => |ξ| ^ (β - 1) * psiKernel t α w1 w2 ξ) volume := by
          refine hI.congr (eo fun ξ => ?_)
          dsimp only [psiKernel]; rw [icm]
        exact (oCLM.integrable_comp hI').mul_const (p_47 φ w1 w2)
      · have hz : p_47 φ w1 w2 = 0 := by
          dsimp only [p_47]; rw [image_eq_zero_of_notMem_tsupport hw, oZ]
        have hfun : (fun ξ : ℝ =>
          ((|ξ| ^ (β - 1) * psiKernel t α w1 w2 ξ : ℝ) : ℂ) * p_47 φ w1 w2) = 0 := by
          ext ξ; rw [hz, mZ]; rfl
        rw [hfun]; exact integrable_zero _ _ _
    · refine ((hIccR.mul_prod hIccR).const_mul (M * C1)).mono'
        hm.norm.stronglyMeasurable.integral_prod_left.aestronglyMeasurable (eo fun ⟨w1, w2⟩ => ?_)
      rw [nON (iNN (fun _ => nNN _))]
      by_cases hw : p_1.symm (w1, w2) ∈ tsupport φ
      · have h0 : (p_1.symm (w1, w2)) 0 = w1 := rfl
        have h1' : (p_1.symm (w1, w2)) 1 = w2 := rfl
        have hC1w := hC1 (p_1.symm (w1, w2)) hw
        simp only [h0, h1'] at hC1w
        by_cases hw1 : w1 ∈ Icc (-R) R
        · by_cases hw2 : w2 ∈ Icc (-R) R
          · rw [iom hw1, iom hw2, one_mul, mul_one]
            have hnn_p : ∀ ξ : ℝ, 0 ≤ psiKernel t α w1 w2 ξ := fun ξ =>
              iNN (fun _ => mNN (inn (fun _ _ => by positivity) _)
                (inn (fun _ _ => by positivity) _))
            have hcongr : ∫ ξ : ℝ,
              ‖((|ξ| ^ (β - 1) * psiKernel t α w1 w2 ξ : ℝ) : ℂ) * p_47 φ w1 w2‖ =
                ‖p_47 φ w1 w2‖ * ∫ ξ : ℝ, |ξ| ^ (β - 1) * psiKernel t α w1 w2 ξ := by
              rw [← icm]; refine ica (eo fun ξ => ?_)
              dsimp only
              rw [nM, cnr, nON (mNN (by positivity) (hnn_p ξ)), mul_comm]
            rw [hcongr, hC1w.2.1]
            have habs : ∫ u in Ioo 0 t, ∫ v in Ioo 0 t,
                |u - v| ^ (β - 1) * |u - w1| ^ (α / 2 - 1) * |v - w2| ^ (α / 2 - 1) ≤ C1 :=
              (le_abs_self _).trans hC1w.2.2
            exact mul_le_mul (hM w1 w2) habs (sINN mIoo fun _ _ =>
              sINN mIoo fun _ _ => by positivity) hM_nn
          · have hgt : R < |w2| := by
              rw [mem_Icc] at hw2; by_contra hle; push Not at hle; exact hw2 (abs_le.mp hle)
            have hz : ∀ ξ : ℝ,
              ‖((|ξ| ^ (β - 1) * psiKernel t α w1 w2 ξ : ℝ) : ℂ) * p_47 φ w1 w2‖ = 0 :=
              fun _ => by rw [hsupp w1 w2 (Or.inr hgt), mZ, nZ]
            simp only [hz, iZr, ion hw2, mZ, le_refl]
        · have hgt : R < |w1| := by
            rw [mem_Icc] at hw1; by_contra hle; push Not at hle; exact hw1 (abs_le.mp hle)
          have hz : ∀ ξ : ℝ,
            ‖((|ξ| ^ (β - 1) * psiKernel t α w1 w2 ξ : ℝ) : ℂ) * p_47 φ w1 w2‖ = 0 :=
            fun _ => by rw [hsupp w1 w2 (Or.inl hgt), mZ, nZ]
          simp only [hz, iZr, ion hw1, zM, mZ, le_refl]
      · have hz : ∀ ξ : ℝ, ‖((|ξ| ^ (β - 1) * psiKernel t α w1 w2 ξ : ℝ) : ℂ) * p_47 φ w1 w2‖ = 0 :=
          fun _ => by dsimp only [p_47]; rw [image_eq_zero_of_notMem_tsupport hw, oZ, mZ, nZ]
        simp only [hz, iZr]
        exact mNN (mNN hM_nn hC1_nn) (mNN (inn (fun _ _ => zL1) _)
          (inn (fun _ _ => zL1) _))
  have hL : (rieszConst β : ℂ) * ∫ ξ : ℝ, ((|ξ| ^ (β - 1) : ℝ) : ℂ) *
        ((((rieszConst (α / 2)) ^ 2 : ℝ) : ℂ) * ∫ w1 : ℝ, ∫ w2 : ℝ,
          (psiKernel t α w1 w2 ξ : ℂ) * p_47 φ w1 w2) =
      (((rieszConst (α / 2)) ^ 2 * rieszConst β : ℝ) : ℂ) *
        ∫ ξ : ℝ, ∫ p : ℝ × ℝ, ((|ξ| ^ (β - 1) * psiKernel t α p.1 p.2 ξ : ℝ) : ℂ) * p_47 φ p.1 p.2
          ∂(volume.prod volume) := by
    have hae := ((iPI hprod1.aestronglyMeasurable).mp hprod1).1
    rw [← icm, ← icm]
    refine ica ?_
    filter_upwards [hae] with ξ hξ_int
    have hfactor : ((|ξ| ^ (β - 1) : ℝ) : ℂ) * ((((rieszConst (α / 2)) ^ 2 : ℝ) : ℂ) *
          ∫ w1 : ℝ, ∫ w2 : ℝ, (psiKernel t α w1 w2 ξ : ℂ) * p_47 φ w1 w2) =
        (((rieszConst (α / 2)) ^ 2 : ℝ) : ℂ) *
          ∫ w1 : ℝ, ∫ w2 : ℝ, ((|ξ| ^ (β - 1) * psiKernel t α w1 w2 ξ : ℝ) : ℂ) * p_47 φ w1 w2 := by
      rw [mul_left_comm, ← icm]; congr 1
      refine ica (eo fun w1 => ?_)
      dsimp only; rw [← icm]; refine ica (eo fun w2 => ?_)
      dsimp only; push_cast; ring
    rw [hfactor, integral_prod _ hξ_int]; push_cast; ring
  rw [hL, iIS hprod1, integral_prod _ hprod1.integral_prod_right, ← icm]
  refine ica (eo fun w1 => ?_)
  dsimp only; rw [← icm]
  refine ica (eo fun w2 => ?_)
  dsimp only [explicitFourier]; simp only [if_pos h1]
  have h0 : (p_1.symm (w1, w2)) 0 = w1 := rfl
  have h1' : (p_1.symm (w1, w2)) 1 = w2 := rfl
  rw [h0, h1']
  by_cases hw : p_1.symm (w1, w2) ∈ tsupport φ
  · have hof : (∫ ξ : ℝ, ((|ξ| ^ (β - 1) * psiKernel t α w1 w2 ξ : ℝ) : ℂ)) =
        ((∫ ξ : ℝ, |ξ| ^ (β - 1) * psiKernel t α w1 w2 ξ : ℝ) : ℂ) := integral_ofReal
    have hC1eq := (hC1 (p_1.symm (w1, w2)) hw).2.1
    simp only [h0, h1'] at hC1eq
    rw [integral_mul_const, hof, hC1eq]
    push_cast; ring
  · dsimp only [p_47]; rw [image_eq_zero_of_notMem_tsupport hw, oZ, integral_mul_const,
      mZ, mZ, mZ]
lemma p_132 {t α : ℝ} (ht : 0 < t)
    (hα1 : -1 / 2 < α) (hα2 : α < 1) (hα0 : 0 < α)
    {φ : E2 → ℝ} (hφ_sm : ContDiff ℝ (⊤ : ℕ∞) φ) (hφ_cpt : HCS φ) :
    ∫ u : ℝ, ((|u| ^ (-(0 : ℝ)) : ℝ) : ℂ) *
        (∫ ξ : ℝ, cE (-cI * (u : ℂ) * (ξ : ℂ)) * p_50 t α φ ξ) =
      ∫ w1 : ℝ, ∫ w2 : ℝ, (explicitFourier t α 0 (p_1.symm (w1, w2)) : ℂ) * p_47 φ w1 w2 := by
  have h1 : ¬(0 < α ∧ (0 : ℝ) < 0) := fun h => lt_irrefl _ h.2
  rw [p_81 ht hα1 hα2 hφ_sm hφ_cpt, p_99 ht hα0 hα2 hφ_sm hφ_cpt 0,
    ← mul_assoc, ← icm]
  refine ica (eo fun w1 => ?_)
  dsimp only; rw [← icm]
  refine ica (eo fun w2 => ?_)
  dsimp only [explicitFourier]; rw [if_neg h1, if_pos (⟨hα0, rfl⟩ : 0 < α ∧ (0 : ℝ) = 0)]
  have h0 : (p_1.symm (w1, w2)) 0 = w1 := rfl
  have h1' : (p_1.symm (w1, w2)) 1 = w2 := rfl
  rw [h0, h1']
  have heq : psiKernel t α w1 w2 0 =
      ∫ u in Ioo 0 t, |u - w1| ^ (α / 2 - 1) * |u - w2| ^ (α / 2 - 1) := by
    dsimp only [psiKernel]; simp_rw [add_zero]; rw [← iInd mIoo]
    refine ica (eo fun u => ?_)
    dsimp only
    by_cases hu : u ∈ Ioo 0 t
    · rw [iom hu, iom hu, iom hu]
    · rw [ion hu, ion hu, ion hu, zM]
  rw [heq]; push_cast; ring
lemma p_133 {t β : ℝ} (ht : 0 < t) (hβ0 : 0 < β) (hβ2 : β < 1)
    {φ : E2 → ℝ} (hφ_sm : ContDiff ℝ (⊤ : ℕ∞) φ) (hφ_cpt : HCS φ) :
    ∫ u : ℝ, ((|u| ^ (-β) : ℝ) : ℂ) *
        (∫ ξ : ℝ, cE (-cI * (u : ℂ) * (ξ : ℂ)) * p_50 t 0 φ ξ) =
      ∫ w1 : ℝ, ∫ w2 : ℝ, (explicitFourier t 0 β (p_1.symm (w1, w2)) : ℂ) * p_47 φ w1 w2 := by
  have h1 : ¬((0 : ℝ) < 0 ∧ 0 < β) := fun h => lt_irrefl _ h.1
  have h2 : ¬((0 : ℝ) < 0 ∧ β = 0) := fun h => lt_irrefl _ h.1
  obtain ⟨_, ⟨M, hM_nn, hM⟩, _, _⟩ := p_56 hφ_sm hφ_cpt
  rw [p_80 ht (by norm_num) (by norm_num) hβ0 hβ2 hφ_sm hφ_cpt]
  have hprod3 : Integrable (fun q : ℝ × ℝ =>
      ((|q.1| ^ (β - 1) : ℝ) : ℂ) *
        ((Ioo 0 t).indicator (fun _ => (1 : ℂ)) (q.2 + q.1) *
         (Ioo 0 t).indicator (fun _ => (1 : ℂ)) q.2 * p_47 φ (q.2 + q.1) q.2))
      (volume.prod volume) := by
    have h1' : Integrable ((Icc (-t) t).indicator (fun ξ : ℝ => |ξ| ^ (β - 1))) volume :=
      (p_10 (p := β - 1) (R := t) (by linarith) ht.le).integrable_indicator
        mIcc
    have h2' : Integrable ((Ioo 0 t).indicator (fun _ => (1 : ℝ))) volume :=
      (iOC (by rw [volume_Ioo]; exact eLT.ne)).integrable_indicator
        mIoo
    have hm : Measurable (fun q : ℝ × ℝ =>
        ((|q.1| ^ (β - 1) : ℝ) : ℂ) *
          ((Ioo 0 t).indicator (fun _ => (1 : ℂ)) (q.2 + q.1) *
           (Ioo 0 t).indicator (fun _ => (1 : ℂ)) q.2 * p_47 φ (q.2 + q.1) q.2)) :=
      (cM.comp (mf.abs.pow_const _)).mul
        ((((mc.indicator mIoo).comp (ms.add mf)).mul
          ((mc.indicator mIoo).comp ms)).mul
        ((p_70 hφ_sm).comp ((ms.add mf).prodMk ms)))
    refine ((h1'.mul_prod h2').const_mul M).mono' hm.aestronglyMeasurable (eo fun ⟨ξ, v⟩ => ?_)
    dsimp only
    by_cases hv : v ∈ Ioo 0 t
    · by_cases hvξ : v + ξ ∈ Ioo 0 t
      · have hξ : ξ ∈ Icc (-t) t := ⟨by linarith [hv.2, hvξ.1], by linarith [hv.1, hvξ.2]⟩
        rw [iom hvξ, iom hv, iom hξ,
          iom hv, one_mul, one_mul, mul_one, nM, cnr,
          nON (by positivity), mul_comm M]
        exact mlml (hM (v + ξ) v) (by positivity)
      · rw [ion hvξ, zM, zM, mZ, nZ]
        exact mNN hM_nn (mNN (inn (fun _ _ => by positivity) _)
          (inn (fun _ _ => zL1) _))
    · rw [ion hv, mZ, zM, mZ, nZ]
      exact mNN hM_nn (mNN (inn (fun _ _ => by positivity) _)
        (inn (fun _ _ => zL1) _))
  have hbox_phi : Integrable (fun p : ℝ × ℝ => ((boxRiesz t β p.1 p.2 : ℝ) : ℂ) * p_47 φ p.1 p.2)
      (volume.prod volume) := by
    refine ((p_109 ht hβ0).const_mul M).mono'
      ((cM.comp (p_107 t β)).mul
        (p_70 hφ_sm)).aestronglyMeasurable (eo fun ⟨u, v⟩ => ?_)
    dsimp only; rw [nM, cnr, nON (p_108 t β u v), mul_comm M]
    exact mlml (hM u v) (p_108 t β u v)
  have hL3 : (rieszConst β : ℂ) * ∫ ξ : ℝ, ((|ξ| ^ (β - 1) : ℝ) : ℂ) * p_50 t 0 φ ξ =
      (((2 * π) ^ 2 * rieszConst β : ℝ) : ℂ) *
        ∫ ξ : ℝ, ∫ v : ℝ, ((|ξ| ^ (β - 1) : ℝ) : ℂ) *
          ((Ioo 0 t).indicator (fun _ => (1 : ℂ)) (v + ξ) *
           (Ioo 0 t).indicator (fun _ => (1 : ℂ)) v * p_47 φ (v + ξ) v) := by
    rw [← icm, ← icm]
    refine ica (eo fun ξ => ?_)
    dsimp only [p_50]
    simp_rw [p_84 hφ_sm hφ_cpt]
    rw [← icm, ← icm, ← icm]
    refine ica (eo fun v => ?_)
    dsimp only; push_cast; ring
  rw [hL3, iIS hprod3]
  have hto_uv : ∫ v : ℝ, ∫ ξ : ℝ, ((|ξ| ^ (β - 1) : ℝ) : ℂ) *
        ((Ioo 0 t).indicator (fun _ => (1 : ℂ)) (v + ξ) *
         (Ioo 0 t).indicator (fun _ => (1 : ℂ)) v * p_47 φ (v + ξ) v) =
      ∫ v : ℝ, ∫ u : ℝ, ((boxRiesz t β u v : ℝ) : ℂ) * p_47 φ u v := by
    refine ica (eo fun v => ?_)
    dsimp only
    rw [← integral_add_left_eq_self (μ := (volume : Measure ℝ))
      (fun u : ℝ => ((boxRiesz t β u v : ℝ) : ℂ) * p_47 φ u v) v]
    refine ica (eo fun ξ => ?_)
    dsimp only [boxRiesz]
    by_cases hv : v ∈ Ioo 0 t
    · by_cases hvξ : v + ξ ∈ Ioo 0 t
      · rw [iom hvξ, iom hv, if_pos ⟨hvξ, hv⟩,
          show v + ξ - v = ξ by ring, one_mul, one_mul]
      · rw [ion hvξ, if_neg (fun h => hvξ h.1), zM, zM,
          mZ, oZ, zM]
    · rw [ion hv, if_neg (fun h => hv h.2), mZ, zM,
        mZ, oZ, zM]
  rw [hto_uv, ← iIS hbox_phi, ← icm]
  refine ica (eo fun w1 => ?_)
  dsimp only; rw [← icm]
  refine ica (eo fun w2 => ?_)
  dsimp only [explicitFourier]
  rw [if_neg h1, if_neg h2, if_pos (⟨rfl, hβ0⟩ : (0 : ℝ) = 0 ∧ 0 < β)]
  have h0 : (p_1.symm (w1, w2)) 0 = w1 := rfl
  have h1' : (p_1.symm (w1, w2)) 1 = w2 := rfl
  rw [h0, h1']; push_cast; ring
lemma p_134 {t α β : ℝ} (ht : 0 < t)
    (hα2 : α < 1) (hβ1 : -1 / 2 < β) (hαβ : 1 / 2 < α + β) (h4 : 0 < α ∧ β < 0)
    {φ : E2 → ℝ} (hφ_sm : ContDiff ℝ (⊤ : ℕ∞) φ) (hφ_cpt : HCS φ)
    (hφ_sub : tsupport φ ⊆ p_57 t) :
    Integrable (fun q : ℝ × (ℝ × ℝ) =>
      ((|q.1| ^ (β - 1) * (psiKernel t α q.2.1 q.2.2 q.1 - psiKernel t α q.2.1 q.2.2 0) : ℝ) : ℂ) *
        p_47 φ q.2.1 q.2.2) (volume.prod (volume.prod volume)) := by
  obtain ⟨⟨R, hR, hsupp⟩, ⟨M, hM_nn, hM⟩, _, _⟩ := p_56 hφ_sm hφ_cpt
  have hIccR : Integrable ((Icc (-R) R).indicator (fun _ => (1 : ℝ))) volume :=
    (iOC (by rw [volume_Icc]; exact eLT.ne)).integrable_indicator
      mIcc
  obtain ⟨C4, hC4_nn, hC4⟩ := p_104 ht h4.1 hα2 hβ1 h4.2 hαβ hφ_cpt hφ_sub
  have hm : Measurable (fun q : ℝ × (ℝ × ℝ) =>
      ((|q.1| ^ (β - 1) * (psiKernel t α q.2.1 q.2.2 q.1 - psiKernel t α q.2.1 q.2.2 0) : ℝ) : ℂ) *
        p_47 φ q.2.1 q.2.2) :=
    (cM.comp ((mf.abs.pow_const _).mul
      (((p_116 t α).comp (ms.prodMk mf)).sub
        ((p_116 t α).comp (ms.prodMk mc))))).mul
      ((p_70 hφ_sm).comp ms)
  rw [integrable_prod_iff' hm.aestronglyMeasurable]
  refine ⟨eo fun ⟨w1, w2⟩ => ?_, ?_⟩
  · by_cases hw : p_1.symm (w1, w2) ∈ tsupport φ
    · have h0 : (p_1.symm (w1, w2)) 0 = w1 := rfl
      have h1' : (p_1.symm (w1, w2)) 1 = w2 := rfl
      have hI := (hC4 (p_1.symm (w1, w2)) hw).1
      simp only [h0, h1'] at hI
      have hm_ξ : Measurable (fun ξ : ℝ =>
          |ξ| ^ (β - 1) * (psiKernel t α w1 w2 ξ - psiKernel t α w1 w2 0)) :=
        (measurable_id.abs.pow_const _).mul
          (((p_116 t α).comp ((mc (a := (w1, w2))).prodMk measurable_id)).sub
            mc)
      have hI' : Integrable (fun ξ : ℝ =>
          |ξ| ^ (β - 1) * (psiKernel t α w1 w2 ξ - psiKernel t α w1 w2 0)) volume := by
        refine hI.mono' hm_ξ.aestronglyMeasurable (eo fun ξ => ?_)
        rw [nea, abs_mul, abs_of_nonneg (rpn (aNN ξ) (β - 1))]
      exact (oCLM.integrable_comp hI').mul_const (p_47 φ w1 w2)
    · have hz : p_47 φ w1 w2 = 0 := by
        dsimp only [p_47]; rw [image_eq_zero_of_notMem_tsupport hw, oZ]
      have hfun : (fun ξ : ℝ =>
        ((|ξ| ^ (β - 1) * (psiKernel t α w1 w2 ξ - psiKernel t α w1 w2 0) : ℝ) : ℂ) *
        p_47 φ w1 w2) = 0 := by
        ext ξ; rw [hz, mZ]; rfl
      rw [hfun]; exact integrable_zero _ _ _
  · refine ((hIccR.mul_prod hIccR).const_mul (M * C4)).mono'
      hm.norm.stronglyMeasurable.integral_prod_left.aestronglyMeasurable (eo fun ⟨w1, w2⟩ => ?_)
    rw [nON (iNN (fun _ => nNN _))]
    by_cases hw : p_1.symm (w1, w2) ∈ tsupport φ
    · have h0 : (p_1.symm (w1, w2)) 0 = w1 := rfl
      have h1' : (p_1.symm (w1, w2)) 1 = w2 := rfl
      have hC4w := hC4 (p_1.symm (w1, w2)) hw
      simp only [h0, h1'] at hC4w
      by_cases hw1 : w1 ∈ Icc (-R) R
      · by_cases hw2 : w2 ∈ Icc (-R) R
        · rw [iom hw1, iom hw2, one_mul, mul_one]
          have hcongr : ∫ ξ : ℝ,
            ‖((|ξ| ^ (β - 1) * (psiKernel t α w1 w2 ξ - psiKernel t α w1 w2 0) : ℝ) : ℂ) *
            p_47 φ w1 w2‖ =
              ‖p_47 φ w1 w2‖ *
                ∫ ξ : ℝ, |ξ| ^ (β - 1) * |psiKernel t α w1 w2 ξ - psiKernel t α w1 w2 0| := by
            rw [← icm]; refine ica (eo fun ξ => ?_)
            dsimp only
            rw [nM, cnr, nea, abs_mul,
              abs_of_nonneg (rpn (aNN ξ) (β - 1)), mul_comm]
          rw [hcongr]
          exact mul_le_mul (hM w1 w2) hC4w.2 (iNN (fun _ => by positivity)) hM_nn
        · have hgt : R < |w2| := by
            rw [mem_Icc] at hw2; by_contra hle; push Not at hle; exact hw2 (abs_le.mp hle)
          have hz : ∀ ξ : ℝ,
            ‖((|ξ| ^ (β - 1) * (psiKernel t α w1 w2 ξ - psiKernel t α w1 w2 0) : ℝ) : ℂ) *
            p_47 φ w1 w2‖ = 0 :=
            fun _ => by rw [hsupp w1 w2 (Or.inr hgt), mZ, nZ]
          simp only [hz, iZr, ion hw2, mZ, le_refl]
      · have hgt : R < |w1| := by
          rw [mem_Icc] at hw1; by_contra hle; push Not at hle; exact hw1 (abs_le.mp hle)
        have hz : ∀ ξ : ℝ,
          ‖((|ξ| ^ (β - 1) * (psiKernel t α w1 w2 ξ - psiKernel t α w1 w2 0) : ℝ) : ℂ) *
          p_47 φ w1 w2‖ = 0 :=
          fun _ => by rw [hsupp w1 w2 (Or.inl hgt), mZ, nZ]
        simp only [hz, iZr, ion hw1, zM, mZ, le_refl]
    · have hz : ∀ ξ : ℝ,
        ‖((|ξ| ^ (β - 1) * (psiKernel t α w1 w2 ξ - psiKernel t α w1 w2 0) : ℝ) : ℂ) *
        p_47 φ w1 w2‖ = 0 :=
        fun _ => by dsimp only [p_47]; rw [image_eq_zero_of_notMem_tsupport hw, oZ, mZ, nZ]
      simp only [hz, iZr]
      exact mNN (mNN hM_nn hC4_nn) (mNN (inn (fun _ _ => zL1) _)
        (inn (fun _ _ => zL1) _))
lemma p_135 {t α β : ℝ} (ht : 0 < t)
    (hα1 : -1 / 2 < α) (hα2 : α < 1) (hβ1 : -1 / 2 < β) (hαβ : 1 / 2 < α + β)
    (h4 : 0 < α ∧ β < 0)
    {φ : E2 → ℝ} (hφ_sm : ContDiff ℝ (⊤ : ℕ∞) φ) (hφ_cpt : HCS φ)
    (hφ_sub : tsupport φ ⊆ p_57 t) :
    ∫ u : ℝ, ((|u| ^ (-β) : ℝ) : ℂ) *
        (∫ ξ : ℝ, cE (-cI * (u : ℂ) * (ξ : ℂ)) * p_50 t α φ ξ) =
      ∫ w1 : ℝ, ∫ w2 : ℝ, (explicitFourier t α β (p_1.symm (w1, w2)) : ℂ) * p_47 φ w1 w2 := by
  have h1 : ¬(0 < α ∧ 0 < β) := fun h => not_lt.mpr h4.2.le h.2
  have h2 : ¬(0 < α ∧ β = 0) := fun h => h4.2.ne h.2
  have h3 : ¬(α = 0 ∧ 0 < β) := fun h => h4.1.ne' h.1
  obtain ⟨⟨R, hR, hsupp⟩, ⟨M, hM_nn, hM⟩, _, _⟩ := p_56 hφ_sm hφ_cpt
  have hIccR : Integrable ((Icc (-R) R).indicator (fun _ => (1 : ℝ))) volume :=
    (iOC (by rw [volume_Icc]; exact eLT.ne)).integrable_indicator
      mIcc
  rw [p_82 ht hα1 hα2 hβ1 h4.2 hφ_sm hφ_cpt]
  simp_rw [p_99 ht h4.1 hα2 hφ_sm hφ_cpt]
  have hprod4 := p_134 ht hα2 hβ1 hαβ h4 hφ_sm hφ_cpt hφ_sub
  have hpsi0_phi_int : Integrable (fun p : ℝ × ℝ => (psiKernel t α p.1 p.2 0 : ℂ) * p_47 φ p.1 p.2)
      (volume.prod volume) := by
    obtain ⟨δ, hδ, hsep⟩ := p_58 hφ_cpt hφ_sub
    obtain ⟨RK, hRK, hRKbd⟩ := p_95 hφ_cpt
    set Iα : ℝ := ∫ y in Icc (-(t + RK)) (t + RK), |y| ^ (α / 2 - 1)
    set C0 : ℝ := 2 * (δ / 2) ^ (α / 2 - 1) * Iα
    have hC0_nn : 0 ≤ C0 := mNN (by positivity) (sINN mIcc fun _ _ => by positivity)
    have hm0 : Measurable (fun p : ℝ × ℝ => (psiKernel t α p.1 p.2 0 : ℂ) * p_47 φ p.1 p.2) :=
      (cM.comp ((p_116 t α).comp
        (measurable_id.prodMk mc))).mul (p_70 hφ_sm)
    refine ((hIccR.mul_prod hIccR).const_mul (C0 * M)).mono' hm0.aestronglyMeasurable
      (eo fun ⟨w1, w2⟩ => ?_)
    dsimp only
    by_cases hw : p_1.symm (w1, w2) ∈ tsupport φ
    · by_cases hw1 : w1 ∈ Icc (-R) R
      · by_cases hw2 : w2 ∈ Icc (-R) R
        · rw [iom hw1, iom hw2, one_mul, mul_one,
            nM, cnr, nea]
          have h0 : (p_1.symm (w1, w2)) 0 = w1 := rfl
          have h1' : (p_1.symm (w1, w2)) 1 = w2 := rfl
          have hpsi0 := (p_102 ht h4.1 hα2 hRK hδ (hsep _ hw).1 (hRKbd _ hw)).2.1
          simp only [h0, h1'] at hpsi0
          exact mul_le_mul hpsi0 (hM w1 w2) (nNN _) hC0_nn
        · have hgt : R < |w2| := by
            rw [mem_Icc] at hw2; by_contra hle; push Not at hle; exact hw2 (abs_le.mp hle)
          rw [hsupp w1 w2 (Or.inr hgt), mZ, nZ, ion hw2, mZ, mZ]
      · have hgt : R < |w1| := by
          rw [mem_Icc] at hw1; by_contra hle; push Not at hle; exact hw1 (abs_le.mp hle)
        rw [hsupp w1 w2 (Or.inl hgt), mZ, nZ, ion hw1, zM, mZ]
    · dsimp only [p_47]; rw [image_eq_zero_of_notMem_tsupport hw, oZ, mZ, nZ]
      exact mNN (mNN hC0_nn hM_nn)
        (mNN (inn (fun _ _ => zL1) _)
          (inn (fun _ _ => zL1) _))
  have hL4 : (rieszConst β : ℂ) * ∫ ξ : ℝ, ((|ξ| ^ (β - 1) : ℝ) : ℂ) *
        (((((rieszConst (α / 2)) ^ 2 : ℝ) : ℂ) * ∫ w1 : ℝ, ∫ w2 : ℝ,
          (psiKernel t α w1 w2 ξ : ℂ) * p_47 φ w1 w2) -
         ((((rieszConst (α / 2)) ^ 2 : ℝ) : ℂ) * ∫ w1 : ℝ, ∫ w2 : ℝ,
           (psiKernel t α w1 w2 0 : ℂ) * p_47 φ w1 w2)) =
      (((rieszConst (α / 2)) ^ 2 * rieszConst β : ℝ) : ℂ) *
        ∫ ξ : ℝ, ∫ p : ℝ × ℝ,
          ((|ξ| ^ (β - 1) * (psiKernel t α p.1 p.2 ξ - psiKernel t α p.1 p.2 0) : ℝ) : ℂ) *
            p_47 φ p.1 p.2
          ∂(volume.prod volume) := by
    have hae := ((iPI hprod4.aestronglyMeasurable).mp hprod4).1
    have hae0 : ∀ᵐ ξ : ℝ ∂volume, ξ ≠ 0 := by rw [ae_iff]; simp
    rw [← icm (rieszConst β : ℂ), ← icm (((rieszConst (α / 2)) ^ 2 * rieszConst β : ℝ) : ℂ)]
    refine ica ?_
    filter_upwards [hae, hae0] with ξ hξ_int hξ0
    have hne : ((|ξ| ^ (β - 1) : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (rpp (abs_pos.mpr hξ0) (β - 1)).ne'
    have hdiff_int : Integrable (fun p : ℝ × ℝ =>
        ((psiKernel t α p.1 p.2 ξ : ℂ) - (psiKernel t α p.1 p.2 0 : ℂ)) * p_47 φ p.1 p.2)
        (volume.prod volume) := by
      refine (hξ_int.const_mul ((|ξ| ^ (β - 1) : ℝ) : ℂ)⁻¹).congr (eo fun ⟨w1, w2⟩ => ?_)
      dsimp only
      have hrew : ((|ξ| ^ (β - 1) * (psiKernel t α w1 w2 ξ - psiKernel t α w1 w2 0) : ℝ) : ℂ) *
        p_47 φ w1 w2 =
          ((|ξ| ^ (β - 1) : ℝ) : ℂ) * (((psiKernel t α w1 w2 ξ : ℂ) - (psiKernel t α w1 w2 0 : ℂ)) *
            p_47 φ w1 w2) := by
        push_cast; ring
      rw [hrew, inv_mul_cancel_left₀ hne]
    have hpsiξ_int : Integrable (fun p : ℝ × ℝ => (psiKernel t α p.1 p.2 ξ : ℂ) * p_47 φ p.1 p.2)
        (volume.prod volume) := by
      refine (hdiff_int.add hpsi0_phi_int).congr (eo fun ⟨w1, w2⟩ => ?_)
      simp only [Pi.add_apply]; ring
    rw [← mul_sub, ← integral_prod _ hpsiξ_int, ← integral_prod _ hpsi0_phi_int,
      ← integral_sub hpsiξ_int hpsi0_phi_int,
      ← icm, ← icm, ← icm, ← icm]
    refine ica (eo fun ⟨w1, w2⟩ => ?_)
    dsimp only; push_cast; ring
  rw [hL4, iIS hprod4, integral_prod _ hprod4.integral_prod_right, ← icm]
  refine ica (eo fun w1 => ?_)
  dsimp only; rw [← icm]
  refine ica (eo fun w2 => ?_)
  dsimp only [explicitFourier]; simp only [if_neg h1, if_neg h2, if_neg h3, if_pos h4]
  have h0 : (p_1.symm (w1, w2)) 0 = w1 := rfl
  have h1' : (p_1.symm (w1, w2)) 1 = w2 := rfl
  rw [h0, h1']
  have hof : (∫ ξ : ℝ,
    ((|ξ| ^ (β - 1) * (psiKernel t α w1 w2 ξ - psiKernel t α w1 w2 0) : ℝ) : ℂ)) =
      ((∫ ξ : ℝ, (psiKernel t α w1 w2 ξ - psiKernel t α w1 w2 0) * |ξ| ^ (β - 1) : ℝ) : ℂ) := by
    have hof1 : (∫ ξ : ℝ,
      ((|ξ| ^ (β - 1) * (psiKernel t α w1 w2 ξ - psiKernel t α w1 w2 0) : ℝ) : ℂ)) =
        ((∫ ξ : ℝ, |ξ| ^ (β - 1) *
          (psiKernel t α w1 w2 ξ - psiKernel t α w1 w2 0) : ℝ) : ℂ) := integral_ofReal
    rw [hof1]; congr 1
    refine ica (eo fun ξ => ?_)
    dsimp only; rw [mul_comm]
  rw [integral_mul_const, hof]; push_cast; ring
lemma p_136 {t α β : ℝ} (ht : 0 < t)
    (hα1 : -1 / 2 < α) (hα0 : α < 0) (hβ0 : 0 < β) (hβ2 : β < 1) (hαβ : 1 / 2 < α + β)
    {φ : E2 → ℝ} (hφ_sm : ContDiff ℝ (⊤ : ℕ∞) φ) (hφ_cpt : HCS φ)
    (hφ_sub : tsupport φ ⊆ p_57 t) :
    ∫ u : ℝ, ((|u| ^ (-β) : ℝ) : ℂ) *
        (∫ ξ : ℝ, cE (-cI * (u : ℂ) * (ξ : ℂ)) * p_50 t α φ ξ) =
      ∫ w1 : ℝ, ∫ w2 : ℝ, (explicitFourier t α β (p_1.symm (w1, w2)) : ℂ) * p_47 φ w1 w2 := by
  have h1 : ¬(0 < α ∧ 0 < β) := fun h => not_lt.mpr hα0.le h.1
  have h2 : ¬(0 < α ∧ β = 0) := fun h => not_lt.mpr hα0.le h.1
  have h3 : ¬(α = 0 ∧ 0 < β) := fun h => hα0.ne h.1
  have h4 : ¬(0 < α ∧ β < 0) := fun h => not_lt.mpr hα0.le h.1
  rw [p_80 ht hα1 (by linarith) hβ0 hβ2 hφ_sm hφ_cpt,
    p_128 ht hα1 hα0 hβ0 hβ2 hαβ hφ_sm hφ_cpt hφ_sub,
    ← mul_assoc, ← icm]
  refine ica (eo fun w1 => ?_)
  dsimp only; rw [← icm]
  refine ica (eo fun w2 => ?_)
  dsimp only [explicitFourier]; simp only [if_neg h1, if_neg h2, if_neg h3, if_neg h4]
  have h0 : (p_1.symm (w1, w2)) 0 = w1 := rfl
  have h1' : (p_1.symm (w1, w2)) 1 = w2 := rfl
  rw [h0, h1']; dsimp only [p_105]; push_cast; ring
lemma explicitFourier_pairing {t α β : ℝ} (ht : 0 < t)
    (hα1 : -1 / 2 < α) (hα2 : α < 1) (hβ1 : -1 / 2 < β) (hβ2 : β < 1) (hαβ : 1 / 2 < α + β)
    {φ : E2 → ℝ} (hφ_sm : ContDiff ℝ (⊤ : ℕ∞) φ) (hφ_cpt : HCS φ)
    (hφ_sub : tsupport φ ⊆ p_57 t) :
    ∫ x : E2, targetFn t α β x *
        (∫ w : E2, cE (-cI * (inner ℝ x w : ℂ)) * (φ w : ℂ)) =
      ∫ w : E2, (explicitFourier t α β w : ℂ) * (φ w : ℂ) := by
  have hloc := explicitFourier_locallyIntegrableOn ht hα1 hα2 hβ1 hβ2 hαβ
  have hRHS_int_E2 : Integrable (fun w : E2 =>
    (explicitFourier t α β w : ℂ) * (φ w : ℂ)) volume := by
    have hK : IntegrableOn (fun w : E2 => (explicitFourier t α β w : ℂ)) (tsupport φ) volume :=
      hloc.integrableOn_compact_subset hφ_sub hφ_cpt
    obtain ⟨M, hM⟩ := hφ_cpt.exists_bound_of_continuous hφ_sm.continuous
    rw [← iII (isClosed_tsupport φ).measurableSet] at hK
    have heq : (fun w : E2 => (explicitFourier t α β w : ℂ) * (φ w : ℂ)) =
        (fun w : E2 => (tsupport φ).indicator (fun w =>
          (explicitFourier t α β w : ℂ)) w * (φ w : ℂ)) := by
      ext w; by_cases hw : w ∈ tsupport φ
      · rw [iom hw]
      · rw [image_eq_zero_of_notMem_tsupport hw, oZ, mZ, mZ]
    rw [heq]
    refine (hK.norm.const_mul (max M 0)).mono'
      (hK.aestronglyMeasurable.mul (Complex.continuous_ofReal.comp
        hφ_sm.continuous).aestronglyMeasurable)
      (eo fun w => ?_)
    rw [nM, cnr, mul_comm (max M 0)]
    exact mlml ((hM w).trans (le_max_left _ _)) (nNN _)
  have hRHS_prod : Integrable (fun p : ℝ × ℝ =>
      (explicitFourier t α β (p_1.symm p) : ℂ) * p_47 φ p.1 p.2) (volume.prod volume) := by
    have h1 := (p_4.symm.integrable_comp_emb p_1.symm.measurableEmbedding).mpr hRHS_int_E2
    rwa [Measure.volume_eq_prod] at h1
  rw [p_78 ht hα1 hα2 hβ1 hβ2 hφ_sm hφ_cpt, p_94 hRHS_prod]
  by_cases h1 : 0 < α ∧ 0 < β
  · exact p_131 ht hα1 hα2 hβ2 h1 hφ_sm hφ_cpt hφ_sub
  · by_cases h2 : 0 < α ∧ β = 0
    · rcases h2 with ⟨hα0, rfl⟩; exact p_132 ht hα1 hα2 hα0 hφ_sm hφ_cpt
    · by_cases h3 : α = 0 ∧ 0 < β
      · rcases h3 with ⟨rfl, hβ0⟩; exact p_133 ht hβ0 hβ2 hφ_sm hφ_cpt
      · by_cases h4 : 0 < α ∧ β < 0
        · exact p_135 ht hα1 hα2 hβ1 hαβ h4 hφ_sm hφ_cpt hφ_sub
        · have hα0 : α < 0 := by
            by_contra hge; push Not at hge
            rcases lt_or_eq_of_le hge with hpos | rfl
            · rcases lt_trichotomy β 0 with hb | rfl | hb
              · exact h4 ⟨hpos, hb⟩
              · exact h2 ⟨hpos, rfl⟩
              · exact h1 ⟨hpos, hb⟩
            · exact h3 ⟨rfl, by linarith⟩
          exact p_136 ht hα1 hα0 (by linarith) hβ2 hαβ hφ_sm hφ_cpt hφ_sub
lemma p_138 (t : ℝ) : (volume : Measure E2) (p_57 t)ᶜ = 0 := by
  have hpre : (p_57 t)ᶜ = p_1 ⁻¹'
      ({p : ℝ × ℝ | p.1 = p.2} ∪ ({p | p.1 = 0} ∪ ({p | p.1 = t} ∪
        ({p | p.2 = 0} ∪ {p | p.2 = t})))) := by
    ext w
    simp only [Set.mem_compl_iff, p_57, mem_ofPred_eq, not_and_or, not_not,
      mem_preimage, Set.mem_union, p_1, MeasurableEquiv.trans_apply]
    rfl
  rw [hpre, p_4.measure_preimage_emb p_1.measurableEmbedding]
  have hdiag : (volume.prod volume : Measure (ℝ × ℝ)) {p : ℝ × ℝ | p.1 = p.2} = 0 := by
    have hm : MeasurableSet {p : ℝ × ℝ | p.1 = p.2} :=
      measurableSet_eq_fun mf ms
    rw [Measure.prod_apply hm]
    have hslice : ∀ x : ℝ, volume (Prod.mk x ⁻¹' {p : ℝ × ℝ | p.1 = p.2}) = 0 := fun x => by
      have : Prod.mk x ⁻¹' {p : ℝ × ℝ | p.1 = p.2} = ({x} : Set ℝ) := by
        ext y; simp [eq_comm]
      rw [this, measure_singleton]
    simp_rw [hslice]; simp
  have hvline : ∀ c : ℝ, (volume.prod volume : Measure (ℝ × ℝ)) {p : ℝ × ℝ | p.1 = c} = 0 := by
    intro c
    have : {p : ℝ × ℝ | p.1 = c} = ({c} : Set ℝ) ×ˢ univ := by ext ⟨x, y⟩; simp
    rw [this, Measure.prod_prod, measure_singleton, zM]
  have hhline : ∀ c : ℝ, (volume.prod volume : Measure (ℝ × ℝ)) {p : ℝ × ℝ | p.2 = c} = 0 := by
    intro c
    have : {p : ℝ × ℝ | p.2 = c} = univ ×ˢ ({c} : Set ℝ) := by ext ⟨x, y⟩; simp
    rw [this, Measure.prod_prod, measure_singleton, mZ]
  change (volume.prod volume) _ = 0
  exact measure_union_null hdiag (measure_union_null (hvline 0) (measure_union_null (hvline t)
    (measure_union_null (hhline 0) (hhline t))))
lemma ae_eq_of_pairing {t : ℝ} {f g : E2 → ℂ}
    (hf : MemLp f 2 (volume : Measure E2))
    (hg_loc : LIO g (p_57 t) volume)
    (hpair : ∀ φ : E2 → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HCS φ → tsupport φ ⊆ p_57 t →
      ∫ x : E2, f x * (∫ w : E2, cE (-cI * (inner ℝ x w : ℂ)) * (φ w : ℂ)) =
        ∫ w : E2, g w * (φ w : ℂ)) :
    (fun w : E2 =>
      ((Lp.fourierTransformₗᵢ E2 ℂ (hf.toLp f) : E2 → ℂ) ((2 * π)⁻¹ • w))) =ᵐ[volume] g := by
  set fLp : Lp (α := E2) ℂ 2 volume := hf.toLp f
  set F : E2 → ℂ := fun w => ((Lp.fourierTransformₗᵢ E2 ℂ fLp : E2 → ℂ) ((2 * π)⁻¹ • w))
  have hc : (0 : ℝ) < 2 * π := by positivity
  have hfin : Module.finrank ℝ E2 = 2 := by simp [E2]
  have hF_loc : LocallyIntegrable F volume := by
    have hL2 : LocallyIntegrable (Lp.fourierTransformₗᵢ E2 ℂ fLp : E2 → ℂ) volume :=
      (Lp.memLp (Lp.fourierTransformₗᵢ E2 ℂ fLp)).locallyIntegrable (by norm_num)
    intro x
    obtain ⟨s, hs, hI⟩ := hL2 ((2 * π)⁻¹ • x)
    obtain ⟨t', ht's, ht'_open, hxt'⟩ := mem_nhds_iff.mp hs
    refine ⟨(fun w : E2 => (2 * π)⁻¹ • w) ⁻¹' t',
      (ht'_open.preimage (continuous_const_smul _)).mem_nhds hxt', ?_⟩
    rw [← iII (ht'_open.preimage (continuous_const_smul _)).measurableSet]
    have hI' : Integrable (t'.indicator (Lp.fourierTransformₗᵢ E2 ℂ fLp : E2 → ℂ)) volume :=
      (hI.mono_set ht's).integrable_indicator ht'_open.measurableSet
    have h1 := hI'.comp_smul (inv_ne_zero hc.ne')
    refine h1.congr (eo fun w => ?_)
    dsimp only [Function.comp_apply, F]
    by_cases hw : (2 * π)⁻¹ • w ∈ t'
    · rw [iom hw, iom (show w ∈ _ from hw)]
    · rw [ion hw, ion (show w ∉ _ from hw)]
  have hU_ae : ∀ᵐ w : E2 ∂volume, w ∈ p_57 t → F w - g w = 0 := by
    refine (p_92 t).ae_eq_zero_of_integral_contDiff_smul_eq_zero
      ((hF_loc.locallyIntegrableOn (p_57 t)).sub hg_loc) fun φ hφ_sm hφ_cpt hφ_sub => ?_
    have hF_int : Integrable (fun w : E2 => φ w • F w) volume :=
      hF_loc.integrable_smul_left_of_hasCompactSupport hφ_sm.continuous hφ_cpt
    have hg_int : Integrable (fun w : E2 => φ w • g w) volume := by
      have hgK : IntegrableOn g (tsupport φ) volume :=
        hg_loc.integrableOn_compact_subset hφ_sub hφ_cpt
      obtain ⟨M, hM⟩ := hφ_cpt.exists_bound_of_continuous hφ_sm.continuous
      rw [← iII (isClosed_tsupport φ).measurableSet] at hgK
      have heq : (fun w : E2 => φ w • g w) = (fun w : E2 => φ w • (tsupport φ).indicator g w) := by
        ext w
        by_cases hw : w ∈ tsupport φ
        · rw [iom hw]
        · rw [image_eq_zero_of_notMem_tsupport hw, zero_smul, zero_smul]
      rw [heq]
      refine (hgK.norm.const_mul (max M 0)).mono'
        (hφ_sm.continuous.aestronglyMeasurable.smul hgK.aestronglyMeasurable)
        (eo fun w => ?_)
      rw [norm_smul]
      exact mlmr ((hM w).trans (le_max_left _ _)) (nNN _)
    set ψ : E2 → ℂ := fun w' => (φ ((2 * π) • w') : ℂ)
    have hψ_sm : ContDiff ℝ (⊤ : ℕ∞) ψ := by
      have h1 : ContDiff ℝ (⊤ : ℕ∞) (fun w' : E2 => (2 * π) • w') :=
        contDiff_const_smul (2 * π)
      exact oCLM.contDiff.comp (hφ_sm.comp h1)
    have hψ_cpt : HCS ψ := by
      let hm : E2 ≃ₜ E2 :=
        { toFun := fun w' => (2 * π) • w'
          invFun := fun w => (2 * π)⁻¹ • w
          left_inv := fun w' => inv_smul_smul₀ hc.ne' w'
          right_inv := fun w => smul_inv_smul₀ hc.ne' w
          continuous_toFun := continuous_const_smul (2 * π)
          continuous_invFun := continuous_const_smul (2 * π)⁻¹ }
      exact (hφ_cpt.comp_homeomorph hm).comp_left oZ
    let ψS : 𝓢(E2, ℂ) := hψ_cpt.toSchwartzMap hψ_sm
    have hTD := congrArg (fun T : 𝓢'(E2, ℂ) => T ψS) (Lp.fourier_toTemperedDistribution_eq fLp)
    simp only [TemperedDistribution.fourier_apply, Lp.toTemperedDistribution_apply] at hTD
    have hLHS : ∫ w : E2, φ w • F w =
        (((2 * π) ^ 2 : ℝ) : ℂ) *
          ∫ w' : E2, ψS w' • ((𝓕 fLp : Lp (α := E2) ℂ 2 volume) : E2 → ℂ) w' := by
      have hchg := Measure.integral_comp_smul (μ := (volume : Measure E2))
        (fun w : E2 => φ w • F w) (2 * π)
      rw [hfin, abs_of_pos (by positivity : (0 : ℝ) < ((2 * π) ^ 2)⁻¹)] at hchg
      have hcongr : ∫ w' : E2, φ ((2 * π) • w') • F ((2 * π) • w') =
          ∫ w' : E2, ψS w' • ((𝓕 fLp : Lp (α := E2) ℂ 2 volume) : E2 → ℂ) w' := by
        refine ica (eo fun w' => ?_)
        dsimp only [F]
        rw [inv_smul_smul₀ hc.ne', Complex.real_smul, smul_eq_mul]
        rfl
      rw [hcongr] at hchg
      calc ∫ w : E2, φ w • F w
          = (((2 * π) ^ 2 : ℝ) : ℂ) *
              (((((2 * π) ^ 2)⁻¹ : ℝ)) • ∫ w : E2, φ w • F w) := by
            rw [Complex.real_smul, ← mul_assoc, ← ofReal_mul,
              mul_inv_cancel₀ (by positivity), ofReal_one, one_mul]
        _ = (((2 * π) ^ 2 : ℝ) : ℂ) *
              ∫ w' : E2, ψS w' • ((𝓕 fLp : Lp (α := E2) ℂ 2 volume) : E2 → ℂ) w' := by
            rw [← hchg]
    have hRHS : (((2 * π) ^ 2 : ℝ) : ℂ) * ∫ x : E2, (𝓕 ψS) x • (fLp : E2 → ℂ) x =
        ∫ x : E2, f x * (∫ w : E2, cE (-cI * (inner ℝ x w : ℂ)) * (φ w : ℂ)) := by
      rw [← icm]
      refine ica ?_
      filter_upwards [hf.coeFn_toLp] with x hx
      rw [hx, smul_eq_mul]
      have hFψ : (((2 * π) ^ 2 : ℝ) : ℂ) * (𝓕 ψS) x =
          ∫ w : E2, cE (-cI * (inner ℝ x w : ℂ)) * (φ w : ℂ) := by
        have h1 : (𝓕 ψS) x = ∫ w' : E2,
            cE (-cI * (inner ℝ x ((2 * π) • w') : ℂ)) *
              (φ ((2 * π) • w') : ℂ) := by
          rw [SchwartzMap.fourier_coe, Real.fourier_eq]
          refine ica (eo fun w' => ?_)
          dsimp only [ψS, HCS.toSchwartzMap, ψ]
          rw [Circle.smul_def, Real.fourierChar_apply, smul_eq_mul]
          congr 2
          rw [inner_smul_right, real_inner_comm]
          push_cast; ring
        have hchg := Measure.integral_comp_smul (μ := (volume : Measure E2))
          (fun w : E2 => cE (-cI * (inner ℝ x w : ℂ)) * (φ w : ℂ)) (2 * π)
        rw [hfin, abs_of_pos (by positivity : (0 : ℝ) < ((2 * π) ^ 2)⁻¹)] at hchg
        rw [h1, hchg, Complex.real_smul, ← mul_assoc, ← ofReal_mul,
          mul_inv_cancel₀ (by positivity), ofReal_one, one_mul]
      calc (((2 * π) ^ 2 : ℝ) : ℂ) * ((𝓕 ψS) x * f x)
          = f x * ((((2 * π) ^ 2 : ℝ) : ℂ) * (𝓕 ψS) x) := by ring
        _ = f x * ∫ w : E2, cE (-cI * (inner ℝ x w : ℂ)) * (φ w : ℂ) := by
            rw [hFψ]
    have hEq : ∫ w : E2, φ w • F w = ∫ w : E2, φ w • g w := by
      rw [hLHS, ← hTD, hRHS, hpair φ hφ_sm hφ_cpt hφ_sub]
      refine ica (eo fun w => ?_)
      dsimp only; rw [Complex.real_smul, mul_comm]
    have hsub : (fun w : E2 => φ w • (F w - g w)) = (fun w : E2 => φ w • F w - φ w • g w) := by
      ext w; exact smul_sub _ _ _
    rw [hsub, integral_sub hF_int hg_int, hEq, sub_self]
  have hU_mem : ∀ᵐ w : E2 ∂volume, w ∈ p_57 t := by
    rw [ae_iff]; exact p_138 t
  filter_upwards [hU_ae, hU_mem] with w hw hmem
  exact sub_eq_zero.mp (hw hmem)

end OMA.P_mo_194231

theorem OMA.solution : type_of% @OMA.S_mo_194231.main := by
  intro t α β ht hα1 hα2 hβ1 hβ2 hαβ
  have hf := OMA.P_mo_194231.memLp_targetFn ht hα1 hα2 hβ1 hβ2 hαβ
  exact ⟨hf, OMA.P_mo_194231.ae_eq_of_pairing hf
    (OMA.P_mo_194231.explicitFourier_locallyIntegrableOn ht hα1 hα2 hβ1 hβ2 hαβ)
    (fun φ hφ_sm hφ_cpt hφ_sub =>
      OMA.P_mo_194231.explicitFourier_pairing ht hα1 hα2 hβ1 hβ2 hαβ hφ_sm hφ_cpt hφ_sub)⟩
