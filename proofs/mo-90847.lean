import OMAStatements.S_mo_90847
import Mathlib

open OMA.S_mo_90847

private lemma re_hasDerivAt {f : ℝ → ℂ} {f' : ℂ} {t : ℝ} (hf : HasDerivAt f f' t) :
    HasDerivAt (fun s => (f s).re) f'.re t :=
  Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hf

private lemma im_hasDerivAt {f : ℝ → ℂ} {f' : ℂ} {t : ℝ} (hf : HasDerivAt f f' t) :
    HasDerivAt (fun s => (f s).im) f'.im t :=
  Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hf

private lemma coneLength_gt_one (γ : ℝ → ℂ)
    (hdiff : ∀ t ∈ Set.Icc (0 : ℝ) 1, DifferentiableAt ℝ γ t)
    (hcont' : ContinuousOn (deriv γ) (Set.Icc (0 : ℝ) 1))
    (h0 : γ 0 = 1) (h1 : γ 1 = Complex.I)
    (hne : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ≠ 0) :
    1 < coneLength γ := by
  let w : ℝ → ℂ := fun t => (1 / 2 : ℂ) * (γ t) ^ 2
  let w' : ℝ → ℂ := fun t => γ t * deriv γ t
  have hw_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt w (w' t) t := by
    intro t ht
    have hγ := (hdiff t ht).hasDerivAt
    have hsq : HasDerivAt (fun s => γ s * γ s) (deriv γ t * γ t + γ t * deriv γ t) t :=
      hγ.mul hγ
    have hmul : HasDerivAt (fun s => (1 / 2 : ℂ) * (γ s * γ s))
        ((1 / 2 : ℂ) * (deriv γ t * γ t + γ t * deriv γ t)) t := hsq.const_mul (1 / 2 : ℂ)
    have hmul' : HasDerivAt w ((1 / 2 : ℂ) * (deriv γ t * γ t + γ t * deriv γ t)) t := by
      convert hmul using 1
      ext s
      simp [w, pow_two]
    refine hmul'.congr_deriv ?_
    dsimp [w']
    ring
  have hcont_γ : ContinuousOn γ (Set.Icc 0 1) :=
    fun t ht => (hdiff t ht).continuousAt.continuousWithinAt
  have hcont_w' : ContinuousOn w' (Set.Icc 0 1) := hcont_γ.mul hcont'
  have hcont_re : ContinuousOn (fun t => -(w' t).re) (Set.Icc 0 1) :=
    (Complex.continuous_re.comp_continuousOn hcont_w').neg
  have hcont_norm : ContinuousOn (fun t => ‖w' t‖) (Set.Icc 0 1) := hcont_w'.norm
  have hle : ∀ t ∈ Set.Icc (0 : ℝ) 1, -(w' t).re ≤ ‖w' t‖ := by
    intro t _
    calc -(w' t).re = (-w' t).re := by simp
      _ ≤ ‖-w' t‖ := Complex.re_le_norm (-w' t)
      _ = ‖w' t‖ := norm_neg (w' t)
  have hint_re : ∫ t in (0 : ℝ)..1, -(w' t).re = 1 := by
    have hd : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun s => -(w s).re) (-(w' t).re) t := by
      intro t ht
      rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
      exact (re_hasDerivAt (hw_deriv t ht)).neg
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (hcont_re.intervalIntegrable_of_Icc (by norm_num))]
    simp [w, h0, h1]
    norm_num
  have hlen_eq : coneLength γ = ∫ t in (0 : ℝ)..1, ‖w' t‖ := by
    simp only [coneLength, w', norm_mul]
  have hex_lt : ∃ c ∈ Set.Icc (0 : ℝ) 1, -(w' c).re < ‖w' c‖ := by
    by_contra hall
    push Not at hall
    have him_zero : ∀ t ∈ Set.Icc (0 : ℝ) 1, (w' t).im = 0 := by
      intro t ht
      have heq : ‖w' t‖ = -(w' t).re := le_antisymm (hall t ht) (hle t ht)
      have hsq : (w' t).re ^ 2 + (w' t).im ^ 2 = (w' t).re ^ 2 := by
        have h1 : ‖w' t‖ ^ 2 = Complex.normSq (w' t) := Complex.sq_norm (w' t)
        rw [heq, neg_sq, Complex.normSq_apply] at h1
        linarith
      nlinarith
    have hw_im_zero : ∀ t ∈ Set.Icc (0 : ℝ) 1, (w t).im = 0 := by
      intro t ht
      have hd : ∀ s ∈ Set.uIcc (0 : ℝ) t, HasDerivAt (fun u => (w u).im) (w' s).im s := by
        intro s hs
        rw [Set.uIcc_of_le ht.1] at hs
        exact im_hasDerivAt (hw_deriv s ⟨hs.1, hs.2.trans ht.2⟩)
      have hci : IntervalIntegrable (fun s => (w' s).im) MeasureTheory.volume 0 t := by
        refine (Complex.continuous_im.comp_continuousOn
          (hcont_w'.mono (Set.Icc_subset_Icc_right ht.2))).intervalIntegrable_of_Icc ht.1
      have hsub := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hci
      have hzero_int : ∫ s in (0 : ℝ)..t, (w' s).im = 0 := by
        rw [intervalIntegral.integral_of_le ht.1]
        have hae : ∀ s ∈ Set.Ioc (0 : ℝ) t, (w' s).im = 0 :=
          fun s hs => him_zero s ⟨hs.1.le, hs.2.trans ht.2⟩
        rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioc hae]
        simp
      have hw0 : (w 0).im = 0 := by simp [w, h0]
      linarith
    have hcont_wre : ContinuousOn (fun t => (w t).re) (Set.Icc 0 1) :=
      Complex.continuous_re.comp_continuousOn ((hcont_γ.pow 2).const_mul (1 / 2 : ℂ))
    have hw0_re : (w 0).re = 1 / 2 := by simp [w, h0]
    have hw1_re : (w 1).re = -(1 / 2) := by simp [w, h1]
    have hmem : (0 : ℝ) ∈ Set.Icc (w 1).re (w 0).re := by rw [hw0_re, hw1_re]; norm_num
    obtain ⟨t₀, ht₀, hre₀⟩ := intermediate_value_Icc' (by norm_num : (0 : ℝ) ≤ 1) hcont_wre hmem
    have hw_zero : w t₀ = 0 := Complex.ext hre₀ (hw_im_zero t₀ ht₀)
    have hγ_zero : γ t₀ = 0 := by
      have h1 : (1 / 2 : ℂ) * (γ t₀) ^ 2 = 0 := hw_zero
      have h2 : (γ t₀) ^ 2 = 0 := (mul_eq_zero.mp h1).resolve_left (by norm_num)
      exact eq_zero_of_pow_eq_zero h2
    exact hne t₀ ht₀ hγ_zero
  calc (1 : ℝ) = ∫ t in (0 : ℝ)..1, -(w' t).re := hint_re.symm
    _ < ∫ t in (0 : ℝ)..1, ‖w' t‖ :=
      intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
        (by norm_num : (0 : ℝ) < 1) hcont_re hcont_norm (fun t ht => hle t ⟨ht.1.le, ht.2⟩) hex_lt
    _ = coneLength γ := hlen_eq.symm

private lemma exists_short_homotopic_curve :
    ∃ γ₀ : ℝ → ℂ,
      (∀ t ∈ Set.Icc (0 : ℝ) 1, γ₀ t ≠ 0) ∧ γ₀ 0 = 1 ∧ γ₀ 1 = Complex.I ∧
      ∀ ε : ℝ, 0 < ε →
        ∃ γ : ℝ → ℂ,
          ContDiff ℝ 1 γ ∧ γ 0 = 1 ∧ γ 1 = Complex.I ∧
          (∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ≠ 0) ∧
          HomotopicInPuncturedPlane γ₀ γ ∧
          coneLength γ < 1 + ε := by
  let γ₀ : ℝ → ℂ := fun t => Complex.exp ((((Real.pi / 2) * t : ℝ) : ℂ) * Complex.I)
  refine ⟨γ₀, fun t _ => Complex.exp_ne_zero _, ?_, ?_, ?_⟩
  · simp [γ₀]
  · simp [γ₀, Complex.exp_pi_div_two_mul_I]
  · intro ε hε
    let δ : ℝ := min (1 / 2) (ε / (4 * Real.pi))
    have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
    have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
    have hδ_le_half : δ ≤ 1 / 2 := min_le_left _ _
    have hδ_lt_one : δ < 1 := by linarith
    have hδ_bound : Real.pi * δ ^ 2 < ε / 2 := by
      have h1 : δ ≤ ε / (4 * Real.pi) := min_le_right _ _
      have h2 : δ ^ 2 ≤ δ := by nlinarith
      have h3 : Real.pi * δ ≤ ε / 4 := by
        have := mul_le_mul_of_nonneg_left h1 hpi.le
        have h4 : Real.pi * (ε / (4 * Real.pi)) = ε / 4 := by field_simp
        linarith
      nlinarith
    obtain ⟨N, hN⟩ := exists_nat_gt (Real.pi / (2 * ε))
    let m : ℕ := N + 1
    have hm_bound : Real.pi / (4 * (m : ℝ) + 1) < ε / 2 := by
      have hdenom : 0 < 4 * (m : ℝ) + 1 := by positivity
      rw [div_lt_iff₀ hdenom]
      have h2ε : 0 < 2 * ε := by positivity
      have hN' : Real.pi < (N : ℝ) * (2 * ε) := (div_lt_iff₀ h2ε).mp hN
      have hm_cast : (m : ℝ) = (N : ℝ) + 1 := by simp [m]
      rw [hm_cast]
      nlinarith
    let r : ℝ → ℝ := fun t => (1 - δ) * (2 * t - 1) ^ (2 * m) + δ
    let r' : ℝ → ℝ := fun t => (1 - δ) * ((2 * m : ℕ) : ℝ) * (2 * t - 1) ^ (2 * m - 1) * 2
    let γ : ℝ → ℂ := fun t => (r t : ℂ) * γ₀ t
    have hr0 : r 0 = 1 := by
      simp [r, pow_mul]
    have hr1 : r 1 = 1 := by
      dsimp [r]
      norm_num
    have hr_half : r (1 / 2) = δ := by
      have h2m : 2 * m ≠ 0 := by omega
      simp [r, zero_pow h2m]
    have hr_ge : ∀ t : ℝ, δ ≤ r t := by
      intro t
      have hpow : 0 ≤ (2 * t - 1) ^ (2 * m) := by
        rw [pow_mul]
        exact pow_nonneg (sq_nonneg _) m
      have h1δ : 0 ≤ 1 - δ := by linarith
      dsimp [r]
      nlinarith
    have hr_pos : ∀ t : ℝ, 0 < r t := fun t => lt_of_lt_of_le hδ_pos (hr_ge t)
    have hr_deriv : ∀ t : ℝ, HasDerivAt r (r' t) t := by
      intro t
      have hlin : HasDerivAt (fun s : ℝ => 2 * s - 1) 2 t := by
        simpa using ((hasDerivAt_id t).const_mul (2 : ℝ)).sub_const (1 : ℝ)
      have hpow : HasDerivAt (fun s : ℝ => (2 * s - 1) ^ (2 * m))
          (((2 * m : ℕ) : ℝ) * (2 * t - 1) ^ (2 * m - 1) * 2) t := hlin.pow (2 * m)
      have hmul := (hpow.const_mul (1 - δ)).add_const δ
      refine hmul.congr_deriv ?_
      dsimp [r']
      ring
    have hγ₀_deriv : ∀ t : ℝ, HasDerivAt γ₀ ((((Real.pi / 2 : ℝ) : ℂ) * Complex.I) * γ₀ t) t := by
      intro t
      have h1 : HasDerivAt (fun s : ℝ => (((Real.pi / 2) * s : ℝ) : ℂ) * Complex.I)
          (((Real.pi / 2 : ℝ) : ℂ) * Complex.I) t := by
        have ha : HasDerivAt (fun s : ℝ => (Real.pi / 2) * s) (Real.pi / 2) t := by
          simpa using (hasDerivAt_id t).const_mul (Real.pi / 2)
        simpa using (ha.ofReal_comp).mul_const Complex.I
      simpa [γ₀, mul_comm] using h1.cexp
    have hγ_deriv : ∀ t : ℝ, HasDerivAt γ
        (((r' t : ℂ) + (r t : ℂ) * (((Real.pi / 2 : ℝ) : ℂ) * Complex.I)) * γ₀ t) t := by
      intro t
      have hrC : HasDerivAt (fun s => (r s : ℂ)) (r' t : ℂ) t := (hr_deriv t).ofReal_comp
      have hprod := hrC.mul (hγ₀_deriv t)
      refine hprod.congr_deriv ?_
      ring
    have hcont_lin : Continuous (fun t : ℝ => 2 * t - 1) :=
      (continuous_const.mul continuous_id).sub continuous_const
    have hcont_r : Continuous r :=
      (continuous_const.mul (hcont_lin.pow (2 * m))).add continuous_const
    have hcont_r' : Continuous r' :=
      ((continuous_const.mul (hcont_lin.pow (2 * m - 1))).mul continuous_const)
    have hcont_γ₀ : Continuous γ₀ :=
      Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)).mul continuous_const)
    have hγ_contDiff : ContDiff ℝ 1 γ := by
      have hr_smooth : ContDiff ℝ 1 r := by
        have hlin : ContDiff ℝ 1 (fun t : ℝ => 2 * t - 1) :=
          (contDiff_const.mul contDiff_id).sub contDiff_const
        exact (contDiff_const.mul (hlin.pow (2 * m))).add contDiff_const
      have hγ₀_smooth : ContDiff ℝ 1 γ₀ := by
        have hlin : ContDiff ℝ 1 (fun t : ℝ => (((Real.pi / 2) * t : ℝ) : ℂ) * Complex.I) :=
          (Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_id)).mul contDiff_const
        exact hlin.cexp
      exact (Complex.ofRealCLM.contDiff.comp hr_smooth).mul hγ₀_smooth
    have hγ_hom : HomotopicInPuncturedPlane γ₀ γ := by
      let H : ℝ × ℝ → ℂ := fun p => ((((1 - p.1) + p.1 * r p.2 : ℝ) : ℂ)) * γ₀ p.2
      refine ⟨H, ?_, ?_, ?_, ?_⟩
      · have hH_cont : Continuous H := by
          refine Continuous.mul ?_ (hcont_γ₀.comp continuous_snd)
          refine Complex.continuous_ofReal.comp ?_
          exact (continuous_const.sub continuous_fst).add
            (continuous_fst.mul (hcont_r.comp continuous_snd))
        exact hH_cont.continuousOn
      · intro t _
        constructor <;> simp [H, γ]
      · intro s _
        constructor
        · simp [H, γ₀, hr0]
        · simp [H, γ₀, hr1, Complex.exp_pi_div_two_mul_I]
      · intro s hs t _
        dsimp [H]
        refine mul_ne_zero ?_ (Complex.exp_ne_zero _)
        rw [Complex.ofReal_ne_zero]
        have h1 : 0 ≤ 1 - s := by linarith [hs.2]
        have h2 : δ ≤ r t := hr_ge t
        have h3 : (1 - s) * δ + s * δ ≤ (1 - s) + s * r t := by nlinarith [hs.1, hs.2]
        linarith
    have hnorm_γ₀ : ∀ t : ℝ, ‖γ₀ t‖ = 1 := fun t => Complex.norm_exp_ofReal_mul_I _
    have hpt_le : ∀ t : ℝ, ‖γ t‖ * ‖deriv γ t‖ ≤ r t * |r' t| + (Real.pi / 2) * (r t) ^ 2 := by
      intro t
      have h1 : ‖γ t‖ = r t := by
        rw [show γ t = (r t : ℂ) * γ₀ t from rfl, norm_mul, hnorm_γ₀, mul_one,
          Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hr_pos t)]
      have h2 : ‖deriv γ t‖ ≤ |r' t| + r t * (Real.pi / 2) := by
        rw [(hγ_deriv t).deriv, norm_mul, hnorm_γ₀, mul_one]
        calc ‖(r' t : ℂ) + (r t : ℂ) * (((Real.pi / 2 : ℝ) : ℂ) * Complex.I)‖
            ≤ ‖(r' t : ℂ)‖ + ‖(r t : ℂ) * (((Real.pi / 2 : ℝ) : ℂ) * Complex.I)‖ := norm_add_le _ _
          _ = |r' t| + r t * (Real.pi / 2) := by
            simp [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hr_pos t),
              abs_of_pos hpi]
      rw [h1]
      nlinarith [hr_pos t]
    have hcont_lhs : Continuous (fun t => ‖γ t‖ * ‖deriv γ t‖) := by
      have h1 : Continuous γ := hγ_contDiff.continuous
      have h2 : Continuous (deriv γ) := hγ_contDiff.continuous_deriv le_rfl
      exact h1.norm.mul h2.norm
    have hcont_rhs1 : Continuous (fun t => r t * |r' t|) := hcont_r.mul hcont_r'.abs
    have hcont_rhs2 : Continuous (fun t => (Real.pi / 2) * (r t) ^ 2) :=
      continuous_const.mul (hcont_r.pow 2)
    have hlen_le : coneLength γ ≤
        (∫ t in (0 : ℝ)..1, r t * |r' t|) + ∫ t in (0 : ℝ)..1, (Real.pi / 2) * (r t) ^ 2 := by
      rw [coneLength, ← intervalIntegral.integral_add
        (hcont_rhs1.intervalIntegrable 0 1) (hcont_rhs2.intervalIntegrable 0 1)]
      exact intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1)
        (hcont_lhs.intervalIntegrable 0 1)
        ((hcont_rhs1.add hcont_rhs2).intervalIntegrable 0 1)
        (fun t _ => hpt_le t)
    have hr_int1 : ∫ t in (0 : ℝ)..1, r t * |r' t| = 1 - δ ^ 2 := by
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (hcont_rhs1.intervalIntegrable 0 (1 / 2)) (hcont_rhs1.intervalIntegrable (1 / 2) 1)]
      have hleft : ∫ t in (0 : ℝ)..(1 / 2), r t * |r' t| = (1 - δ ^ 2) / 2 := by
        have hcongr : ∫ t in (0 : ℝ)..(1 / 2), r t * |r' t| =
            ∫ t in (0 : ℝ)..(1 / 2), -(r t * r' t) := by
          refine intervalIntegral.integral_congr fun t ht => ?_
          rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)] at ht
          have hle0 : r' t ≤ 0 := by
            have hbase : 2 * t - 1 ≤ 0 := by linarith [ht.2]
            have hodd : Odd (2 * m - 1) := by
              refine ⟨m - 1, ?_⟩
              omega
            have hpow : (2 * t - 1) ^ (2 * m - 1) ≤ 0 := hodd.pow_nonpos hbase
            have h1δ : 0 ≤ 1 - δ := by linarith
            dsimp [r']
            have hcoeff : 0 ≤ (1 - δ) * ((2 * m : ℕ) : ℝ) := by positivity
            nlinarith
          rw [abs_of_nonpos hle0]
          ring
        rw [hcongr]
        have hd : ∀ t ∈ Set.uIcc (0 : ℝ) (1 / 2),
            HasDerivAt (fun s => -((r s) ^ 2 / 2)) (-(r t * r' t)) t := by
          intro t _
          have hsq := ((hr_deriv t).pow 2).div_const (2 : ℝ)
          refine hsq.neg.congr_deriv ?_
          ring
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
          ((hcont_r.mul hcont_r').neg.intervalIntegrable 0 (1 / 2))]
        rw [hr0, hr_half]
        ring
      have hright : ∫ t in (1 / 2 : ℝ)..1, r t * |r' t| = (1 - δ ^ 2) / 2 := by
        have hcongr : ∫ t in (1 / 2 : ℝ)..1, r t * |r' t| =
            ∫ t in (1 / 2 : ℝ)..1, r t * r' t := by
          refine intervalIntegral.integral_congr fun t ht => ?_
          rw [Set.uIcc_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1)] at ht
          have hge0 : 0 ≤ r' t := by
            have hbase : 0 ≤ 2 * t - 1 := by linarith [ht.1]
            have hpow : 0 ≤ (2 * t - 1) ^ (2 * m - 1) := pow_nonneg hbase _
            have h1δ : 0 ≤ 1 - δ := by linarith
            dsimp [r']
            positivity
          rw [abs_of_nonneg hge0]
        rw [hcongr]
        have hd : ∀ t ∈ Set.uIcc (1 / 2 : ℝ) 1,
            HasDerivAt (fun s => (r s) ^ 2 / 2) (r t * r' t) t := by
          intro t _
          have hsq := ((hr_deriv t).pow 2).div_const (2 : ℝ)
          refine hsq.congr_deriv ?_
          ring
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
          ((hcont_r.mul hcont_r').intervalIntegrable (1 / 2) 1)]
        rw [hr1, hr_half]
        ring
      rw [hleft, hright]
      ring
    have hr_int2 : ∫ t in (0 : ℝ)..1, (Real.pi / 2) * (r t) ^ 2 ≤
        Real.pi / (4 * (m : ℝ) + 1) + Real.pi * δ ^ 2 := by
      have hsq_le : ∀ t : ℝ, (r t) ^ 2 ≤ 2 * (2 * t - 1) ^ (4 * m) + 2 * δ ^ 2 := by
        intro t
        have h1 : (r t) ^ 2 ≤ 2 * ((1 - δ) * (2 * t - 1) ^ (2 * m)) ^ 2 + 2 * δ ^ 2 := by
          dsimp [r]
          nlinarith [sq_nonneg ((1 - δ) * (2 * t - 1) ^ (2 * m) - δ)]
        have h2 : ((1 - δ) * (2 * t - 1) ^ (2 * m)) ^ 2 ≤ (2 * t - 1) ^ (4 * m) := by
          rw [mul_pow, ← pow_mul, show 2 * m * 2 = 4 * m by ring]
          have hpow : 0 ≤ (2 * t - 1) ^ (4 * m) := by
            rw [show 4 * m = 2 * (2 * m) by ring, pow_mul]
            exact pow_nonneg (sq_nonneg _) _
          have h1δ_sq : (1 - δ) ^ 2 ≤ 1 := by nlinarith
          nlinarith
        linarith
      have hcont_pow : Continuous (fun t : ℝ => (2 * t - 1) ^ (4 * m)) := hcont_lin.pow (4 * m)
      have hint_pow : ∫ t in (0 : ℝ)..1, (2 * t - 1) ^ (4 * m) = 1 / (4 * (m : ℝ) + 1) := by
        have hd : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
            HasDerivAt (fun s : ℝ => (2 * s - 1) ^ (4 * m + 1) / (2 * (4 * (m : ℝ) + 1)))
              ((2 * t - 1) ^ (4 * m)) t := by
          intro t _
          have hlin : HasDerivAt (fun s : ℝ => 2 * s - 1) 2 t := by
            simpa using ((hasDerivAt_id t).const_mul (2 : ℝ)).sub_const (1 : ℝ)
          have hpow := (hlin.pow (4 * m + 1)).div_const (2 * (4 * (m : ℝ) + 1))
          refine hpow.congr_deriv ?_
          have hne : (4 * (m : ℝ) + 1) ≠ 0 := by positivity
          have hcast : ((4 * m + 1 : ℕ) : ℝ) = 4 * (m : ℝ) + 1 := by push_cast; ring
          rw [hcast, Nat.add_sub_cancel]
          field_simp
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont_pow.intervalIntegrable 0 1)]
        have hneg1 : (-1 : ℝ) ^ (4 * m + 1) = -1 := by
          rw [pow_succ, show 4 * m = 2 * (2 * m) by ring, pow_mul]
          norm_num
        have h1val : (2 : ℝ) * 1 - 1 = 1 := by norm_num
        have h0val : (2 : ℝ) * 0 - 1 = -1 := by norm_num
        rw [h1val, h0val, one_pow, hneg1]
        have hne : (4 * (m : ℝ) + 1) ≠ 0 := by positivity
        field_simp
        ring
      have hcont_ub : Continuous (fun t : ℝ =>
          (Real.pi / 2) * (2 * (2 * t - 1) ^ (4 * m) + 2 * δ ^ 2)) :=
        continuous_const.mul ((continuous_const.mul hcont_pow).add continuous_const)
      calc ∫ t in (0 : ℝ)..1, (Real.pi / 2) * (r t) ^ 2
          ≤ ∫ t in (0 : ℝ)..1, (Real.pi / 2) * (2 * (2 * t - 1) ^ (4 * m) + 2 * δ ^ 2) := by
            refine intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1)
              (hcont_rhs2.intervalIntegrable 0 1) (hcont_ub.intervalIntegrable 0 1) fun t _ => ?_
            exact mul_le_mul_of_nonneg_left (hsq_le t) (by positivity)
        _ = (Real.pi / 2) * (2 * (∫ t in (0 : ℝ)..1, (2 * t - 1) ^ (4 * m)) + 2 * δ ^ 2) := by
            have hc1 : Continuous (fun t : ℝ => 2 * (2 * t - 1) ^ (4 * m)) :=
              continuous_const.mul hcont_pow
            have hc2 : Continuous (fun _ : ℝ => 2 * δ ^ 2) := continuous_const
            rw [intervalIntegral.integral_const_mul,
              intervalIntegral.integral_add (hc1.intervalIntegrable 0 1) (hc2.intervalIntegrable 0 1),
              intervalIntegral.integral_const_mul, intervalIntegral.integral_const]
            simp
        _ = Real.pi / (4 * (m : ℝ) + 1) + Real.pi * δ ^ 2 := by
            rw [hint_pow]
            ring
    refine ⟨γ, hγ_contDiff, ?_, ?_, ?_, hγ_hom, ?_⟩
    · simp [γ, γ₀, hr0]
    · simp [γ, γ₀, hr1, Complex.exp_pi_div_two_mul_I]
    · intro t _
      exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (hr_pos t).ne') (Complex.exp_ne_zero _)
    · nlinarith [sq_nonneg δ]

private lemma no_geodesic_ode :
    ¬ ∃ γ : ℝ → ℂ,
      ContDiff ℝ 2 γ ∧ γ 0 = 1 ∧ γ 1 = Complex.I ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ≠ 0) ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1, deriv (deriv (fun s => (γ s) ^ 2)) t = 0 := by
  rintro ⟨γ, hγ, h0, h1, hne, hode⟩
  let u : ℝ → ℂ := fun t => (γ t) ^ 2
  have hu : ContDiff ℝ 2 u := hγ.pow 2
  have hu' : ContDiff ℝ 1 (deriv u) := by
    have hfd : ContDiff ℝ 1 (fun t : ℝ => fderiv ℝ u t 1) :=
      (hu.fderiv_right (by norm_num)).clm_apply contDiff_const
    exact hfd
  have hdu_const : ∀ t ∈ Set.Icc (0 : ℝ) 1, deriv u t = deriv u 0 := by
    intro t ht
    have hd : ∀ s ∈ Set.uIcc (0 : ℝ) t, HasDerivAt (deriv u) (deriv (deriv u) s) s :=
      fun s _ => (hu'.differentiable (by norm_num) s).hasDerivAt
    have hci : IntervalIntegrable (deriv (deriv u)) MeasureTheory.volume 0 t :=
      (hu'.continuous_deriv le_rfl).intervalIntegrable 0 t
    have hsub := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hci
    have hz : ∫ s in (0 : ℝ)..t, deriv (deriv u) s = 0 := by
      rw [intervalIntegral.integral_of_le ht.1]
      have hae : ∀ s ∈ Set.Ioc (0 : ℝ) t, deriv (deriv u) s = 0 :=
        fun s hs => hode s ⟨hs.1.le, hs.2.trans ht.2⟩
      rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioc hae]
      simp
    exact sub_eq_zero.mp (hsub.symm.trans hz)
  have hu_lin : ∀ t ∈ Set.Icc (0 : ℝ) 1, u t = u 0 + (t : ℂ) * deriv u 0 := by
    intro t ht
    have hd : ∀ s ∈ Set.uIcc (0 : ℝ) t, HasDerivAt u (deriv u s) s :=
      fun s _ => (hu.differentiable (by norm_num) s).hasDerivAt
    have hci : IntervalIntegrable (deriv u) MeasureTheory.volume 0 t :=
      hu'.continuous.intervalIntegrable 0 t
    have hsub := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hci
    have hc : ∫ s in (0 : ℝ)..t, deriv u s = (t : ℂ) * deriv u 0 := by
      have hcongr : ∫ s in (0 : ℝ)..t, deriv u s = ∫ _ in (0 : ℝ)..t, deriv u 0 := by
        refine intervalIntegral.integral_congr fun s hs => ?_
        rw [Set.uIcc_of_le ht.1] at hs
        exact hdu_const s ⟨hs.1, hs.2.trans ht.2⟩
      rw [hcongr, intervalIntegral.integral_const, sub_zero, Complex.real_smul]
    have heq : u t - u 0 = (t : ℂ) * deriv u 0 := hsub.symm.trans hc
    linear_combination heq
  have hu0 : u 0 = 1 := by simp [u, h0]
  have hu1 : u 1 = -1 := by simp [u, h1]
  have hslope : deriv u 0 = -2 := by
    have h := hu_lin 1 (by norm_num)
    rw [hu0, hu1] at h
    simp only [Complex.ofReal_one, one_mul] at h
    linear_combination -h
  have hu_half : u (1 / 2) = 0 := by
    have h := hu_lin (1 / 2) (by norm_num)
    rw [h, hu0, hslope]
    norm_num
  have hγ_zero : γ (1 / 2) = 0 := eq_zero_of_pow_eq_zero hu_half
  exact hne (1 / 2) (by norm_num) hγ_zero

theorem OMA.solution : type_of% @OMA.S_mo_90847.main :=
  ⟨coneLength_gt_one, exists_short_homotopic_curve, no_geodesic_ode⟩
