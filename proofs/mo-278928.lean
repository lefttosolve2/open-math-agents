import OMAStatements.S_mo_278928
import Mathlib

/-!
# Proof for mo-278928: Uniform bounds for the Fourier transform difference of a cutoff reciprocal

For a smooth cutoff `β` supported on `[-1, 1]` and identically `1` on `(-δ, δ)`, define
`b(s) = ((1 - β s) / s : ℝ)` in `ℂ`. We split `b` into a compactly supported bounded part on
`[-1, 1]` and the tail `1 / s` on `{|s| > 1}`. Multiplying `b` by the smooth even cutoff
`χ(s / R) = Real.smoothTransition ((4 - (s / R)^2) / 3)` yields Schwartz approximants `b_R → b`
in `L²(ℝ)` as `R → ∞`. Each `𝓕 b_R` splits as `𝓕 b_compact + 𝓕 b_tail_R`, where `‖𝓕 b_compact‖ ≤
∫ ‖b_compact‖` and by oddness plus integration by parts on `[1, 2R]`, `‖𝓕 b_tail_R ξ‖ ≤ 6`
uniformly in `R ≥ 1` and `ξ ∈ ℝ`. Passing to an a.e. convergent subsequence of `𝓕 (b_R.toLp)`
yields an a.e. uniform `L^∞` bound on `𝓕 (hb.toLp b)`, giving a representative `g` bounded
everywhere by `M` and hence `‖g x - g y‖ ≤ 2 * M` for all `x, y : ℝ`.
-/

open MeasureTheory Set
open scoped FourierTransform ContDiff

private noncomputable def smoothCutoff (x : ℝ) : ℝ :=
  Real.smoothTransition ((4 - x ^ 2) / 3)

private lemma smoothCutoff_contDiff : ContDiff ℝ ∞ smoothCutoff := by
  refine Real.smoothTransition.contDiff.comp ?_
  exact ((contDiff_const.sub (contDiff_id.pow 2)).div_const 3)

private lemma smoothCutoff_neg (x : ℝ) : smoothCutoff (-x) = smoothCutoff x := by
  simp [smoothCutoff]

private lemma smoothCutoff_nonneg (x : ℝ) : 0 ≤ smoothCutoff x :=
  Real.smoothTransition.nonneg _

private lemma smoothCutoff_le_one (x : ℝ) : smoothCutoff x ≤ 1 :=
  Real.smoothTransition.le_one _

private lemma smoothCutoff_one_of_abs_le_one {x : ℝ} (hx : |x| ≤ 1) : smoothCutoff x = 1 := by
  apply Real.smoothTransition.one_of_one_le
  have hsq : x ^ 2 ≤ 1 := by nlinarith [abs_le.mp hx]
  linarith

private lemma smoothCutoff_zero_of_two_le_abs {x : ℝ} (hx : 2 ≤ |x|) : smoothCutoff x = 0 := by
  apply Real.smoothTransition.zero_of_nonpos
  have hsq : 4 ≤ x ^ 2 := by
    rw [← sq_abs]
    nlinarith [abs_nonneg x]
  linarith

private lemma smoothCutoff_hasDerivAt (x : ℝ) :
    HasDerivAt smoothCutoff
      (deriv Real.smoothTransition ((4 - x ^ 2) / 3) * (-2 * x / 3)) x := by
  have h1 : HasDerivAt (fun y : ℝ => (4 - y ^ 2) / 3) (-2 * x / 3) x := by
    have hraw := ((hasDerivAt_const x (4 : ℝ)).sub (hasDerivAt_pow 2 x)).div_const 3
    have hderiv : ((0 - (↑2 * x ^ (2 - 1))) / 3 : ℝ) = -2 * x / 3 := by norm_num
    exact hraw.congr_deriv hderiv
  have hdiff : DifferentiableAt ℝ Real.smoothTransition ((4 - x ^ 2) / 3) :=
    (Real.smoothTransition.contDiff (n := 1)).differentiable (by simp) _
  exact hdiff.hasDerivAt.comp x h1

private lemma smoothCutoff_div_hasDerivAt {R s : ℝ} (_hR : 0 < R) (hs : s ≠ 0) :
    HasDerivAt (fun y : ℝ => smoothCutoff (y / R) / y)
      ((deriv Real.smoothTransition ((4 - (s / R) ^ 2) / 3) * (-2 * (s / R) / (3 * R)) * s -
        smoothCutoff (s / R)) / s ^ 2) s := by
  have harg : HasDerivAt (fun y : ℝ => y / R) (1 / R) s := (hasDerivAt_id s).div_const R
  have hcomp_raw := (smoothCutoff_hasDerivAt (s / R)).comp s harg
  have hcomp : HasDerivAt (fun y : ℝ => smoothCutoff (y / R))
      (deriv Real.smoothTransition ((4 - (s / R) ^ 2) / 3) * (-2 * (s / R) / (3 * R))) s := by
    refine hcomp_raw.congr_deriv ?_
    ring
  have hdiv_raw := hcomp.div (hasDerivAt_id s) hs
  refine hdiv_raw.congr_deriv ?_
  simp

private lemma smoothCutoff_div_deriv_nonpos {R s : ℝ} (hR : 0 < R) (hs : 0 < s) :
    (deriv Real.smoothTransition ((4 - (s / R) ^ 2) / 3) * (-2 * (s / R) / (3 * R)) * s -
      smoothCutoff (s / R)) / s ^ 2 ≤ 0 := by
  have hderiv : 0 ≤ deriv Real.smoothTransition ((4 - (s / R) ^ 2) / 3) :=
    Real.smoothTransition.monotone.deriv_nonneg
  have hchi : 0 ≤ smoothCutoff (s / R) := smoothCutoff_nonneg _
  have hfac : -2 * (s / R) / (3 * R) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (div_nonneg hs.le hR.le)) (by linarith)
  have hmul : deriv Real.smoothTransition ((4 - (s / R) ^ 2) / 3) *
      (-2 * (s / R) / (3 * R)) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hderiv hfac
  have hterm : deriv Real.smoothTransition ((4 - (s / R) ^ 2) / 3) *
      (-2 * (s / R) / (3 * R)) * s ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hmul hs.le
  exact div_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg s)

private lemma sin_div_cutoff_integral_bound {R a : ℝ} (hR : 1 ≤ R) (ha : 0 < a) :
    |∫ s in (1 : ℝ)..(2 * R), (smoothCutoff (s / R) / s) * Real.sin (a * s)| ≤ 3 := by
  have hRpos : 0 < R := by linarith
  let φ : ℝ → ℝ := fun s => smoothCutoff (s / R) / s
  have hφ_cont : ContinuousOn φ (Icc 1 (2 * R)) := by
    refine ContinuousOn.div (smoothCutoff_contDiff.continuous.comp (continuous_id.div_const R)).continuousOn
      continuousOn_id fun s hs => by linarith [hs.1]
  have hφ_bound : ∀ s ∈ Icc (1 : ℝ) (2 * R), |φ s| ≤ 1 / s := fun s hs => by
    have hspos : 0 < s := by linarith [hs.1]
    rw [abs_div, abs_of_pos hspos, abs_of_nonneg (smoothCutoff_nonneg _)]
    exact div_le_div_of_nonneg_right (smoothCutoff_le_one _) hspos.le
  have hφ_end : φ (2 * R) = 0 := by
    dsimp [φ]
    have h2 : 2 ≤ |(2 * R) / R| := by
      rw [mul_div_cancel_right₀ _ hRpos.ne', abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    rw [smoothCutoff_zero_of_two_le_abs h2, zero_div]
  have hibp : ∀ u ∈ Icc (1 : ℝ) (2 * R), 1 / a ≤ u →
      |∫ s in u..(2 * R), φ s * Real.sin (a * s)| ≤ 2 := by
    intro u hu hua
    have huR : u ≤ 2 * R := hu.2
    have hupos : 0 < u := by linarith [hu.1]
    let φ' : ℝ → ℝ := fun s =>
      (deriv Real.smoothTransition ((4 - (s / R) ^ 2) / 3) * (-2 * (s / R) / (3 * R)) * s -
        smoothCutoff (s / R)) / s ^ 2
    have hφ_deriv : ∀ s ∈ uIcc u (2 * R), HasDerivAt φ (φ' s) s := fun s hs => by
      rw [uIcc_of_le huR] at hs
      have hspos : 0 < s := lt_of_lt_of_le hupos hs.1
      exact smoothCutoff_div_hasDerivAt hRpos hspos.ne'
    let V : ℝ → ℝ := fun s => -Real.cos (a * s) / a
    have hV_deriv : ∀ s ∈ uIcc u (2 * R), HasDerivAt V (Real.sin (a * s)) s := fun s _ => by
      have harg : HasDerivAt (fun y : ℝ => a * y) a s := by
        simpa using (hasDerivAt_id s).const_mul a
      have hcos : HasDerivAt (fun y : ℝ => Real.cos (a * y)) (-Real.sin (a * s) * a) s :=
        (Real.hasDerivAt_cos (a * s)).comp s harg
      have hdiv : -(-Real.sin (a * s) * a) / a = Real.sin (a * s) := by field_simp [ha.ne']
      exact (hcos.neg.div_const a).congr_deriv hdiv
    have hφ'_cont : ContinuousOn φ' (Icc u (2 * R)) := by
      intro s hs
      have hspos : 0 < s := lt_of_lt_of_le hupos hs.1
      have hd : ContDiff ℝ 1 Real.smoothTransition := Real.smoothTransition.contDiff
      have hd_cont : Continuous (deriv Real.smoothTransition) := hd.continuous_deriv (by simp)
      have h1 : ContinuousAt (fun y : ℝ => deriv Real.smoothTransition ((4 - (y / R) ^ 2) / 3)) s :=
        hd_cont.continuousAt.comp
          (((continuous_const.sub ((continuous_id.div_const R).pow 2)).div_const 3).continuousAt)
      have h2 : ContinuousAt (fun y : ℝ => -2 * (y / R) / (3 * R) * y) s := by fun_prop
      have h3 : ContinuousAt (fun y : ℝ => smoothCutoff (y / R)) s :=
        (smoothCutoff_contDiff.continuous.comp (continuous_id.div_const R)).continuousAt
      have hfull : ContinuousAt
          (fun y : ℝ => (deriv Real.smoothTransition ((4 - (y / R) ^ 2) / 3) *
            (-2 * (y / R) / (3 * R) * y) - smoothCutoff (y / R)) / y ^ 2) s :=
        ((h1.mul h2).sub h3).div (continuousAt_pow s 2) (pow_ne_zero 2 hspos.ne')
      have heq : (fun y : ℝ => (deriv Real.smoothTransition ((4 - (y / R) ^ 2) / 3) *
            (-2 * (y / R) / (3 * R) * y) - smoothCutoff (y / R)) / y ^ 2) = φ' := by
        ext y
        dsimp [φ']
        ring
      rw [heq] at hfull
      exact hfull.continuousWithinAt
    have hφ'_int : IntervalIntegrable φ' volume u (2 * R) :=
      hφ'_cont.intervalIntegrable_of_Icc huR
    have hsin_int : IntervalIntegrable (fun s => Real.sin (a * s)) volume u (2 * R) :=
      (Real.continuous_sin.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _
    have eq_ibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hφ_deriv hV_deriv hφ'_int hsin_int
    have hV_bd : ∀ s, |V s| ≤ 1 / a := fun s => by
      dsimp [V]
      rw [abs_div, abs_neg, abs_of_pos ha]
      exact div_le_div_of_nonneg_right (Real.abs_cos_le_one _) ha.le
    have hderiv_anti : ∫ s in u..(2 * R), φ' s = φ (2 * R) - φ u :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s hs => hφ_deriv s hs) hφ'_int
    have h_abs_int : |∫ s in u..(2 * R), φ' s * V s| ≤ (1 / a) * (φ u) := by
      have hle : ∀ᵐ s : ℝ, s ∈ Ioc u (2 * R) → ‖φ' s * V s‖ ≤ (1 / a) * (-φ' s) :=
        Filter.Eventually.of_forall fun s hs => by
          have hspos : 0 < s := lt_trans hupos hs.1
          have hnonpos : φ' s ≤ 0 := smoothCutoff_div_deriv_nonpos hRpos hspos
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonpos hnonpos]
          calc
            (-φ' s) * |V s| ≤ (-φ' s) * (1 / a) := mul_le_mul_of_nonneg_left (hV_bd s) (by linarith)
            _ = (1 / a) * (-φ' s) := mul_comm _ _
      have hint_rhs : IntervalIntegrable (fun s => (1 / a) * (-φ' s)) volume u (2 * R) :=
        hφ'_int.neg.const_mul (1 / a)
      calc
        |∫ s in u..(2 * R), φ' s * V s| ≤ ∫ s in u..(2 * R), (1 / a) * (-φ' s) := by
          rw [← Real.norm_eq_abs]
          exact intervalIntegral.norm_integral_le_of_norm_le huR hle hint_rhs
        _ = (1 / a) * (-∫ s in u..(2 * R), φ' s) := by
          rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_neg]
        _ = (1 / a) * (φ u) := by
          rw [hderiv_anti, hφ_end]
          ring
    have hφu_bd : 0 ≤ φ u ∧ φ u ≤ 1 / u :=
      ⟨div_nonneg (smoothCutoff_nonneg _) hupos.le, div_le_div_of_nonneg_right (smoothCutoff_le_one _) hupos.le⟩
    have h1au : (1 / a) * φ u ≤ 1 := by
      calc
        (1 / a) * φ u ≤ (1 / a) * (1 / u) := mul_le_mul_of_nonneg_left hφu_bd.2 (by positivity)
        _ = 1 / (a * u) := by ring
        _ ≤ 1 := by
          rw [div_le_one (mul_pos ha hupos)]
          calc
            1 = a * (1 / a) := by field_simp [ha.ne']
            _ ≤ a * u := mul_le_mul_of_nonneg_left hua ha.le
    rw [eq_ibp, hφ_end, zero_mul, zero_sub]
    have hrew : |-(φ u * V u) - ∫ s in u..(2 * R), φ' s * V s| =
        |φ u * V u + ∫ s in u..(2 * R), φ' s * V s| := by
      rw [← abs_neg]
      congr 1
      ring
    rw [hrew]
    calc
      |φ u * V u + ∫ s in u..(2 * R), φ' s * V s|
          ≤ |φ u * V u| + |∫ s in u..(2 * R), φ' s * V s| := abs_add_le _ _
      _ ≤ (φ u) * (1 / a) + (1 / a) * (φ u) := by
            gcongr
            rw [abs_mul, abs_of_nonneg hφu_bd.1]
            exact mul_le_mul_of_nonneg_left (hV_bd u) hφu_bd.1
      _ = 2 * ((1 / a) * φ u) := by ring
      _ ≤ 2 * 1 := by gcongr
      _ = 2 := by norm_num
  have hint_full : IntervalIntegrable (fun s => φ s * Real.sin (a * s)) volume 1 (2 * R) :=
    (hφ_cont.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id)).continuousOn).intervalIntegrable_of_Icc (by linarith)
  by_cases h1 : 2 * R ≤ 1 / a
  · have hle : ∀ᵐ s : ℝ, s ∈ Ioc (1 : ℝ) (2 * R) → ‖φ s * Real.sin (a * s)‖ ≤ a :=
      Filter.Eventually.of_forall fun s hs => by
        have hs1 : 1 ≤ s := hs.1.le
        have hspos : 0 < s := by positivity
        have hsin : |Real.sin (a * s)| ≤ a * s := by
          simpa [abs_mul, abs_of_pos ha, abs_of_pos hspos] using Real.abs_sin_le_abs (x := a * s)
        rw [Real.norm_eq_abs, abs_mul]
        calc
          |φ s| * |Real.sin (a * s)| ≤ (1 / s) * (a * s) :=
            mul_le_mul (hφ_bound s ⟨hs1, hs.2⟩) hsin (abs_nonneg _) (by positivity)
          _ = a := by field_simp [hspos.ne']
    calc
      |∫ s in (1 : ℝ)..(2 * R), φ s * Real.sin (a * s)|
          ≤ ∫ _ in (1 : ℝ)..(2 * R), a := by
            rw [← Real.norm_eq_abs]
            exact intervalIntegral.norm_integral_le_of_norm_le (by linarith) hle intervalIntegrable_const
      _ = a * (2 * R - 1) := by simp [intervalIntegral.integral_const, smul_eq_mul]; ring
      _ ≤ a * (1 / a) := mul_le_mul_of_nonneg_left (by linarith) ha.le
      _ = 1 := by field_simp [ha.ne']
      _ ≤ 3 := by norm_num
  · push Not at h1
    by_cases h2 : 1 ≤ 1 / a
    · have hle1 : ∀ᵐ s : ℝ, s ∈ Ioc (1 : ℝ) (1 / a) → ‖φ s * Real.sin (a * s)‖ ≤ a :=
        Filter.Eventually.of_forall fun s hs => by
          have hs1 : 1 ≤ s := hs.1.le
          have hspos : 0 < s := by positivity
          have hsin : |Real.sin (a * s)| ≤ a * s := by
            simpa [abs_mul, abs_of_pos ha, abs_of_pos hspos] using Real.abs_sin_le_abs (x := a * s)
          rw [Real.norm_eq_abs, abs_mul]
          calc
            |φ s| * |Real.sin (a * s)| ≤ (1 / s) * (a * s) :=
              mul_le_mul (hφ_bound s ⟨hs1, hs.2.trans h1.le⟩) hsin (abs_nonneg _) (by positivity)
            _ = a := by field_simp [hspos.ne']
      have hint1 : IntervalIntegrable (fun s => φ s * Real.sin (a * s)) volume 1 (1 / a) := by
        refine hint_full.mono_set ?_
        rw [uIcc_of_le h2, uIcc_of_le (by linarith)]
        exact Icc_subset_Icc_right h1.le
      have hint2 : IntervalIntegrable (fun s => φ s * Real.sin (a * s)) volume (1 / a) (2 * R) := by
        refine hint_full.mono_set ?_
        rw [uIcc_of_le h1.le, uIcc_of_le (by linarith)]
        exact Icc_subset_Icc_left h2
      have hsplit := (intervalIntegral.integral_add_adjacent_intervals hint1 hint2).symm
      have hb1 : |∫ s in (1 : ℝ)..(1 / a), φ s * Real.sin (a * s)| ≤ 1 := by
        calc
          |∫ s in (1 : ℝ)..(1 / a), φ s * Real.sin (a * s)|
              ≤ ∫ _ in (1 : ℝ)..(1 / a), a := by
                rw [← Real.norm_eq_abs]
                exact intervalIntegral.norm_integral_le_of_norm_le h2 hle1 intervalIntegrable_const
          _ = a * (1 / a - 1) := by simp [intervalIntegral.integral_const, smul_eq_mul]; ring
          _ ≤ a * (1 / a) := mul_le_mul_of_nonneg_left (by linarith) ha.le
          _ = 1 := by field_simp [ha.ne']
      have hb2 : |∫ s in (1 / a)..(2 * R), φ s * Real.sin (a * s)| ≤ 2 :=
        hibp (1 / a) ⟨h2, h1.le⟩ le_rfl
      rw [hsplit]
      exact (abs_add_le _ _).trans (by linarith)
    · push Not at h2
      have hb := hibp 1 ⟨le_rfl, by linarith⟩ h2.le
      exact hb.trans (by norm_num)

private lemma sin_freq_cutoff_integral_bound {R w : ℝ} (hR : 1 ≤ R) :
    |∫ s in (1 : ℝ)..(2 * R), (smoothCutoff (s / R) / s) * Real.sin (w * s)| ≤ 3 := by
  rcases lt_trichotomy w 0 with hneg | rfl | hpos
  · have ha : 0 < -w := neg_pos.mpr hneg
    have hrew : (∫ s in (1 : ℝ)..(2 * R), (smoothCutoff (s / R) / s) * Real.sin (w * s)) =
        -(∫ s in (1 : ℝ)..(2 * R), (smoothCutoff (s / R) / s) * Real.sin ((-w) * s)) := by
      rw [← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun s _ => ?_
      have : w * s = -((-w) * s) := by ring
      rw [this, Real.sin_neg]
      ring
    rw [hrew, abs_neg]
    exact sin_div_cutoff_integral_bound hR ha
  · simp
  · exact sin_div_cutoff_integral_bound hR hpos

private lemma b_contDiff {β : ℝ → ℝ} (hβ : ContDiff ℝ ∞ β)
    (h1 : ∃ δ > 0, ∀ s : ℝ, |s| < δ → β s = 1) :
    ContDiff ℝ ∞ (OMA.S_mo_278928.cutoffReciprocal β) := by
  obtain ⟨δ, hδ, hβ1⟩ := h1
  rw [contDiff_iff_contDiffAt]
  intro s
  by_cases hs : |s| < δ
  · have hconst : ContDiffAt ℝ ∞ (fun _ : ℝ => (0 : ℂ)) s := contDiffAt_const
    refine hconst.congr_of_eventuallyEq ?_
    have hmem : Metric.ball (0 : ℝ) δ ∈ nhds s :=
      Metric.isOpen_ball.mem_nhds (by simpa [Real.dist_eq] using hs)
    filter_upwards [hmem] with y hy
    have hy' : |y| < δ := by simpa [Real.dist_eq] using hy
    simp [OMA.S_mo_278928.cutoffReciprocal, hβ1 y hy']
  · have hs0 : s ≠ 0 := by
      intro h0
      apply hs
      simpa [h0] using hδ
    have hreal : ContDiffAt ℝ ∞ (fun y : ℝ => (1 - β y) / y) s := by
      have hnum : ContDiffAt ℝ ∞ (fun y : ℝ => 1 - β y) s :=
        contDiffAt_const.sub (hβ.contDiffAt)
      have hinv : ContDiffAt ℝ ∞ (fun y : ℝ => y⁻¹) s := contDiffAt_inv ℝ hs0
      simpa [div_eq_mul_inv] using hnum.mul hinv
    exact Complex.ofRealCLM.contDiff.contDiffAt.comp s hreal

private lemma b_sq_integrable {β : ℝ → ℝ} (hβ : ContDiff ℝ ∞ β)
    (hsupp : ∀ s ∉ Icc (-1 : ℝ) 1, β s = 0)
    (h1 : ∃ δ > 0, ∀ s : ℝ, |s| < δ → β s = 1) :
    Integrable (fun s => ‖OMA.S_mo_278928.cutoffReciprocal β s‖ ^ 2) (volume : Measure ℝ) := by
  let b := OMA.S_mo_278928.cutoffReciprocal β
  have hb_cont : Continuous b := (b_contDiff hβ h1).continuous
  let f1 : ℝ → ℝ := (Icc (-1 : ℝ) 1).indicator (fun s => ‖b s‖ ^ 2)
  let f2 : ℝ → ℝ := (Ioi (1 : ℝ)).indicator (fun s : ℝ => s ^ (-2 : ℝ))
  let f3 : ℝ → ℝ := fun s => f2 (-s)
  have hf1 : Integrable f1 volume :=
    ((hb_cont.norm.pow 2).continuousOn.integrableOn_compact isCompact_Icc).integrable_indicator
      measurableSet_Icc
  have hf2 : Integrable f2 volume :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num) zero_lt_one).integrable_indicator measurableSet_Ioi
  have hf3 : Integrable f3 volume := hf2.comp_neg
  have hsum : Integrable (fun s => f1 s + f2 s + f3 s) volume := (hf1.add hf2).add hf3
  refine hsum.mono' (hb_cont.norm.pow 2).aestronglyMeasurable ?_
  filter_upwards with s
  have hf1_nn : 0 ≤ f1 s := indicator_nonneg (fun _ _ => sq_nonneg _) s
  have hf2_nn : 0 ≤ f2 s :=
    indicator_nonneg (fun _ hx => Real.rpow_nonneg (by linarith [mem_Ioi.mp hx]) _) s
  have hf3_nn : 0 ≤ f3 s :=
    indicator_nonneg (fun _ hx => Real.rpow_nonneg (by linarith [mem_Ioi.mp hx]) _) (-s)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  change ‖b s‖ ^ 2 ≤ f1 s + f2 s + f3 s
  by_cases hs : s ∈ Icc (-1 : ℝ) 1
  · have hf1_eq : f1 s = ‖b s‖ ^ 2 := indicator_of_mem hs _
    linarith
  · have hbs : b s = ((1 / s : ℝ) : ℂ) := by
      simp [b, OMA.S_mo_278928.cutoffReciprocal, hsupp s hs]
    rw [hbs, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    have hcases : 1 < s ∨ s < -1 := by
      rw [mem_Icc, not_and_or, not_le, not_le] at hs
      exact hs.symm
    rcases hcases with hs1 | hs1
    · have hf2_eq : f2 s = s ^ (-2 : ℝ) := indicator_of_mem hs1 _
      have hsq : (1 / s) ^ 2 = s ^ (-2 : ℝ) := by
        rw [one_div, inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg (by linarith)]
        norm_num
      linarith
    · have hneg1 : (1 : ℝ) < -s := by linarith
      have hf3_eq : f3 s = (-s) ^ (-2 : ℝ) := indicator_of_mem hneg1 _
      have hsq : (1 / s) ^ 2 = (-s) ^ (-2 : ℝ) := by
        rw [show (1 / s) ^ 2 = (1 / (-s)) ^ 2 by ring]
        rw [one_div, inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg (by linarith)]
        norm_num
      linarith

private lemma eLpNorm_two_toReal_eq {h : ℝ → ℂ} (hh : MemLp h 2 (volume : Measure ℝ)) :
    (eLpNorm h 2 (volume : Measure ℝ)).toReal = (∫ s : ℝ, ‖h s‖ ^ 2) ^ (1 / 2 : ℝ) := by
  have hint : Integrable (fun s => ‖h s‖ ^ 2) volume :=
    (memLp_two_iff_integrable_sq_norm hh.aestronglyMeasurable).mp hh
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
  have h2r : (2 : ENNReal).toReal = 2 := by norm_num
  rw [h2r]
  have heq : (∫⁻ s : ℝ, ‖h s‖ₑ ^ (2 : ℝ)) = ENNReal.ofReal (∫ s : ℝ, ‖h s‖ ^ 2) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall fun _ => sq_nonneg _)]
    refine lintegral_congr fun s => ?_
    rw [← ofReal_norm, show ‖h s‖ ^ 2 = ‖h s‖ ^ (2 : ℝ) by norm_cast,
      ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num)]
  have hint_nn : 0 ≤ ∫ s : ℝ, ‖h s‖ ^ 2 := integral_nonneg fun _ => sq_nonneg _
  rw [heq, ENNReal.ofReal_rpow_of_nonneg hint_nn (by norm_num),
    ENNReal.toReal_ofReal (Real.rpow_nonneg hint_nn _)]

private lemma fourierChar_neg_sub_pos (w : ℝ) :
    (𝐞 (-w) : ℂ) - (𝐞 w : ℂ) = (-2 * Complex.I) * ((Real.sin (2 * Real.pi * w) : ℝ) : ℂ) := by
  simp only [Real.fourierChar_apply]
  have hrew : (↑(2 * Real.pi * -w) * Complex.I) = (↑(-(2 * Real.pi * w)) : ℂ) * Complex.I := by
    push_cast; ring
  have hrew2 : (↑(2 * Real.pi * w) * Complex.I) = (↑(2 * Real.pi * w) : ℂ) * Complex.I := by
    push_cast; ring
  rw [hrew, hrew2, Complex.exp_mul_I, Complex.exp_mul_I,
    ← Complex.ofReal_cos, ← Complex.ofReal_cos, ← Complex.ofReal_sin, ← Complex.ofReal_sin,
    Real.cos_neg, Real.sin_neg]
  push_cast
  ring

theorem OMA.solution : type_of% @OMA.S_mo_278928.main := by
  intro β hβ hsupp h1
  let b := OMA.S_mo_278928.cutoffReciprocal β
  have hb_cd : ContDiff ℝ ∞ b := b_contDiff hβ h1
  have hb_cont : Continuous b := hb_cd.continuous
  have hb_sq : Integrable (fun s => ‖b s‖ ^ 2) volume := b_sq_integrable hβ hsupp h1
  have hb : MemLp b 2 (volume : Measure ℝ) :=
    (memLp_two_iff_integrable_sq_norm hb_cont.aestronglyMeasurable).mpr hb_sq
  let bCompact : ℝ → ℂ := (Icc (-1 : ℝ) 1).indicator b
  have hbCompact_int : Integrable bCompact volume :=
    (hb_cont.continuousOn.integrableOn_compact isCompact_Icc).integrable_indicator measurableSet_Icc
  let M : ℝ := (∫ s : ℝ, ‖bCompact s‖) + 6
  let approxFn : ℕ → ℝ → ℂ := fun n s => ((smoothCutoff (s / (n + 1 : ℝ)) : ℝ) : ℂ) * b s
  have happrox_cd : ∀ n : ℕ, ContDiff ℝ ∞ (approxFn n) := fun n =>
    (Complex.ofRealCLM.contDiff.comp (smoothCutoff_contDiff.comp (contDiff_id.div_const _))).mul hb_cd
  have happrox_supp : ∀ n : ℕ, HasCompactSupport (approxFn n) := fun n => by
    refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_Icc (a := -2 * (n + 1 : ℝ)) (b := 2 * (n + 1 : ℝ))) ?_
    intro s hs
    rw [Function.mem_support] at hs
    have hχ : smoothCutoff (s / (n + 1 : ℝ)) ≠ 0 := by
      intro h0
      apply hs
      simp [approxFn, h0]
    have hlt : |s / (n + 1 : ℝ)| < 2 := by
      by_contra hge
      exact hχ (smoothCutoff_zero_of_two_le_abs (not_lt.mp hge))
    have hpos : (0 : ℝ) < (n + 1 : ℝ) := by positivity
    rw [abs_div, abs_of_pos hpos, div_lt_iff₀ hpos] at hlt
    have hab := abs_lt.mp hlt
    exact ⟨by linarith, by linarith⟩
  let approxS : ℕ → SchwartzMap ℝ ℂ := fun n => (happrox_supp n).toSchwartzMap (happrox_cd n)
  have happrox_bound : ∀ (n : ℕ) (ξ : ℝ), ‖(𝓕 (approxS n : SchwartzMap ℝ ℂ)) ξ‖ ≤ M := by
    intro n ξ
    rw [SchwartzMap.fourier_coe]
    let R : ℝ := n + 1
    have hR : 1 ≤ R := by dsimp [R]; linarith
    have hRpos : 0 < R := by linarith
    let bTail : ℝ → ℂ := (Icc (-1 : ℝ) 1)ᶜ.indicator fun s => ((smoothCutoff (s / R) / s : ℝ) : ℂ)
    have hsplit : (approxS n : ℝ → ℂ) = fun s => bCompact s + bTail s := by
      ext s
      change approxFn n s = bCompact s + bTail s
      by_cases hs : s ∈ Icc (-1 : ℝ) 1
      · have hs1 : |s / R| ≤ 1 := by
          rw [abs_div, abs_of_pos hRpos, div_le_one hRpos]
          have : |s| ≤ 1 := abs_le.mpr hs
          linarith
        have hχ1 : smoothCutoff (s / R) = 1 := smoothCutoff_one_of_abs_le_one hs1
        dsimp [approxFn]
        rw [show (↑n + 1 : ℝ) = R from rfl, hχ1]
        simp [bCompact, bTail, hs]
      · have hβ0 : β s = 0 := hsupp s hs
        dsimp [approxFn, bCompact, bTail, b, OMA.S_mo_278928.cutoffReciprocal, R]
        simp [hs, hβ0, div_eq_mul_inv]
    have hbTail_zero_outside : ∀ s, |s| ≥ 2 * R → bTail s = 0 := by
      intro s hmem
      have h2 : 2 ≤ |s / R| := by
        rw [abs_div, abs_of_pos hRpos, le_div_iff₀ hRpos]
        exact hmem
      by_cases hs : s ∈ Icc (-1 : ℝ) 1
      · simp [bTail, hs]
      · simp [bTail, hs, smoothCutoff_zero_of_two_le_abs h2]
    have hbTail_int : Integrable bTail volume := by
      have hbTail_bd : ∀ s, ‖bTail s‖ ≤ 1 := fun s => by
        by_cases hs : s ∈ Icc (-1 : ℝ) 1
        · simp [bTail, hs]
        · have hs1 : 1 < |s| := by
            by_contra hle
            exact hs (abs_le.mp (not_lt.mp hle))
          dsimp only [bTail]
          rw [indicator_of_mem hs, Complex.norm_real, Real.norm_eq_abs, abs_div,
            abs_of_nonneg (smoothCutoff_nonneg _)]
          exact div_le_one_of_le₀ ((smoothCutoff_le_one _).trans hs1.le) (abs_nonneg s)
      have hbTail_meas : AEStronglyMeasurable bTail volume := by
        refine AEStronglyMeasurable.indicator ?_ measurableSet_Icc.compl
        exact (Complex.continuous_ofReal.measurable.comp
          ((smoothCutoff_contDiff.continuous.measurable.comp (measurable_id.div_const R)).div
            measurable_id)).aestronglyMeasurable
      have hb_dom : Integrable ((Icc (-2 * R) (2 * R)).indicator fun _ => (1 : ℝ)) volume :=
        (continuousOn_const.integrableOn_compact isCompact_Icc).integrable_indicator measurableSet_Icc
      refine hb_dom.mono' hbTail_meas ?_
      filter_upwards with s
      by_cases hmem : s ∈ Icc (-2 * R) (2 * R)
      · rw [indicator_of_mem hmem]
        exact hbTail_bd s
      · have hge : |s| ≥ 2 * R := by
          rw [mem_Icc, not_and_or, not_le, not_le] at hmem
          rcases hmem with hlt | hgt
          · rw [abs_of_neg (by linarith)]; linarith
          · rw [abs_of_pos (by linarith)]; linarith
        rw [hbTail_zero_outside s hge, norm_zero]
        exact indicator_nonneg (fun _ _ => zero_le_one) s
    let e : ℝ → ℂ := fun s => (𝐞 (-inner ℝ s ξ) : ℂ)
    have he_cont : Continuous e :=
      Continuous.subtype_val (Real.continuous_fourierChar.comp (continuous_id.inner continuous_const).neg)
    have he_norm : ∀ s, ‖e s‖ = 1 := fun s => Circle.norm_coe _
    have hint_c : Integrable (fun s => e s * bCompact s) volume := by
      refine hbCompact_int.norm.mono' (he_cont.aestronglyMeasurable.mul hbCompact_int.aestronglyMeasurable) ?_
      filter_upwards with s
      simp [he_norm]
    have hint_t : Integrable (fun s => e s * bTail s) volume := by
      refine hbTail_int.norm.mono' (he_cont.aestronglyMeasurable.mul hbTail_int.aestronglyMeasurable) ?_
      filter_upwards with s
      simp [he_norm]
    rw [Real.fourier_eq]
    have h_int_split : (∫ s : ℝ, 𝐞 (-inner ℝ s ξ) • (approxS n : ℝ → ℂ) s) =
        (∫ s : ℝ, e s * bCompact s) + (∫ s : ℝ, e s * bTail s) := by
      have hfun : (fun s => 𝐞 (-inner ℝ s ξ) • (approxS n : ℝ → ℂ) s) =
          fun s => e s * bCompact s + e s * bTail s := by
        ext s
        rw [hsplit]
        change (𝐞 (-inner ℝ s ξ) : ℂ) * (bCompact s + bTail s) = e s * bCompact s + e s * bTail s
        dsimp [e]
        ring
      rw [hfun, integral_add hint_c hint_t]
    have h_bd_c : ‖∫ s : ℝ, e s * bCompact s‖ ≤ ∫ s : ℝ, ‖bCompact s‖ := by
      calc
        ‖∫ s : ℝ, e s * bCompact s‖ ≤ ∫ s : ℝ, ‖e s * bCompact s‖ := norm_integral_le_integral_norm _
        _ = ∫ s : ℝ, ‖bCompact s‖ := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun s => ?_)
          dsimp only
          rw [norm_mul, he_norm, one_mul]
    have h_bd_t : ‖∫ s : ℝ, e s * bTail s‖ ≤ 6 := by
      let F : ℝ → ℂ := fun s => e s * bTail s
      have h_eq_ioc : (∫ s : ℝ, F s) = ∫ s in Ioc (-2 * R) (2 * R), F s := by
        refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun s hs => ?_).symm
        have hge : |s| ≥ 2 * R := by
          rw [mem_Ioc, not_and_or, not_lt, not_le] at hs
          rcases hs with hle | hgt
          · rw [abs_of_nonpos (by linarith)]; linarith
          · rw [abs_of_pos (by linarith)]; linarith
        simp [F, hbTail_zero_outside s hge]
      have h_eq_int : (∫ s : ℝ, F s) = ∫ s in (-2 * R)..(2 * R), F s := by
        rw [h_eq_ioc, intervalIntegral.integral_of_le (by linarith)]
      have hF_i1 : IntervalIntegrable F volume (-2 * R) 0 := hint_t.intervalIntegrable
      have hF_i2 : IntervalIntegrable F volume 0 (2 * R) := hint_t.intervalIntegrable
      have hF_neg_int : IntervalIntegrable (fun s => F (-s)) volume 0 (2 * R) :=
        (hint_t.comp_neg).intervalIntegrable
      have h_split0 : (∫ s in (-2 * R)..(2 * R), F s) =
          ∫ s in (0 : ℝ)..(2 * R), (F (-s) + F s) := by
        rw [← intervalIntegral.integral_add_adjacent_intervals hF_i1 hF_i2]
        have hneg_eq : (∫ s in (-2 * R)..(0 : ℝ), F s) = ∫ s in (0 : ℝ)..(2 * R), F (-s) := by
          have hc := intervalIntegral.integral_comp_neg F (a := (0 : ℝ)) (b := 2 * R)
          rw [neg_zero, ← neg_mul] at hc
          exact hc.symm
        rw [hneg_eq, intervalIntegral.integral_add hF_neg_int hF_i2]
      have hF_s1 : IntervalIntegrable (fun s => F (-s) + F s) volume 0 1 :=
        (hF_neg_int.add hF_i2).mono_set (by rw [uIcc_of_le zero_le_one, uIcc_of_le (by linarith)]; exact Icc_subset_Icc_right (by linarith))
      have hF_s2 : IntervalIntegrable (fun s => F (-s) + F s) volume 1 (2 * R) :=
        (hF_neg_int.add hF_i2).mono_set (by rw [uIcc_of_le (by linarith), uIcc_of_le (by linarith)]; exact Icc_subset_Icc_left zero_le_one)
      have h01 : (∫ s in (0 : ℝ)..(1 : ℝ), (F (-s) + F s)) = 0 := by
        rw [intervalIntegral.integral_of_le zero_le_one]
        refine setIntegral_eq_zero_of_forall_eq_zero fun s hs => ?_
        have hs1 : s ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [hs.1], hs.2⟩
        have hs2 : -s ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [hs.2], by linarith [hs.1]⟩
        simp [F, bTail, hs1, hs2]
      have h_eq_1R : (∫ s : ℝ, F s) =
          (-2 * Complex.I) * ((∫ s in (1 : ℝ)..(2 * R),
            (smoothCutoff (s / R) / s) * Real.sin (2 * Real.pi * ξ * s) : ℝ) : ℂ) := by
        rw [h_eq_int, h_split0, ← intervalIntegral.integral_add_adjacent_intervals hF_s1 hF_s2, h01, zero_add]
        rw [intervalIntegral.integral_of_le (by linarith), intervalIntegral.integral_of_le (by linarith)]
        have hcongr : (∫ s in Ioc (1 : ℝ) (2 * R), (F (-s) + F s)) =
            ∫ s in Ioc (1 : ℝ) (2 * R),
              (-2 * Complex.I) * (((smoothCutoff (s / R) / s) * Real.sin (2 * Real.pi * ξ * s) : ℝ) : ℂ) := by
          refine setIntegral_congr_fun measurableSet_Ioc fun s hs => ?_
          have hs_gt : 1 < s := hs.1
          have hnot1 : s ∉ Icc (-1 : ℝ) 1 := fun h => by linarith [h.2]
          have hnot2 : -s ∉ Icc (-1 : ℝ) 1 := fun h => by linarith [h.1]
          have hbt1 : bTail s = ((smoothCutoff (s / R) / s : ℝ) : ℂ) := by
            simp [bTail, hnot1]
          have hbt2 : bTail (-s) = -((smoothCutoff (s / R) / s : ℝ) : ℂ) := by
            dsimp only [bTail]
            rw [indicator_of_mem (mem_compl hnot2), neg_div, smoothCutoff_neg, div_neg, Complex.ofReal_neg]
          have he1 : e s = (𝐞 (-(s * ξ)) : ℂ) := by
            simp [e, mul_comm]
          have he2 : e (-s) = (𝐞 (s * ξ) : ℂ) := by
            simp [e, mul_comm]
          dsimp [F]
          rw [he1, he2, hbt1, hbt2]
          calc
            (𝐞 (s * ξ) : ℂ) * -((smoothCutoff (s / R) / s : ℝ) : ℂ) +
                (𝐞 (-(s * ξ)) : ℂ) * ((smoothCutoff (s / R) / s : ℝ) : ℂ)
                = ((𝐞 (-(s * ξ)) : ℂ) - (𝐞 (s * ξ) : ℂ)) * ((smoothCutoff (s / R) / s : ℝ) : ℂ) := by ring
            _ = (-2 * Complex.I * ((Real.sin (2 * Real.pi * (s * ξ)) : ℝ) : ℂ)) *
                  ((smoothCutoff (s / R) / s : ℝ) : ℂ) := by rw [fourierChar_neg_sub_pos]
            _ = (-2 * Complex.I) * (((smoothCutoff (s / R) / s) * Real.sin (2 * Real.pi * ξ * s) : ℝ) : ℂ) := by
                  rw [show (2 * Real.pi * (s * ξ)) = 2 * Real.pi * ξ * s by ring]
                  push_cast
                  ring
        rw [hcongr, integral_const_mul]
        congr 1
        have hcontR : ContinuousOn (fun s => (smoothCutoff (s / R) / s) * Real.sin (2 * Real.pi * ξ * s))
            (Icc 1 (2 * R)) := by
          refine (ContinuousOn.div (smoothCutoff_contDiff.continuous.comp (continuous_id.div_const R)).continuousOn
            continuousOn_id fun s hs => by dsimp; linarith [hs.1]).mul
            (Real.continuous_sin.comp (continuous_const.mul continuous_id)).continuousOn
        have hintR : IntegrableOn (fun s => (smoothCutoff (s / R) / s) * Real.sin (2 * Real.pi * ξ * s))
            (Ioc 1 (2 * R)) volume :=
          (hcontR.integrableOn_Icc (μ := volume)).mono_set Ioc_subset_Icc_self
        have hcomp := Complex.ofRealCLM.integral_comp_comm hintR
        simp only [Complex.ofRealCLM_apply] at hcomp
        first | exact hcomp | exact hcomp.symm
      rw [h_eq_1R, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have hnormI : ‖(-2 * Complex.I : ℂ)‖ = 2 := by
        rw [norm_mul, norm_neg, Complex.norm_ofNat, Complex.norm_I, mul_one]
      rw [hnormI]
      have hsin := sin_freq_cutoff_integral_bound (R := R) (w := 2 * Real.pi * ξ) hR
      linarith
    rw [h_int_split]
    exact (norm_add_le _ _).trans (add_le_add h_bd_c h_bd_t)
  have htend_int : Filter.Tendsto (fun n => ∫ s : ℝ, ‖approxFn n s - b s‖ ^ 2) Filter.atTop (nhds 0) := by
    have hzero : (0 : ℝ) = ∫ _ : ℝ, (0 : ℝ) := by simp
    rw [hzero]
    refine tendsto_integral_of_dominated_convergence (fun s => ‖b s‖ ^ 2) ?_ hb_sq ?_ ?_
    · intro n
      exact (((happrox_cd n).continuous.sub hb_cont).norm.pow 2).aestronglyMeasurable
    · intro n
      refine Filter.Eventually.of_forall fun s => ?_
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      have hsub : approxFn n s - b s = ((smoothCutoff (s / (n + 1 : ℝ)) - 1 : ℝ) : ℂ) * b s := by
        dsimp [approxFn]
        push_cast
        ring
      rw [hsub, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow]
      have hle1 : |smoothCutoff (s / (n + 1 : ℝ)) - 1| ^ 2 ≤ 1 := by
        have h0 : 0 ≤ smoothCutoff (s / (n + 1 : ℝ)) := smoothCutoff_nonneg _
        have h1' : smoothCutoff (s / (n + 1 : ℝ)) ≤ 1 := smoothCutoff_le_one _
        have habs : |smoothCutoff (s / (n + 1 : ℝ)) - 1| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
        nlinarith [abs_nonneg (smoothCutoff (s / (n + 1 : ℝ)) - 1)]
      nlinarith [sq_nonneg ‖b s‖]
    · refine Filter.Eventually.of_forall fun s => ?_
      refine tendsto_atTop_of_eventually_const (i₀ := Nat.ceil |s|) fun n hn => ?_
      have hpos : (0 : ℝ) < (n + 1 : ℝ) := by positivity
      have hleR : |s| ≤ (n + 1 : ℝ) := by
        have : |s| ≤ (n : ℝ) := (Nat.ceil_le.mp hn).trans (by exact_mod_cast le_rfl)
        linarith
      have hs1 : |s / (n + 1 : ℝ)| ≤ 1 := by
        rw [abs_div, abs_of_pos hpos, div_le_one hpos]
        exact hleR
      simp [approxFn, smoothCutoff_one_of_abs_le_one hs1]
  have htend_L2 : Filter.Tendsto (fun n => (approxS n).toLp 2 (volume : Measure ℝ)) Filter.atTop (nhds (hb.toLp b)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hnorm_eq : (fun n => ‖(approxS n).toLp 2 (volume : Measure ℝ) - hb.toLp b‖) =
        fun n => (∫ s : ℝ, ‖approxFn n s - b s‖ ^ 2) ^ (1 / 2 : ℝ) := by
      ext n
      have hmem : MemLp (approxFn n) 2 (volume : Measure ℝ) := (approxS n).memLp 2 volume
      have hsub : (approxS n).toLp 2 (volume : Measure ℝ) - hb.toLp b =
          MemLp.toLp (fun s => approxFn n s - b s) (hmem.sub hb) := by
        exact (MemLp.toLp_sub hmem hb).symm
      rw [congrArg norm hsub, Lp.norm_toLp]
      exact eLpNorm_two_toReal_eq (hmem.sub hb)
    rw [hnorm_eq]
    have h0pow : (0 : ℝ) ^ (1 / 2 : ℝ) = 0 := Real.zero_rpow (by norm_num)
    rw [← h0pow]
    exact (Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 1 / 2)).continuousAt.tendsto.comp htend_int
  have htend_F : Filter.Tendsto (fun n => 𝓕 ((approxS n).toLp 2 (volume : Measure ℝ)))
      Filter.atTop (nhds (𝓕 (hb.toLp b))) :=
    ContinuousFourier.continuous_fourier.continuousAt.tendsto.comp htend_L2
  obtain ⟨ns, _, hns_ae⟩ := (tendstoInMeasure_of_tendsto_Lp htend_F).exists_seq_tendsto_ae
  have hcoe_ae : ∀ k, ((𝓕 ((approxS (ns k)).toLp 2 (volume : Measure ℝ)) : Lp ℂ 2 volume) : ℝ → ℂ) =ᵐ[volume]
      ((𝓕 (approxS (ns k)) : SchwartzMap ℝ ℂ) : ℝ → ℂ) := fun k => by
    rw [SchwartzMap.toLp_fourier_eq]
    exact (𝓕 (approxS (ns k)) : SchwartzMap ℝ ℂ).coeFn_toLp 2 volume
  have hae_bd : ∀ᵐ ξ : ℝ ∂volume, ‖((𝓕 (hb.toLp b) : Lp ℂ 2 volume) : ℝ → ℂ) ξ‖ ≤ M := by
    filter_upwards [hns_ae, ae_all_iff.mpr hcoe_ae] with ξ hlim heq
    have hnorm_lim : Filter.Tendsto
        (fun k => ‖((𝓕 ((approxS (ns k)).toLp 2 volume) : Lp ℂ 2 volume) : ℝ → ℂ) ξ‖)
        Filter.atTop (nhds ‖((𝓕 (hb.toLp b) : Lp ℂ 2 volume) : ℝ → ℂ) ξ‖) :=
      continuous_norm.continuousAt.tendsto.comp hlim
    refine le_of_tendsto hnorm_lim (Filter.Eventually.of_forall fun k => ?_)
    rw [heq k]
    exact happrox_bound (ns k) ξ
  let Fb : ℝ → ℂ := (𝓕 (hb.toLp b) : Lp ℂ 2 volume)
  let g : ℝ → ℂ := fun ξ => if ‖Fb ξ‖ ≤ M then Fb ξ else 0
  have hM_nonneg : 0 ≤ M := add_nonneg (integral_nonneg fun s => norm_nonneg (bCompact s)) (by norm_num)
  have hg_bd : ∀ ξ : ℝ, ‖g ξ‖ ≤ M := fun ξ => by
    dsimp [g]
    split_ifs with h
    · exact h
    · simpa using hM_nonneg
  have hg_ae : Fb =ᵐ[volume] g := by
    filter_upwards [hae_bd] with ξ hξ
    dsimp [g, Fb]
    simp [hξ]
  refine ⟨hb, g, 2 * M, hg_ae, 1, zero_lt_one, ?_⟩
  intro T _ τ
  calc
    ‖g (T * (τ - 1 / 2) / (2 * Real.pi)) - g (T * (τ + 1 / 2) / (2 * Real.pi))‖
        ≤ ‖g (T * (τ - 1 / 2) / (2 * Real.pi))‖ + ‖g (T * (τ + 1 / 2) / (2 * Real.pi))‖ :=
          norm_sub_le _ _
    _ ≤ M + M := add_le_add (hg_bd _) (hg_bd _)
    _ = 2 * M := by ring
