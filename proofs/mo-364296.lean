import OMAStatements.S_mo_364296
import Mathlib

namespace W292C

open MeasureTheory Set

lemma claimA (g : ℝ → ℂ) (hc : Continuous g) (R : ℝ) (hR : 0 ≤ R)
    (hz : ∀ x, R < |x| → g x = 0) (hbv : BoundedVariationOn g univ) (h : ℝ) (hh : 0 < h) :
    ∫ x, ‖g x - g (x + h)‖ ≤ h * (eVariationOn g univ).toReal := by
  set a := -R - h with ha
  set b := R with hb
  have hab : a ≤ b := by rw [ha, hb]; linarith
  have hout : ∀ x ∉ Icc a b, ‖g x - g (x + h)‖ = 0 := by
    intro x hx
    rw [mem_Icc, not_and_or, not_le, not_le] at hx
    rcases hx with hx | hx
    · rw [hz x (by rw [abs_of_neg (by linarith)]; linarith), hz (x + h) (by rw [abs_of_neg (by linarith)]; linarith)]
      simp
    · rw [hz x (by rw [abs_of_pos (by linarith)]; linarith), hz (x + h) (by rw [abs_of_pos (by linarith)]; linarith)]
      simp
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hout, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hab]
  set V := (eVariationOn g univ).toReal with hV
  have hfin : ∀ t, eVariationOn g (univ ∩ Icc a t) ≠ ⊤ := fun t =>
    ne_top_of_le_ne_top hbv (eVariationOn.mono g (subset_univ _))
  set v : ℝ → ℝ := fun t => (eVariationOn g (univ ∩ Icc a t)).toReal with hv
  have vmono : Monotone v := by
    intro s t hst
    exact ENNReal.toReal_mono (hfin t) (eVariationOn.mono g (inter_subset_inter_right _ (Icc_subset_Icc le_rfl hst)))
  have vle : ∀ t, v t ≤ V := fun t => ENNReal.toReal_mono hbv (eVariationOn.mono g (subset_univ _))
  have vnn : ∀ t, 0 ≤ v t := fun t => ENNReal.toReal_nonneg
  have key : ∀ x ∈ uIcc a b, ‖g x - g (x + h)‖ ≤ v (x + h) - v x := by
    intro x hx
    rw [uIcc_of_le hab] at hx
    have e := eVariationOn.Icc_add_Icc g (s := univ) hx.1 (by linarith : x ≤ x + h) (mem_univ x)
    have hfin2 : eVariationOn g (univ ∩ Icc x (x + h)) ≠ ⊤ :=
      ne_top_of_le_ne_top hbv (eVariationOn.mono g (subset_univ _))
    have : v (x + h) = v x + (eVariationOn g (univ ∩ Icc x (x + h))).toReal := by
      simp only [hv]; rw [← e, ENNReal.toReal_add (hfin x) hfin2]
    rw [this, ← dist_eq_norm]
    have hb2 : BoundedVariationOn g (univ ∩ Icc x (x + h)) :=
      ne_top_of_le_ne_top hbv (eVariationOn.mono g (subset_univ _))
    have := hb2.dist_le (x := x) (y := x + h) ⟨mem_univ _, left_mem_Icc.mpr (by linarith)⟩
      ⟨mem_univ _, right_mem_Icc.mpr (by linarith)⟩
    linarith
  have ii : ∀ p q : ℝ, IntervalIntegrable v volume p q := fun p q => vmono.intervalIntegrable
  have ii2 : IntervalIntegrable (fun x => v (x + h)) volume a b :=
    (vmono.comp (fun s t hst => by linarith : Monotone fun x : ℝ => x + h)).intervalIntegrable
  have step1 : ∫ x in a..b, ‖g x - g (x + h)‖ ≤ ∫ x in a..b, (v (x + h) - v x) := by
    apply intervalIntegral.integral_mono_on_of_le_Ioo hab
    · exact (by fun_prop : Continuous fun x => ‖g x - g (x + h)‖).intervalIntegrable _ _
    · exact ii2.sub (ii a b)
    · intro x hx; exact key x (by rw [uIcc_of_le hab]; exact Ioo_subset_Icc_self hx)
  have step2 : ∫ x in a..b, (v (x + h) - v x) = (∫ x in b..b + h, v x) - ∫ x in a..a + h, v x := by
    rw [intervalIntegral.integral_sub ii2 (ii a b), intervalIntegral.integral_comp_add_right]
    have e1 := intervalIntegral.integral_add_adjacent_intervals (ii a (a + h)) (ii (a + h) (b + h))
    have e2 := intervalIntegral.integral_add_adjacent_intervals (ii a b) (ii b (b + h))
    linarith
  have step3 : ∫ x in b..b + h, v x ≤ h * V := by
    have := intervalIntegral.integral_mono_on (by linarith : b ≤ b + h) (ii b (b + h))
      (intervalIntegrable_const (c := V)) (fun x _ => vle x)
    simp only [intervalIntegral.integral_const, smul_eq_mul] at this
    linarith
  have step4 : 0 ≤ ∫ x in a..a + h, v x :=
    intervalIntegral.integral_nonneg (by linarith) (fun x _ => vnn x)
  linarith

end W292C

namespace W292C
open MeasureTheory Set
open scoped FourierTransform

lemma claimB (g : ℝ → ℂ) (hg : Integrable g) (ξ : ℝ) (hξ : ξ ≠ 0) :
    2 * ‖𝓕 g ξ‖ ≤ ∫ x, ‖g x - g (x + 1 / (2 * |ξ|))‖ := by
  set h := 1 / (2 * |ξ|) with hh
  set E : ℝ → ℂ := fun x => Complex.exp (↑(-2 * Real.pi * x * ξ) * Complex.I) with hE
  have hEn : ∀ x, ‖E x‖ = 1 := fun x => by
    simp only [hE]; exact Complex.norm_exp_ofReal_mul_I _
  have hshift : ∀ x, E (x + h) = - E x := by
    intro x
    simp only [hE]
    have : (↑(-2 * Real.pi * (x + h) * ξ) * Complex.I : ℂ) =
        ↑(-2 * Real.pi * x * ξ) * Complex.I + (↑(-2 * Real.pi * h * ξ) * Complex.I) := by
      push_cast; ring
    rw [this, Complex.exp_add]
    have hhx : h * ξ = 1 / 2 ∨ h * ξ = -(1 / 2) := by
      rcases lt_or_gt_of_ne hξ with hn | hp
      · right; rw [hh, abs_of_neg hn]; field_simp
      · left; rw [hh, abs_of_pos hp]; field_simp
    have hm1 : Complex.exp (↑(-2 * Real.pi * h * ξ) * Complex.I) = -1 := by
      rcases hhx with e | e
      · have : (↑(-2 * Real.pi * h * ξ) * Complex.I : ℂ) = -(↑Real.pi * Complex.I) := by
          have : -2 * Real.pi * h * ξ = -Real.pi := by rw [mul_assoc, e]; ring
          rw [this]; push_cast; ring
        rw [this, Complex.exp_neg, Complex.exp_pi_mul_I]; norm_num
      · have : (↑(-2 * Real.pi * h * ξ) * Complex.I : ℂ) = ↑Real.pi * Complex.I := by
          have : -2 * Real.pi * h * ξ = Real.pi := by rw [mul_assoc, e]; ring
          rw [this]
        rw [this, Complex.exp_pi_mul_I]
    rw [hm1]; ring
  have hF : 𝓕 g ξ = ∫ x, E x • g x := Real.fourier_real_eq_integral_exp_smul g ξ
  have hEc : Continuous E := by simp only [hE]; fun_prop
  have hint : Integrable (fun x => E x • g x) := by
    refine hg.bdd_mul (c := 1) hEc.aestronglyMeasurable (Filter.Eventually.of_forall fun x => (hEn x).le)
  have hsh : ∫ x, E (x + h) • g (x + h) = ∫ x, E x • g x :=
    integral_add_right_eq_self (fun x => E x • g x) h
  simp_rw [hshift, neg_smul, integral_neg] at hsh
  have hint2 : Integrable (fun x => E x • g (x + h)) := by
    refine (hg.comp_add_right h).bdd_mul (c := 1) hEc.aestronglyMeasurable (Filter.Eventually.of_forall fun x => (hEn x).le)
  have h2 : 2 * 𝓕 g ξ = ∫ x, E x • (g x - g (x + h)) := by
    simp_rw [smul_sub]
    rw [integral_sub hint hint2, hF]
    linear_combination -hsh
  have : ‖2 * 𝓕 g ξ‖ ≤ ∫ x, ‖g x - g (x + h)‖ := by
    rw [h2]
    refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
    congr 1; ext x; rw [norm_smul, hEn, one_mul]
  rw [norm_mul] at this; simpa using this

end W292C

open MeasureTheory in
open scoped FourierTransform in
theorem OMA.solution : type_of% @OMA.S_mo_364296.main := by
  intro f _ hcs hcd hbv
  have hfc : Continuous f := hcd.continuous
  have hgc : Continuous (deriv f) := hcd.continuous_deriv le_rfl
  have hgcs : HasCompactSupport (deriv f) := hcs.deriv
  have hfi : Integrable f := hfc.integrable_of_hasCompactSupport hcs
  have hgi : Integrable (deriv f) := hgc.integrable_of_hasCompactSupport hgcs
  refine ⟨hgi, ?_⟩
  have hdiff : Differentiable ℝ f := hcd.differentiable (by norm_num)
  have hFD := Real.fourier_deriv hfi hdiff hgi
  obtain ⟨R0, hR0⟩ := hgcs.isCompact.isBounded.subset_closedBall 0
  set R := max R0 0 with hRdef
  have hz : ∀ x, R < |x| → deriv f x = 0 := by
    intro x hx
    apply image_eq_zero_of_notMem_tsupport
    intro hm
    have := hR0 hm
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at this
    have : R0 ≤ R := le_max_left _ _
    linarith
  set V := (eVariationOn (deriv f) Set.univ).toReal with hV
  set A := ∫ x, ‖f x‖ with hA
  have hVnn : 0 ≤ V := ENNReal.toReal_nonneg
  have hAnn : 0 ≤ A := integral_nonneg (fun x => norm_nonneg _)
  have hcont : Continuous (𝓕 f) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar continuous_inner hfi
  refine Integrable.mono' ((integrable_inv_one_add_sq).const_mul (2 * A + 2 * V))
    hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun ξ => ?_)
  have hpos : 0 < 1 + ξ ^ 2 := by positivity
  have hA1 : ‖𝓕 f ξ‖ ≤ A := VectorFourier.norm_fourierIntegral_le_integral_norm _ _ _ _ _
  rcases le_or_gt |ξ| 1 with hs | hl
  · have : ξ ^ 2 ≤ 1 := by nlinarith [abs_nonneg ξ, sq_abs ξ]
    rw [← div_eq_mul_inv, le_div_iff₀ hpos]
    nlinarith [norm_nonneg (𝓕 f ξ)]
  · have hξ : ξ ≠ 0 := by intro h; rw [h, abs_zero] at hl; linarith
    have hB := W292C.claimB (deriv f) hgi ξ hξ
    have hhp : 0 < 1 / (2 * |ξ|) := by positivity
    have hA' := W292C.claimA (deriv f) hgc R (le_max_right _ _) hz hbv _ hhp
    rw [hFD] at hB
    simp only at hB
    rw [norm_smul] at hB
    have hn : ‖(2 * (Real.pi : ℂ) * Complex.I * (ξ : ℂ))‖ = 2 * Real.pi * |ξ| := by
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, Complex.norm_real, Complex.norm_ofNat,
        Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos Real.pi_pos]; ring
    rw [hn] at hB
    have hb : 2 * (2 * Real.pi * |ξ| * ‖𝓕 f ξ‖) ≤ V / (2 * |ξ|) := by
      calc _ ≤ _ := hB
        _ ≤ _ := hA'
        _ = _ := by ring
    have hax : 0 < |ξ| := abs_pos.mpr hξ
    have hsq : |ξ| ^ 2 = ξ ^ 2 := sq_abs ξ
    have hb2 : 8 * Real.pi * ξ ^ 2 * ‖𝓕 f ξ‖ ≤ V := by
      rw [le_div_iff₀ (by positivity)] at hb
      have : 2 * (2 * Real.pi * |ξ| * ‖𝓕 f ξ‖) * (2 * |ξ|) = 8 * Real.pi * ξ ^ 2 * ‖𝓕 f ξ‖ := by
        rw [← hsq]; ring
      linarith
    have hpi : 3 < Real.pi := Real.pi_gt_three
    rw [← div_eq_mul_inv, le_div_iff₀ hpos]
    have hx1 : 1 ≤ ξ ^ 2 := by nlinarith
    nlinarith [norm_nonneg (𝓕 f ξ), mul_nonneg (norm_nonneg (𝓕 f ξ)) (sq_nonneg ξ)]
