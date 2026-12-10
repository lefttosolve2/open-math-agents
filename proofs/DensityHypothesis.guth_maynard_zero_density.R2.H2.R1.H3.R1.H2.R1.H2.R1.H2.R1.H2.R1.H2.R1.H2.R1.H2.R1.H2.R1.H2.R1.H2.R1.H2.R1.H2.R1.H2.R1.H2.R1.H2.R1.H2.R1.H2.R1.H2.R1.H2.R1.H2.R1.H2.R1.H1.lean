import OMAReductions.R_DensityHypothesis_guth_maynard_zero_density_R2_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
# Unconditional Proof of Van der Corput Stationary-Phase Dispersion (`280 / √Δ`) & Sparse-Window Closure (`|W'| ≤ 5 N^(2/5)`)

Proves `DensityHypothesis.guth_maynard_zero_density.R2.H2.R1.H3.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1` (`0 sorryAx`).
-/

open Complex Finset MeasureTheory
open scoped BigOperators

private noncomputable def wEnv (u : ℝ) : ℝ :=
  (16 / 9 : ℝ) * (u - 1 / 2) ^ (2 : ℕ) * (5 / 2 - u) ^ (2 : ℕ)

private noncomputable def wEnv1 (u : ℝ) : ℝ :=
  -(64 / 9 : ℝ) * (u - 3 / 2) * (1 - (u - 3 / 2) ^ (2 : ℕ))

private lemma wEnv_eq_centered (u : ℝ) :
    wEnv u = (16 / 9 : ℝ) * (1 - (u - 3 / 2) ^ (2 : ℕ)) ^ (2 : ℕ) := by
  unfold wEnv; ring

private lemma hasDerivAt_wEnv (u : ℝ) : HasDerivAt wEnv (wEnv1 u) u := by
  have hEq : wEnv = fun x => (16 / 9 : ℝ) * (1 - (x - 3 / 2) ^ (2 : ℕ)) ^ (2 : ℕ) := by
    ext x; exact wEnv_eq_centered x
  rw [hEq]
  have h1 : HasDerivAt (fun x : ℝ => x - 3 / 2) 1 u := (hasDerivAt_id u).sub_const (3 / 2)
  have h2 : HasDerivAt (fun x : ℝ => 1 - (x - 3 / 2) ^ (2 : ℕ))
      (0 - ((2 : ℕ) * (u - 3 / 2) ^ (2 - 1) * 1)) u :=
    (hasDerivAt_const u (1 : ℝ)).sub (h1.pow 2)
  have h3 := (h2.pow 2).const_mul (16 / 9 : ℝ)
  exact h3.congr_deriv (by unfold wEnv1; ring)

private lemma wEnv_bounds_on_Icc {u : ℝ} (hu : u ∈ Set.Icc (1 / 2 : ℝ) (5 / 2 : ℝ)) :
    |wEnv u| ≤ 2 ∧ |wEnv1 u| ≤ 8 := by
  rcases hu with ⟨hLo, hHi⟩
  let y : ℝ := u - 3 / 2
  have hyLo : -1 ≤ y := by dsimp only [y]; linarith
  have hyHi : y ≤ 1 := by dsimp only [y]; linarith
  have hySqLe1 : y ^ (2 : ℕ) ≤ 1 := by nlinarith
  have hySqNN : 0 ≤ y ^ (2 : ℕ) := sq_nonneg y
  have hOneSubNN : 0 ≤ 1 - y ^ (2 : ℕ) := by linarith
  have hOneSubLe1 : 1 - y ^ (2 : ℕ) ≤ 1 := by linarith
  refine ⟨?_, ?_⟩
  · rw [wEnv_eq_centered]
    have hwNN : 0 ≤ (16 / 9 : ℝ) * (1 - y ^ (2 : ℕ)) ^ (2 : ℕ) := by positivity
    rw [abs_of_nonneg hwNN]
    have hSqLe1 : (1 - y ^ (2 : ℕ)) ^ (2 : ℕ) ≤ 1 := by nlinarith
    nlinarith
  · have hEq : wEnv1 u = -(64 / 9 : ℝ) * y * (1 - y ^ (2 : ℕ)) := rfl
    rw [hEq, abs_mul, abs_mul, show |-(64 / 9 : ℝ)| = 64 / 9 by norm_num,
      abs_of_nonneg hOneSubNN]
    have hyAbs : |y| ≤ 1 := abs_le.mpr ⟨hyLo, hyHi⟩
    have hProd : |y| * (1 - y ^ (2 : ℕ)) ≤ 1 := mul_le_one₀ hyAbs hOneSubNN hOneSubLe1
    nlinarith

private lemma vdc_monotone_subinterval
    {Δ Ω m c d : ℝ} (hΔ : 0 < Δ) (hm : 0 < m)
    (hcLo : (1 / 2 : ℝ) ≤ c) (hcd : c ≤ d) (hdHi : d ≤ (5 / 2 : ℝ))
    (hSign : (∀ u ∈ Set.Icc c d, m ≤ Δ / u - Ω) ∨ (∀ u ∈ Set.Icc c d, Δ / u - Ω ≤ -m)) :
    ‖∫ u in c..d,
        ((wEnv u : ℝ) : ℂ) *
          Complex.exp (((Δ * Real.log u - Ω * u : ℝ) : ℂ) * Complex.I)‖ ≤ 22 / m := by
  let Φ : ℝ → ℝ := fun u => Δ * Real.log u - Ω * u
  let g : ℝ → ℝ := fun u => Δ / u - Ω
  let g1 : ℝ → ℝ := fun u => -Δ / u ^ (2 : ℕ)
  let E : ℝ → ℂ := fun u => Complex.exp (((Φ u : ℝ) : ℂ) * Complex.I)
  let q : ℝ → ℝ := fun u => (wEnv1 u * g u - wEnv u * g1 u) / g u ^ (2 : ℕ)
  let A : ℝ → ℂ := fun u => (-Complex.I * ((wEnv u / g u : ℝ) : ℂ)) * E u
  let A' : ℝ → ℂ := fun u => (((wEnv u : ℝ) : ℂ) + (-Complex.I * ((q u : ℝ) : ℂ))) * E u
  have hgAbs : ∀ u ∈ Set.Icc c d, m ≤ |g u| ∧ g u ≠ 0 := by
    intro u hu
    rcases hSign with hPos | hNeg
    · have h1 := hPos u hu
      exact ⟨le_trans h1 (le_abs_self _), (lt_of_lt_of_le hm h1).ne'⟩
    · have h1 := hNeg u hu
      have h2 : m ≤ -(g u) := by linarith
      exact ⟨le_trans h2 (neg_le_abs _), (lt_of_le_of_lt h1 (neg_lt_zero.mpr hm)).ne⟩
  have hDerivG : ∀ u ∈ Set.Icc c d, HasDerivAt g (g1 u) u := by
    intro u hu
    have huNe : u ≠ 0 := (lt_of_lt_of_le (by norm_num) (le_trans hcLo hu.1)).ne'
    have hEq : g = fun x : ℝ => Δ * x⁻¹ - Ω := by
      ext x; dsimp only [g]; rw [div_eq_mul_inv]
    rw [hEq]
    have hd := ((hasDerivAt_inv huNe).const_mul Δ).sub (hasDerivAt_const u Ω)
    exact hd.congr_deriv (by dsimp only [g1]; ring)
  have hDerivA : ∀ u ∈ Set.uIcc c d, HasDerivAt A (A' u) u := by
    intro u huU
    have hu : u ∈ Set.Icc c d := by rwa [Set.uIcc_of_le hcd] at huU
    have huNe : u ≠ 0 := (lt_of_lt_of_le (by norm_num) (le_trans hcLo hu.1)).ne'
    have hgNe : g u ≠ 0 := (hgAbs u hu).2
    have hΦ : HasDerivAt Φ (g u) u := by
      have hd := ((Real.hasDerivAt_log huNe).const_mul Δ).sub ((hasDerivAt_id u).const_mul Ω)
      exact hd.congr_deriv (by dsimp only [g]; ring)
    have hE : HasDerivAt E (E u * (((g u : ℝ) : ℂ) * Complex.I)) u :=
      (((hΦ.ofReal_comp).mul_const Complex.I).cexp)
    have hDiv : HasDerivAt (fun x => wEnv x / g x) (q u) u :=
      (hasDerivAt_wEnv u).div (hDerivG u hu) hgNe
    have hCoef : HasDerivAt (fun x => -Complex.I * ((wEnv x / g x : ℝ) : ℂ))
        (-Complex.I * ((q u : ℝ) : ℂ)) u :=
      (hDiv.ofReal_comp).const_mul (-Complex.I)
    have hProd := hCoef.mul hE
    refine hProd.congr_deriv ?_
    have hCancel : ((wEnv u / g u : ℝ) : ℂ) * ((g u : ℝ) : ℂ) = ((wEnv u : ℝ) : ℂ) := by
      push_cast
      exact div_mul_cancel₀ _ (by exact_mod_cast hgNe)
    have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
    dsimp only [A']
    calc (-Complex.I * ((q u : ℝ) : ℂ)) * E u +
          (-Complex.I * ((wEnv u / g u : ℝ) : ℂ)) * (E u * (((g u : ℝ) : ℂ) * Complex.I))
        = (-Complex.I * ((q u : ℝ) : ℂ) +
            (-Complex.I * Complex.I) * (((wEnv u / g u : ℝ) : ℂ) * ((g u : ℝ) : ℂ))) * E u := by
          ring
      _ = (((wEnv u : ℝ) : ℂ) + (-Complex.I * ((q u : ℝ) : ℂ))) * E u := by
          rw [hCancel]
          linear_combination -(((wEnv u : ℝ) : ℂ) * E u) * hI2
  have hContAtE : ∀ u ∈ Set.Icc c d, ContinuousAt E u := by
    intro u hu
    have huNe : u ≠ 0 := (lt_of_lt_of_le (by norm_num) (le_trans hcLo hu.1)).ne'
    have hΦ : HasDerivAt Φ (g u) u := by
      have hd := ((Real.hasDerivAt_log huNe).const_mul Δ).sub ((hasDerivAt_id u).const_mul Ω)
      exact hd.congr_deriv (by dsimp only [g]; ring)
    exact (((hΦ.ofReal_comp).mul_const Complex.I).cexp).continuousAt
  have hContW : ContinuousOn (fun u => ((wEnv u : ℝ) : ℂ) * E u) (Set.uIcc c d) := by
    intro u huU
    have hu : u ∈ Set.Icc c d := by rwa [Set.uIcc_of_le hcd] at huU
    have hW : ContinuousAt (fun x => ((wEnv x : ℝ) : ℂ)) u :=
      Complex.continuous_ofReal.continuousAt.comp (hasDerivAt_wEnv u).continuousAt
    exact (hW.mul (hContAtE u hu)).continuousWithinAt
  have hContA' : ContinuousOn A' (Set.uIcc c d) := by
    intro u huU
    have hu : u ∈ Set.Icc c d := by rwa [Set.uIcc_of_le hcd] at huU
    have huNe : u ≠ 0 := (lt_of_lt_of_le (by norm_num) (le_trans hcLo hu.1)).ne'
    have hgNe : g u ≠ 0 := (hgAbs u hu).2
    have hw0 : ContinuousAt wEnv u := (hasDerivAt_wEnv u).continuousAt
    have hw1 : ContinuousAt wEnv1 u := by unfold wEnv1; fun_prop
    have hg0 : ContinuousAt g u := (hDerivG u hu).continuousAt
    have hg1 : ContinuousAt g1 u :=
      continuousAt_const.div (continuousAt_id.pow 2) (pow_ne_zero 2 huNe)
    have hq : ContinuousAt q u :=
      ((hw1.mul hg0).sub (hw0.mul hg1)).div (hg0.pow 2) (pow_ne_zero 2 hgNe)
    have hSum : ContinuousAt (fun x => ((wEnv x : ℝ) : ℂ) + (-Complex.I * ((q x : ℝ) : ℂ))) u :=
      (Complex.continuous_ofReal.continuousAt.comp hw0).add
        (continuousAt_const.mul (Complex.continuous_ofReal.continuousAt.comp hq))
    exact (hSum.mul (hContAtE u hu)).continuousWithinAt
  have hIntA' : IntervalIntegrable A' volume c d := hContA'.intervalIntegrable
  have hIntW : IntervalIntegrable (fun u => ((wEnv u : ℝ) : ℂ) * E u) volume c d :=
    hContW.intervalIntegrable
  have hIntRem : IntervalIntegrable (fun u => (-Complex.I * ((q u : ℝ) : ℂ)) * E u) volume c d := by
    have hEq : (fun u => (-Complex.I * ((q u : ℝ) : ℂ)) * E u) =
        fun u => A' u - ((wEnv u : ℝ) : ℂ) * E u := by
      ext u; dsimp only [A']; ring
    rw [hEq]; exact hIntA'.sub hIntW
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hDerivA hIntA'
  have hSplit : (∫ u in c..d, A' u) =
      (∫ u in c..d, ((wEnv u : ℝ) : ℂ) * E u) +
        (∫ u in c..d, (-Complex.I * ((q u : ℝ) : ℂ)) * E u) := by
    have hEq : A' = fun u => ((wEnv u : ℝ) : ℂ) * E u + (-Complex.I * ((q u : ℝ) : ℂ)) * E u := by
      ext u; dsimp only [A']; ring
    rw [hEq, intervalIntegral.integral_add hIntW hIntRem]
  have hTargetEq : (∫ u in c..d, ((wEnv u : ℝ) : ℂ) * E u) =
      A d - A c - (∫ u in c..d, (-Complex.I * ((q u : ℝ) : ℂ)) * E u) := by
    rw [hSplit] at hFTC
    exact eq_sub_of_add_eq hFTC
  have hNormA : ∀ u ∈ Set.Icc c d, ‖A u‖ ≤ 2 / m := by
    intro u hu
    have huBig : u ∈ Set.Icc (1 / 2 : ℝ) (5 / 2 : ℝ) := ⟨le_trans hcLo hu.1, le_trans hu.2 hdHi⟩
    have hwLe := (wEnv_bounds_on_Icc huBig).1
    have hgLe := (hgAbs u hu).1
    dsimp only [A]
    rw [norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul,
      Complex.norm_real, Real.norm_eq_abs, abs_div,
      Complex.norm_exp_ofReal_mul_I, mul_one]
    exact div_le_div₀ (by norm_num) hwLe hm hgLe
  let R : ℝ → ℝ := fun u => 8 / m + 2 * (-g1 u / g u ^ (2 : ℕ))
  let B : ℝ → ℝ := fun u => (8 / m) * u + 2 / g u
  have hDerivB : ∀ u ∈ Set.uIcc c d, HasDerivAt B (R u) u := by
    intro u huU
    have hu : u ∈ Set.Icc c d := by rwa [Set.uIcc_of_le hcd] at huU
    have hgNe : g u ≠ 0 := (hgAbs u hu).2
    have h1 : HasDerivAt (fun x : ℝ => (8 / m) * x) (8 / m) u :=
      ((hasDerivAt_id u).const_mul (8 / m)).congr_deriv (by ring)
    have h2 : HasDerivAt (fun x : ℝ => (2 : ℝ) / g x) (2 * (-g1 u / g u ^ (2 : ℕ))) u := by
      have hd := (hasDerivAt_const u (2 : ℝ)).div (hDerivG u hu) hgNe
      exact hd.congr_deriv (by ring)
    exact h1.add h2
  have hContR : ContinuousOn R (Set.uIcc c d) := by
    intro u huU
    have hu : u ∈ Set.Icc c d := by rwa [Set.uIcc_of_le hcd] at huU
    have huNe : u ≠ 0 := (lt_of_lt_of_le (by norm_num) (le_trans hcLo hu.1)).ne'
    have hgNe : g u ≠ 0 := (hgAbs u hu).2
    have hg0 : ContinuousAt g u := (hDerivG u hu).continuousAt
    have hg1 : ContinuousAt g1 u :=
      continuousAt_const.div (continuousAt_id.pow 2) (pow_ne_zero 2 huNe)
    have hR : ContinuousAt R u :=
      continuousAt_const.add (continuousAt_const.mul (hg1.neg.div (hg0.pow 2) (pow_ne_zero 2 hgNe)))
    exact hR.continuousWithinAt
  have hIntR : IntervalIntegrable R volume c d := hContR.intervalIntegrable
  have hRemPoint : ∀ᵐ u ∂volume, u ∈ Set.Ioc c d →
      ‖(-Complex.I * ((q u : ℝ) : ℂ)) * E u‖ ≤ R u := by
    refine Filter.Eventually.of_forall (fun u huIoc => ?_)
    have hu : u ∈ Set.Icc c d := ⟨huIoc.1.le, huIoc.2⟩
    have huBig : u ∈ Set.Icc (1 / 2 : ℝ) (5 / 2 : ℝ) := ⟨le_trans hcLo hu.1, le_trans hu.2 hdHi⟩
    rcases wEnv_bounds_on_Icc huBig with ⟨hwLe, hw1Le⟩
    rcases hgAbs u hu with ⟨hgLe, hgNe⟩
    have huPos : 0 < u := lt_of_lt_of_le (by norm_num) huBig.1
    rw [norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul,
      Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_exp_ofReal_mul_I, mul_one]
    have hqSplit : q u = wEnv1 u / g u - (wEnv u * g1 u) / g u ^ (2 : ℕ) := by
      dsimp only [q]
      field_simp [hgNe]
    rw [hqSplit]
    have hTri : |wEnv1 u / g u - (wEnv u * g1 u) / g u ^ (2 : ℕ)| ≤
        |wEnv1 u / g u| + |(wEnv u * g1 u) / g u ^ (2 : ℕ)| := abs_sub _ _
    have hT1 : |wEnv1 u / g u| ≤ 8 / m := by
      rw [abs_div]; exact div_le_div₀ (by norm_num) hw1Le hm hgLe
    have hNegG1Pos : 0 < -g1 u := by
      dsimp only [g1]; rw [neg_div, neg_neg]; positivity
    have hAbsG1 : |g1 u| = -g1 u := by
      have hNeg : g1 u < 0 := by linarith
      exact abs_of_neg hNeg
    have hT2 : |(wEnv u * g1 u) / g u ^ (2 : ℕ)| ≤ 2 * (-g1 u / g u ^ (2 : ℕ)) := by
      rw [abs_div, abs_mul, hAbsG1, abs_of_pos (sq_pos_of_ne_zero hgNe)]
      calc (|wEnv u| * -g1 u) / g u ^ (2 : ℕ)
          ≤ (2 * -g1 u) / g u ^ (2 : ℕ) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hwLe hNegG1Pos.le) (sq_nonneg _)
        _ = 2 * (-g1 u / g u ^ (2 : ℕ)) := by ring
    dsimp only [R]
    linarith
  have hRemNormLe := intervalIntegral.norm_integral_le_of_norm_le hcd hRemPoint hIntR
  have hFTCR := intervalIntegral.integral_eq_sub_of_hasDerivAt hDerivB hIntR
  have hBDiffLe : B d - B c ≤ 18 / m := by
    have hLin : (8 / m) * d - (8 / m) * c ≤ 16 / m := by
      have hdc2 : d - c ≤ 2 := by linarith
      calc (8 / m) * d - (8 / m) * c = (8 / m) * (d - c) := by ring
        _ ≤ (8 / m) * 2 := mul_le_mul_of_nonneg_left hdc2 (by positivity)
        _ = 16 / m := by ring
    have hRecip : 2 / g d - 2 / g c ≤ 2 / m := by
      rcases hSign with hPos | hNeg
      · have hgd := hPos d ⟨hcd, le_rfl⟩
        have hgc := hPos c ⟨le_rfl, hcd⟩
        have h1 : 2 / g d ≤ 2 / m := div_le_div_of_nonneg_left (by norm_num) hm hgd
        have h2 : 0 < 2 / g c := div_pos zero_lt_two (lt_of_lt_of_le hm hgc)
        linarith
      · have hgd := hNeg d ⟨hcd, le_rfl⟩
        have hgc := hNeg c ⟨le_rfl, hcd⟩
        have h1 : 2 / g d < 0 := div_neg_of_pos_of_neg zero_lt_two (lt_of_le_of_lt hgd (neg_lt_zero.mpr hm))
        have hgcAbs : m ≤ -g c := by linarith
        have h2 : -(2 / g c) ≤ 2 / m := by
          have hEq : -(2 / g c) = 2 / (-g c) := by rw [← div_neg]
          rw [hEq]
          exact div_le_div_of_nonneg_left (by norm_num) hm hgcAbs
        linarith
    have h18 : (16 : ℝ) / m + 2 / m = 18 / m := by ring
    dsimp only [B]
    linarith
  change ‖∫ u in c..d, ((wEnv u : ℝ) : ℂ) * E u‖ ≤ 22 / m
  rw [hTargetEq]
  have hTri1 : ‖A d - A c - ∫ u in c..d, (-Complex.I * ((q u : ℝ) : ℂ)) * E u‖ ≤
      ‖A d‖ + ‖A c‖ + ‖∫ u in c..d, (-Complex.I * ((q u : ℝ) : ℂ)) * E u‖ := by
    calc ‖A d - A c - ∫ u in c..d, (-Complex.I * ((q u : ℝ) : ℂ)) * E u‖
        ≤ ‖A d - A c‖ + ‖∫ u in c..d, (-Complex.I * ((q u : ℝ) : ℂ)) * E u‖ := norm_sub_le _ _
      _ ≤ (‖A d‖ + ‖A c‖) + ‖∫ u in c..d, (-Complex.I * ((q u : ℝ) : ℂ)) * E u‖ :=
          add_le_add (norm_sub_le _ _) le_rfl
  have hAd := hNormA d ⟨hcd, le_rfl⟩
  have hAc := hNormA c ⟨le_rfl, hcd⟩
  have h22 : (2 : ℝ) / m + 2 / m + 18 / m = 22 / m := by ring
  rw [hFTCR] at hRemNormLe
  linarith

private lemma vdc_full_bound (Δ Ω : ℝ) (hΔ : 0 < Δ) :
    ‖∫ u in (1 / 2 : ℝ)..(5 / 2 : ℝ),
        ((wEnv u : ℝ) : ℂ) *
          Complex.exp (((Δ * Real.log u - Ω * u : ℝ) : ℂ) * Complex.I)‖ ≤
      280 / Real.sqrt Δ := by
  have hSqrtPos : 0 < Real.sqrt Δ := Real.sqrt_pos.mpr hΔ
  let m : ℝ := (4 / 25 : ℝ) * Real.sqrt Δ
  have hmPos : 0 < m := by dsimp only [m]; positivity
  let a : ℝ := if Ω + m ≤ 0 then (5 / 2 : ℝ) else min (5 / 2) (max (1 / 2) (Δ / (Ω + m)))
  let b : ℝ := if Ω - m ≤ 0 then (5 / 2 : ℝ) else min (5 / 2) (max (1 / 2) (Δ / (Ω - m)))
  have haLo : (1 / 2 : ℝ) ≤ a := by
    dsimp only [a]; split_ifs
    · norm_num
    · exact le_min (by norm_num) (le_max_left _ _)
  have hbHi : b ≤ (5 / 2 : ℝ) := by
    dsimp only [b]; split_ifs
    · norm_num
    · exact min_le_left _ _
  have hab : a ≤ b := by
    dsimp only [a, b]
    split_ifs with h1 h2 h2
    · norm_num
    · exfalso; linarith
    · exact min_le_left _ _
    · push Not at h1 h2
      have hDivLe : Δ / (Ω + m) ≤ Δ / (Ω - m) :=
        div_le_div_of_nonneg_left hΔ.le h2 (by linarith)
      exact min_le_min_left (5 / 2) (max_le_max_left (1 / 2) hDivLe)
  let F : ℝ → ℂ := fun u =>
    ((wEnv u : ℝ) : ℂ) * Complex.exp (((Δ * Real.log u - Ω * u : ℝ) : ℂ) * Complex.I)
  have hContF : ContinuousOn F (Set.Icc (1 / 2 : ℝ) (5 / 2 : ℝ)) := by
    intro u hu
    have huNe : u ≠ 0 := (lt_of_lt_of_le (by norm_num) hu.1).ne'
    have hW : ContinuousAt (fun x => ((wEnv x : ℝ) : ℂ)) u :=
      Complex.continuous_ofReal.continuousAt.comp (hasDerivAt_wEnv u).continuousAt
    have hPhase : ContinuousAt (fun x : ℝ => Δ * Real.log x - Ω * x) u :=
      (continuousAt_const.mul (Real.continuousAt_log huNe)).sub
        (continuousAt_const.mul continuousAt_id)
    have hE : ContinuousAt (fun x : ℝ =>
        Complex.exp (((Δ * Real.log x - Ω * x : ℝ) : ℂ) * Complex.I)) u :=
      Complex.continuous_exp.continuousAt.comp
        ((Complex.continuous_ofReal.continuousAt.comp hPhase).mul continuousAt_const)
    exact (hW.mul hE).continuousWithinAt
  have hIntSub : ∀ c d : ℝ, (1 / 2 : ℝ) ≤ c → c ≤ d → d ≤ (5 / 2 : ℝ) →
      IntervalIntegrable F volume c d := by
    intro c d hc hcd hd
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hcd]
    exact hContF.mono (fun x hx => ⟨le_trans hc hx.1, le_trans hx.2 hd⟩)
  -- Piece 1: [1/2, a]
  have hBnd1 : ‖∫ u in (1 / 2 : ℝ)..a, F u‖ ≤ 22 / m := by
    rcases eq_or_lt_of_le haLo with hEq | hLt
    · rw [← hEq, intervalIntegral.integral_same, norm_zero]; positivity
    · refine vdc_monotone_subinterval hΔ hmPos le_rfl haLo (le_trans hab hbHi) (Or.inl ?_)
      intro u hu
      have huPos : 0 < u := lt_of_lt_of_le (by norm_num) hu.1
      dsimp only [a] at hLt hu
      split_ifs at hLt hu with hOmLe
      · have hDivPos : 0 < Δ / u := div_pos hΔ huPos
        linarith
      · have hOmPos : 0 < Ω + m := lt_of_not_ge hOmLe
        have hGtHalf : (1 / 2 : ℝ) < Δ / (Ω + m) := by
          by_contra hLe
          have hMax : max (1 / 2 : ℝ) (Δ / (Ω + m)) = 1 / 2 := max_eq_left (not_lt.mp hLe)
          rw [hMax, min_eq_right (by norm_num)] at hLt
          exact lt_irrefl _ hLt
        have haLeDiv : min (5 / 2 : ℝ) (max (1 / 2) (Δ / (Ω + m))) ≤ Δ / (Ω + m) := by
          rw [max_eq_right hGtHalf.le]
          exact min_le_right _ _
        have huLeDiv : u ≤ Δ / (Ω + m) := le_trans hu.2 haLeDiv
        have hMul : u * (Ω + m) ≤ Δ := (le_div_iff₀ hOmPos).mp huLeDiv
        have hDivGe : Ω + m ≤ Δ / u := by
          rw [le_div_iff₀ huPos]; linarith
        linarith
  -- Piece 3: [b, 5/2]
  have hBnd3 : ‖∫ u in b..(5 / 2 : ℝ), F u‖ ≤ 22 / m := by
    rcases eq_or_lt_of_le hbHi with hEq | hLt
    · rw [hEq, intervalIntegral.integral_same, norm_zero]; positivity
    · refine vdc_monotone_subinterval hΔ hmPos (le_trans haLo hab) hbHi le_rfl (Or.inr ?_)
      intro u hu
      have huPos : 0 < u := lt_of_lt_of_le (by norm_num) (le_trans (le_trans haLo hab) hu.1)
      dsimp only [b] at hLt hu
      split_ifs at hLt hu with hOmLe
      · exact False.elim (lt_irrefl _ hLt)
      · have hOmPos : 0 < Ω - m := lt_of_not_ge hOmLe
        have hLtFive : max (1 / 2 : ℝ) (Δ / (Ω - m)) < 5 / 2 := by
          by_contra hGe
          rw [min_eq_left (not_lt.mp hGe)] at hLt
          exact lt_irrefl _ hLt
        have hbEqMax : min (5 / 2 : ℝ) (max (1 / 2) (Δ / (Ω - m))) =
            max (1 / 2) (Δ / (Ω - m)) := min_eq_right hLtFive.le
        rw [hbEqMax] at hu
        have hDivLeU : Δ / (Ω - m) ≤ u := le_trans (le_max_right _ _) hu.1
        have hMul : Δ ≤ u * (Ω - m) := (div_le_iff₀ hOmPos).mp hDivLeU
        have hDivLe : Δ / u ≤ Ω - m := (div_le_iff₀ huPos).mpr (by linarith)
        linarith
  -- Piece 2: [a, b]
  have hBnd2 : ‖∫ u in a..b, F u‖ ≤ 4 / Real.sqrt Δ := by
    rcases eq_or_lt_of_le hab with hEq | hLt
    · rw [hEq, intervalIntegral.integral_same, norm_zero]; positivity
    · have haLt5 : a < 5 / 2 := lt_of_lt_of_le hLt hbHi
      have hbGt1 : (1 / 2 : ℝ) < b := lt_of_le_of_lt haLo hLt
      have haPos : 0 < a := lt_of_lt_of_le (by norm_num) haLo
      have hbPos : 0 < b := lt_of_lt_of_le (by norm_num) (le_trans haLo hab)
      have hPhiA : Δ / a - Ω ≤ m := by
        dsimp only [a] at haLt5 ⊢
        split_ifs at haLt5 ⊢ with hOmLe
        · exact False.elim (lt_irrefl _ haLt5)
        · have hOmPos : 0 < Ω + m := lt_of_not_ge hOmLe
          have hMaxLt : max (1 / 2 : ℝ) (Δ / (Ω + m)) < 5 / 2 := by
            by_contra hGe
            rw [min_eq_left (not_lt.mp hGe)] at haLt5
            exact lt_irrefl _ haLt5
          rw [min_eq_right hMaxLt.le]
          have hGeDiv : Δ / (Ω + m) ≤ max (1 / 2 : ℝ) (Δ / (Ω + m)) := le_max_right _ _
          have hMaxPos : 0 < max (1 / 2 : ℝ) (Δ / (Ω + m)) :=
            lt_of_lt_of_le (by norm_num) (le_max_left _ _)
          have hMul : Δ ≤ (Ω + m) * max (1 / 2 : ℝ) (Δ / (Ω + m)) := by
            have h1 := (div_le_iff₀ hOmPos).mp hGeDiv
            linarith
          have hDivLe : Δ / max (1 / 2 : ℝ) (Δ / (Ω + m)) ≤ Ω + m :=
            (div_le_iff₀ hMaxPos).mpr hMul
          linarith
      have hPhiB : -m ≤ Δ / b - Ω := by
        dsimp only [b] at hbGt1 ⊢
        split_ifs at hbGt1 ⊢ with hOmLe
        · have hPosDiv : 0 < Δ / (5 / 2 : ℝ) := by positivity
          linarith
        · have hOmPos : 0 < Ω - m := lt_of_not_ge hOmLe
          have hDivGt : (1 / 2 : ℝ) < Δ / (Ω - m) := by
            by_contra hLe
            rw [max_eq_left (not_lt.mp hLe), min_eq_right (by norm_num)] at hbGt1
            exact lt_irrefl _ hbGt1
          have hMinLe : min (5 / 2 : ℝ) (max (1 / 2) (Δ / (Ω - m))) ≤ Δ / (Ω - m) := by
            rw [max_eq_right hDivGt.le]; exact min_le_right _ _
          have hMinPos : 0 < min (5 / 2 : ℝ) (max (1 / 2) (Δ / (Ω - m))) :=
            lt_trans (by norm_num) hbGt1
          have hMul : (Ω - m) * min (5 / 2 : ℝ) (max (1 / 2) (Δ / (Ω - m))) ≤ Δ := by
            have h1 := (le_div_iff₀ hOmPos).mp hMinLe
            linarith
          have hDivGe : Ω - m ≤ Δ / min (5 / 2 : ℝ) (max (1 / 2) (Δ / (Ω - m))) :=
            (le_div_iff₀ hMinPos).mpr hMul
          linarith
      have hDiffPhi : Δ / a - Δ / b ≤ 2 * m := by linarith
      have hAlg : Δ / a - Δ / b = Δ * (b - a) / (a * b) := by
        field_simp [haPos.ne', hbPos.ne']
      rw [hAlg] at hDiffPhi
      have habProdPos : 0 < a * b := mul_pos haPos hbPos
      have habProdLe : a * b ≤ (25 / 4 : ℝ) := by nlinarith [haLo, haLt5, hbHi]
      have hDeltaDiff : Δ * (b - a) ≤ 2 * Real.sqrt Δ := by
        have h1 : Δ * (b - a) ≤ 2 * m * (a * b) := (div_le_iff₀ habProdPos).mp hDiffPhi
        have h2 : 2 * m * (a * b) ≤ 2 * m * (25 / 4 : ℝ) :=
          mul_le_mul_of_nonneg_left habProdLe (by positivity)
        have h3 : 2 * m * (25 / 4 : ℝ) = 2 * Real.sqrt Δ := by dsimp only [m]; ring
        linarith
      have hbaLe : b - a ≤ 2 / Real.sqrt Δ := by
        rw [le_div_iff₀ hSqrtPos]
        have hEqD : Real.sqrt Δ * Real.sqrt Δ = Δ := Real.mul_self_sqrt hΔ.le
        nlinarith [sub_nonneg.mpr hab]
      have hPoint2 : ∀ u ∈ Set.uIoc a b, ‖F u‖ ≤ 2 := by
        intro u huU
        have hu : u ∈ Set.Ioc a b := by rwa [Set.uIoc_of_le hab] at huU
        have huBig : u ∈ Set.Icc (1 / 2 : ℝ) (5 / 2 : ℝ) :=
          ⟨le_trans haLo hu.1.le, le_trans hu.2 hbHi⟩
        dsimp only [F]
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
          Complex.norm_exp_ofReal_mul_I, mul_one]
        exact (wEnv_bounds_on_Icc huBig).1
      have hInt2 := intervalIntegral.norm_integral_le_of_norm_le_const hPoint2
      rw [abs_of_nonneg (sub_nonneg.mpr hab)] at hInt2
      calc ‖∫ u in a..b, F u‖ ≤ 2 * (b - a) := hInt2
        _ ≤ 2 * (2 / Real.sqrt Δ) := mul_le_mul_of_nonneg_left hbaLe zero_le_two
        _ = 4 / Real.sqrt Δ := by ring
  -- Combine all 3 adjacent pieces
  have hAdj1 := intervalIntegral.integral_add_adjacent_intervals
    (hIntSub (1 / 2) a le_rfl haLo (le_trans hab hbHi))
    (hIntSub a b haLo hab hbHi)
  have hAdj2 := intervalIntegral.integral_add_adjacent_intervals
    (hIntSub (1 / 2) b le_rfl (le_trans haLo hab) hbHi)
    (hIntSub b (5 / 2) (le_trans haLo hab) hbHi le_rfl)
  have hSum3 : (∫ u in (1 / 2 : ℝ)..(5 / 2 : ℝ), F u) =
      (∫ u in (1 / 2 : ℝ)..a, F u) + (∫ u in a..b, F u) + (∫ u in b..(5 / 2 : ℝ), F u) := by
    rw [← hAdj2, ← hAdj1]
  change ‖∫ u in (1 / 2 : ℝ)..(5 / 2 : ℝ), F u‖ ≤ 280 / Real.sqrt Δ
  rw [hSum3]
  have hTri3 : ‖(∫ u in (1 / 2 : ℝ)..a, F u) + (∫ u in a..b, F u) + (∫ u in b..(5 / 2 : ℝ), F u)‖ ≤
      ‖∫ u in (1 / 2 : ℝ)..a, F u‖ + ‖∫ u in a..b, F u‖ + ‖∫ u in b..(5 / 2 : ℝ), F u‖ := by
    calc _ ≤ ‖(∫ u in (1 / 2 : ℝ)..a, F u) + (∫ u in a..b, F u)‖ + ‖∫ u in b..(5 / 2 : ℝ), F u‖ :=
          norm_add_le _ _
      _ ≤ ‖∫ u in (1 / 2 : ℝ)..a, F u‖ + ‖∫ u in a..b, F u‖ + ‖∫ u in b..(5 / 2 : ℝ), F u‖ :=
          add_le_add (norm_add_le _ _) le_rfl
  have hmSimp : 22 / m = (275 / 2 : ℝ) / Real.sqrt Δ := by
    dsimp only [m]
    field_simp [hSqrtPos.ne']
    ring
  rw [hmSimp] at hBnd1 hBnd3
  have hTot : (275 / 2 : ℝ) / Real.sqrt Δ + 4 / Real.sqrt Δ + (275 / 2 : ℝ) / Real.sqrt Δ ≤
      280 / Real.sqrt Δ := by
    have hEq : (275 / 2 : ℝ) / Real.sqrt Δ + 4 / Real.sqrt Δ + (275 / 2 : ℝ) / Real.sqrt Δ =
        279 / Real.sqrt Δ := by ring
    rw [hEq]
    exact div_le_div_of_nonneg_right (by norm_num) hSqrtPos.le
  linarith

private lemma cpow_ofNat_norm_one {N : ℕ} (hNPos : 0 < N) (Δ : ℝ) :
    ‖(N : ℂ) ^ ((Δ : ℂ) * Complex.I)‖ = 1 := by
  have hNR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hNPos
  have hNC : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hNPos.ne'
  rw [Complex.cpow_def_of_ne_zero hNC]
  have hLog : Complex.log (N : ℂ) = ((Real.log (N : ℝ) : ℝ) : ℂ) := by
    simp [Complex.ofReal_log hNR.le]
  rw [hLog]
  have hEq : (((Real.log (N : ℝ) : ℝ) : ℂ) * ((Δ : ℂ) * Complex.I)) =
      (((Real.log (N : ℝ) * Δ : ℝ) : ℂ) * Complex.I) := by push_cast; ring
  rw [hEq]
  exact Complex.norm_exp_ofReal_mul_I _

private lemma reflected_band_pointwise_le
    (N : ℕ) (D Δ : ℝ) (hN2 : 2 ≤ N) (hLD : (Real.pi / 2) * (N : ℝ) ≤ D)
    (hDΔ : D < Δ) :
    let K_lo : ℕ := Nat.floor (D / (10 * Real.pi * (N : ℝ))) + 1
    let K_hi : ℕ := Nat.floor (4 * D / (Real.pi * (N : ℝ)))
    ‖((N : ℝ) : ℂ) * (N : ℂ) ^ ((Δ : ℂ) * Complex.I) *
      ∑ k ∈ Finset.Icc K_lo K_hi,
        ∫ u in (1 / 2 : ℝ)..(5 / 2 : ℝ),
          ((wEnv u : ℝ) : ℂ) *
            Complex.exp (((Δ * Real.log u - 2 * Real.pi * (k : ℝ) * (N : ℝ) * u : ℝ) : ℂ) *
              Complex.I)‖ ≤ 400 * Real.sqrt D := by
  intro K_lo K_hi
  have hNPosNat : 0 < N := by omega
  have hNPos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hNPosNat
  have hDPos : 0 < D := lt_of_lt_of_le (by positivity) hLD
  have hΔPos : 0 < Δ := lt_trans hDPos hDΔ
  have hSqrtDPos : 0 < Real.sqrt D := Real.sqrt_pos.mpr hDPos
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hNPos.le,
    cpow_ofNat_norm_one hNPosNat Δ, mul_one]
  have hSumLe : ‖∑ k ∈ Finset.Icc K_lo K_hi,
      ∫ u in (1 / 2 : ℝ)..(5 / 2 : ℝ),
        ((wEnv u : ℝ) : ℂ) *
          Complex.exp (((Δ * Real.log u - 2 * Real.pi * (k : ℝ) * (N : ℝ) * u : ℝ) : ℂ) *
            Complex.I)‖ ≤ (K_hi : ℝ) * (280 / Real.sqrt D) := by
    calc _ ≤ ∑ k ∈ Finset.Icc K_lo K_hi,
            ‖∫ u in (1 / 2 : ℝ)..(5 / 2 : ℝ),
              ((wEnv u : ℝ) : ℂ) *
                Complex.exp (((Δ * Real.log u - 2 * Real.pi * (k : ℝ) * (N : ℝ) * u : ℝ) : ℂ) *
                  Complex.I)‖ := norm_sum_le _ _
      _ ≤ ∑ _k ∈ Finset.Icc K_lo K_hi, (280 / Real.sqrt D) := by
          refine Finset.sum_le_sum (fun k _ => ?_)
          have h1 := vdc_full_bound Δ (2 * Real.pi * (k : ℝ) * (N : ℝ)) hΔPos
          have h2 : 280 / Real.sqrt Δ ≤ 280 / Real.sqrt D :=
            div_le_div_of_nonneg_left (by norm_num) hSqrtDPos (Real.sqrt_le_sqrt hDΔ.le)
          exact h1.trans h2
      _ = ((Finset.Icc K_lo K_hi).card : ℝ) * (280 / Real.sqrt D) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (K_hi : ℝ) * (280 / Real.sqrt D) := by
          have hCardNat : (Finset.Icc K_lo K_hi).card ≤ K_hi := by
            rw [Nat.card_Icc]
            have hKlo1 : 1 ≤ K_lo := by dsimp only [K_lo]; omega
            omega
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hCardNat) (by positivity)
  have hKhiLe : (K_hi : ℝ) ≤ 4 * D / (Real.pi * (N : ℝ)) :=
    Nat.floor_le (by positivity)
  have hPi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  calc (N : ℝ) * ‖∑ k ∈ Finset.Icc K_lo K_hi, _‖
      ≤ (N : ℝ) * ((K_hi : ℝ) * (280 / Real.sqrt D)) :=
        mul_le_mul_of_nonneg_left hSumLe hNPos.le
    _ ≤ (N : ℝ) * ((4 * D / (Real.pi * (N : ℝ))) * (280 / Real.sqrt D)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hKhiLe (by positivity)) hNPos.le
    _ = (1120 / Real.pi) * (D / Real.sqrt D) := by
        field_simp [Real.pi_pos.ne', hNPos.ne', hSqrtDPos.ne']; ring
    _ = (1120 / Real.pi) * Real.sqrt D := by
        rw [Real.div_sqrt]
    _ ≤ 400 * Real.sqrt D := by
        have hCoeff : 1120 / Real.pi ≤ 400 := by
          rw [div_le_iff₀ Real.pi_pos]; linarith
        exact mul_le_mul_of_nonneg_right hCoeff hSqrtDPos.le

theorem OMA.solution : OMA.R_DensityHypothesis_guth_maynard_zero_density_R2_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  refine ⟨fun Δ Ω hΔ => vdc_full_bound Δ Ω hΔ, ?_⟩
  intro N D W' u₁ u₂ hN2 hLD hCardSmall hu1 hu2
  dsimp only
  have hNPos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hDPos : 0 < D := lt_of_lt_of_le (by positivity) hLD
  let K_lo : ℕ := Nat.floor (D / (10 * Real.pi * (N : ℝ))) + 1
  let K_hi : ℕ := Nat.floor (4 * D / (Real.pi * (N : ℝ)))
  let Kd : ℝ → ℂ := fun Δ =>
    ((N : ℝ) : ℂ) * (N : ℂ) ^ ((Δ : ℂ) * Complex.I) *
      ∑ k ∈ Finset.Icc K_lo K_hi,
        ∫ u in (1 / 2 : ℝ)..(5 / 2 : ℝ),
          ((wEnv u : ℝ) : ℂ) *
            Complex.exp (((Δ * Real.log u - 2 * Real.pi * (k : ℝ) * (N : ℝ) * u : ℝ) : ℂ) *
              Complex.I)
  have hPoint : ∀ t₁ ∈ W', ∀ t₂ ∈ W',
      (star (u₁ t₁) * u₂ t₂ *
        (if D < t₂ - t₁ ∧ t₂ - t₁ ≤ 2 * D then Kd (t₂ - t₁) else 0)).re ≤
      (400 * Real.sqrt D) * ‖u₁ t₁‖ * ‖u₂ t₂‖ := by
    intro t₁ _ t₂ _
    let z : ℂ := if D < t₂ - t₁ ∧ t₂ - t₁ ≤ 2 * D then Kd (t₂ - t₁) else 0
    have hz : ‖z‖ ≤ 400 * Real.sqrt D := by
      dsimp only [z]
      split_ifs with hCond
      · exact reflected_band_pointwise_le N D (t₂ - t₁) hN2 hLD hCond.1
      · rw [norm_zero]; positivity
    calc (star (u₁ t₁) * u₂ t₂ * z).re
        ≤ ‖star (u₁ t₁) * u₂ t₂ * z‖ := Complex.re_le_norm _
      _ = ‖u₁ t₁‖ * ‖u₂ t₂‖ * ‖z‖ := by rw [norm_mul, norm_mul, norm_star]
      _ ≤ ‖u₁ t₁‖ * ‖u₂ t₂‖ * (400 * Real.sqrt D) :=
          mul_le_mul_of_nonneg_left hz (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      _ = (400 * Real.sqrt D) * ‖u₁ t₁‖ * ‖u₂ t₂‖ := by ring
  have hL1_1 : ∑ t ∈ W', ‖u₁ t‖ ≤ Real.sqrt (W'.card : ℝ) := by
    have hCS := Finset.sum_mul_sq_le_sq_mul_sq W' (fun t => ‖u₁ t‖) (fun _ => (1 : ℝ))
    simp only [mul_one, one_pow, Finset.sum_const, nsmul_eq_mul] at hCS
    have hSq : (∑ t ∈ W', ‖u₁ t‖) ^ (2 : ℕ) ≤ (Real.sqrt (W'.card : ℝ)) ^ (2 : ℕ) := by
      rw [Real.sq_sqrt (Nat.cast_nonneg _)]
      exact hCS.trans (mul_le_of_le_one_left (Nat.cast_nonneg _) hu1)
    nlinarith [Finset.sum_nonneg (fun t (_ : t ∈ W') => norm_nonneg (u₁ t)),
      Real.sqrt_nonneg (W'.card : ℝ)]
  have hL1_2 : ∑ t ∈ W', ‖u₂ t‖ ≤ Real.sqrt (W'.card : ℝ) := by
    have hCS := Finset.sum_mul_sq_le_sq_mul_sq W' (fun t => ‖u₂ t‖) (fun _ => (1 : ℝ))
    simp only [mul_one, one_pow, Finset.sum_const, nsmul_eq_mul] at hCS
    have hSq : (∑ t ∈ W', ‖u₂ t‖) ^ (2 : ℕ) ≤ (Real.sqrt (W'.card : ℝ)) ^ (2 : ℕ) := by
      rw [Real.sq_sqrt (Nat.cast_nonneg _)]
      exact hCS.trans (mul_le_of_le_one_left (Nat.cast_nonneg _) hu2)
    nlinarith [Finset.sum_nonneg (fun t (_ : t ∈ W') => norm_nonneg (u₂ t)),
      Real.sqrt_nonneg (W'.card : ℝ)]
  have hProdL1 : (∑ t₁ ∈ W', ‖u₁ t₁‖) * (∑ t₂ ∈ W', ‖u₂ t₂‖) ≤ (W'.card : ℝ) := by
    have hMul := mul_le_mul hL1_1 hL1_2
      (Finset.sum_nonneg (fun _ _ => norm_nonneg _)) (Real.sqrt_nonneg _)
    rwa [← sq, Real.sq_sqrt (Nat.cast_nonneg _)] at hMul
  have hSqrtSmall : Real.sqrt (W'.card : ℝ) ≤ (5 / 2 : ℝ) * (N : ℝ) ^ (1 / 5 : ℝ) := by
    have hSqPow : ((N : ℝ) ^ (1 / 5 : ℝ)) ^ (2 : ℕ) = (N : ℝ) ^ (2 / 5 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hNPos.le]
      norm_num
    have hSq : (Real.sqrt (W'.card : ℝ)) ^ (2 : ℕ) ≤
        ((5 / 2 : ℝ) * (N : ℝ) ^ (1 / 5 : ℝ)) ^ (2 : ℕ) := by
      rw [Real.sq_sqrt (Nat.cast_nonneg _), mul_pow, hSqPow]
      linarith [Real.rpow_nonneg hNPos.le (2 / 5 : ℝ)]
    nlinarith [Real.sqrt_nonneg (W'.card : ℝ), Real.rpow_nonneg hNPos.le (1 / 5 : ℝ)]
  have hCardEq : Real.sqrt (W'.card : ℝ) * Real.sqrt (W'.card : ℝ) = (W'.card : ℝ) :=
    Real.mul_self_sqrt (Nat.cast_nonneg _)
  change (∑ t₁ ∈ W', ∑ t₂ ∈ W',
      (star (u₁ t₁) * u₂ t₂ *
        (if D < t₂ - t₁ ∧ t₂ - t₁ ≤ 2 * D then Kd (t₂ - t₁) else 0)).re) ≤
    1000 * (Real.sqrt (W'.card : ℝ) * Real.sqrt D * (N : ℝ) ^ (1 / 5 : ℝ))
  calc _ ≤ ∑ t₁ ∈ W', ∑ t₂ ∈ W', (400 * Real.sqrt D) * ‖u₁ t₁‖ * ‖u₂ t₂‖ :=
        Finset.sum_le_sum (fun t₁ ht₁ => Finset.sum_le_sum (fun t₂ ht₂ => hPoint t₁ ht₁ t₂ ht₂))
    _ = (400 * Real.sqrt D) * ((∑ t₁ ∈ W', ‖u₁ t₁‖) * (∑ t₂ ∈ W', ‖u₂ t₂‖)) := by
        rw [Finset.sum_mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun t₁ _ => ?_)
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun t₂ _ => ?_)
        ring
    _ ≤ (400 * Real.sqrt D) * (W'.card : ℝ) :=
        mul_le_mul_of_nonneg_left hProdL1 (by positivity)
    _ = (400 * Real.sqrt D * Real.sqrt (W'.card : ℝ)) * Real.sqrt (W'.card : ℝ) := by
        linear_combination -400 * Real.sqrt D * hCardEq
    _ ≤ (400 * Real.sqrt D * Real.sqrt (W'.card : ℝ)) * ((5 / 2 : ℝ) * (N : ℝ) ^ (1 / 5 : ℝ)) :=
        mul_le_mul_of_nonneg_left hSqrtSmall (by positivity)
    _ = 1000 * (Real.sqrt (W'.card : ℝ) * Real.sqrt D * (N : ℝ) ^ (1 / 5 : ℝ)) := by ring
