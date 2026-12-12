import OMAReductions.R_DensityHypothesis_guth_maynard_zero_density_R1_H2_R3_H1_R1
import Mathlib

-- Reference: google-deepmind/formal-papers (PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZeroDetection)
-- Credit: @Oceanswave

/-!
# Ingham Zero Detection with Truncated Moebius Mollifier

Proves `OMA.R_DensityHypothesis_guth_maynard_zero_density_R1_H2_R3_H1_R1.H3` by Mellin inversion
and a rectangular contour shift of `Y^w * Gamma(w) * zeta(w + rho) * M_{floor X}(w + rho)`
from `Re w = 2` to `Re w = 1/2 - Re rho`.
-/

namespace ZeroDetectionH3

open Complex Real Filter MeasureTheory Finset Set
open scoped Topology ArithmeticFunction ArithmeticFunction.Moebius

/- ### Section 1: Elementary Gamma Decay on Vertical Strips -/

private lemma norm_Gamma_half_add_mul_I_le (t : ℝ) :
    ‖Complex.Gamma ((1 / 2 : ℝ) + (t : ℂ) * I)‖ ≤
      Real.sqrt (2 * π) * Real.exp (-π * |t| / 2) := by
  set s : ℂ := ((1 / 2 : ℝ) : ℂ) + (t : ℂ) * I
  have h1sub : (1 : ℂ) - s = starRingEnd ℂ s := by
    apply Complex.ext
    · simp [s]; norm_num
    · simp [s]
  have hprod : ‖Complex.Gamma s‖ ^ 2 = ‖Complex.Gamma s * Complex.Gamma (1 - s)‖ := by
    rw [h1sub, Complex.Gamma_conj, norm_mul, Complex.norm_conj, sq]
  have href := Complex.Gamma_mul_Gamma_one_sub s
  have hsin : Complex.sin (π * s) = (Real.cosh (π * t) : ℂ) := by
    have harg : (π : ℂ) * s = (π : ℂ) / 2 + ((π * t : ℝ) : ℂ) * I := by
      simp only [s]; push_cast; ring
    rw [harg, Complex.sin_add, Complex.sin_pi_div_two, Complex.cos_pi_div_two,
      one_mul, zero_mul, add_zero, Complex.cos_mul_I, Complex.ofReal_cosh]
  have hcosh_pos : 0 < Real.cosh (π * t) := Real.cosh_pos _
  have hcosh_ge : Real.exp (π * |t|) / 2 ≤ Real.cosh (π * t) := by
    rw [Real.cosh_eq]
    have h1 : Real.exp (π * |t|) ≤ Real.exp (π * t) + Real.exp (-(π * t)) := by
      rcases le_or_gt 0 t with ht | ht
      · rw [abs_of_nonneg ht]; linarith [Real.exp_pos (-(π * t))]
      · rw [abs_of_neg ht, show π * -t = -(π * t) by ring]; linarith [Real.exp_pos (π * t)]
    linarith
  have hsq : ‖Complex.Gamma s‖ ^ 2 ≤ (Real.sqrt (2 * π) * Real.exp (-π * |t| / 2)) ^ 2 := by
    rw [hprod, href, hsin, norm_div, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le, Real.norm_of_nonneg hcosh_pos.le,
      mul_pow, Real.sq_sqrt (by positivity), ← Real.exp_nat_mul,
      show (2 : ℕ) * (-π * |t| / 2) = -(π * |t|) by push_cast; ring, Real.exp_neg]
    rw [div_le_iff₀ hcosh_pos]
    calc π = (2 * π) * (Real.exp (π * |t|))⁻¹ * (Real.exp (π * |t|) / 2) := by
          have hexp : Real.exp (π * |t|) ≠ 0 := (Real.exp_pos _).ne'
          field_simp [hexp]
      _ ≤ (2 * π) * (Real.exp (π * |t|))⁻¹ * Real.cosh (π * t) := by gcongr
  exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hsq

private lemma norm_betaIntegral_le {u : ℂ} (hu : 0 < u.re) {b : ℝ} (hb : 0 < b) :
    ‖Complex.betaIntegral u (b : ℂ)‖ ≤
      Real.Gamma u.re * Real.Gamma b / Real.Gamma (u.re + b) := by
  have hreal_eq : Complex.betaIntegral (u.re : ℂ) (b : ℂ) =
      ((Real.Gamma u.re * Real.Gamma b / Real.Gamma (u.re + b) : ℝ) : ℂ) := by
    rw [Complex.betaIntegral_eq_Gamma_mul_div (u.re : ℂ) (b : ℂ) (by simpa using hu)
      (by simpa using hb)]
    rw [← Complex.ofReal_add, Complex.Gamma_ofReal, Complex.Gamma_ofReal, Complex.Gamma_ofReal]
    push_cast; rfl
  have hnn : 0 ≤ Real.Gamma u.re * Real.Gamma b / Real.Gamma (u.re + b) :=
    div_nonneg (mul_nonneg (Real.Gamma_pos_of_pos hu).le (Real.Gamma_pos_of_pos hb).le)
      (Real.Gamma_pos_of_pos (add_pos hu hb)).le
  have hre_beta :
      ∫ x : ℝ in (0 : ℝ)..1, x ^ (u.re - 1) * (1 - x) ^ (b - 1) =
        Real.Gamma u.re * Real.Gamma b / Real.Gamma (u.re + b) := by
    have hc : Complex.betaIntegral (u.re : ℂ) (b : ℂ) =
        ((∫ x : ℝ in (0 : ℝ)..1, x ^ (u.re - 1) * (1 - x) ^ (b - 1) : ℝ) : ℂ) := by
      rw [Complex.betaIntegral, intervalIntegral.integral_of_le zero_le_one,
        intervalIntegral.integral_of_le zero_le_one, ← integral_complex_ofReal]
      have hae : ∀ᵐ x : ℝ ∂(volume.restrict (Set.Ioc (0 : ℝ) 1)),
          (x : ℂ) ^ ((u.re : ℂ) - 1) * (1 - (x : ℂ)) ^ ((b : ℂ) - 1) =
            ((x ^ (u.re - 1) * (1 - x) ^ (b - 1) : ℝ) : ℂ) := by
        have hne1 : ({(1 : ℝ)} : Set ℝ)ᶜ ∈ ae volume := compl_mem_ae_iff.mpr (measure_singleton _)
        filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae hne1] with x hx hx1
        have hx0 : 0 < x := hx.1
        have h1x : 0 < 1 - x := sub_pos.mpr (lt_of_le_of_ne hx.2 hx1)
        rw [show (1 : ℂ) - (x : ℂ) = ((1 - x : ℝ) : ℂ) by push_cast; ring,
          show (u.re : ℂ) - 1 = ((u.re - 1 : ℝ) : ℂ) by push_cast; ring,
          show (b : ℂ) - 1 = ((b - 1 : ℝ) : ℂ) by push_cast; ring,
          ← Complex.ofReal_cpow hx0.le, ← Complex.ofReal_cpow h1x.le, Complex.ofReal_mul]
      exact integral_congr_ae hae
    exact Complex.ofReal_injective (hc.symm.trans hreal_eq)
  rw [← hre_beta, Complex.betaIntegral]
  refine (intervalIntegral.norm_integral_le_integral_norm zero_le_one).trans_eq ?_
  rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one]
  have hae : ∀ᵐ x : ℝ ∂(volume.restrict (Set.Ioc (0 : ℝ) 1)),
      ‖(x : ℂ) ^ (u - 1) * (1 - (x : ℂ)) ^ ((b : ℂ) - 1)‖ =
        x ^ (u.re - 1) * (1 - x) ^ (b - 1) := by
    have hne1 : ({(1 : ℝ)} : Set ℝ)ᶜ ∈ ae volume := compl_mem_ae_iff.mpr (measure_singleton _)
    filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae hne1] with x hx hx1
    have hx0 : 0 < x := hx.1
    have h1x : 0 < 1 - x := sub_pos.mpr (lt_of_le_of_ne hx.2 hx1)
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx0,
      show (1 : ℂ) - (x : ℂ) = ((1 - x : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_cpow_eq_rpow_re_of_pos h1x]
    simp
  exact integral_congr_ae hae

private lemma norm_Gamma_le_of_re_pos {u : ℂ} (hu : 0 < u.re) {b : ℝ} (hb : 0 < b) :
    ‖Complex.Gamma u‖ ≤
      (Real.Gamma u.re / Real.Gamma (u.re + b)) * ‖Complex.Gamma (u + (b : ℂ))‖ := by
  have hrel := Complex.Gamma_mul_Gamma_eq_betaIntegral hu (by simpa using hb : 0 < (b : ℂ).re)
  have hGb_pos : 0 < Real.Gamma b := Real.Gamma_pos_of_pos hb
  have hGb_norm : ‖Complex.Gamma (b : ℂ)‖ = Real.Gamma b := by
    rw [Complex.Gamma_ofReal, Complex.norm_real, Real.norm_of_nonneg hGb_pos.le]
  have hnorm := congrArg norm hrel
  rw [norm_mul, norm_mul, hGb_norm] at hnorm
  have hbeta := norm_betaIntegral_le hu hb
  have hle : ‖Complex.Gamma u‖ * Real.Gamma b ≤
      ‖Complex.Gamma (u + (b : ℂ))‖ * (Real.Gamma u.re * Real.Gamma b / Real.Gamma (u.re + b)) := by
    rw [hnorm]
    exact mul_le_mul_of_nonneg_left hbeta (norm_nonneg _)
  have hmul : ‖Complex.Gamma u‖ * Real.Gamma b ≤
      ((Real.Gamma u.re / Real.Gamma (u.re + b)) * ‖Complex.Gamma (u + (b : ℂ))‖) * Real.Gamma b := by
    linarith [show ‖Complex.Gamma (u + (b : ℂ))‖ * (Real.Gamma u.re * Real.Gamma b / Real.Gamma (u.re + b)) =
      ((Real.Gamma u.re / Real.Gamma (u.re + b)) * ‖Complex.Gamma (u + (b : ℂ))‖) * Real.Gamma b by ring]
  exact le_of_mul_le_mul_right hmul hGb_pos

private lemma poly3_mul_exp_neg_le {c : ℝ} (hc : 0 < c) :
    ∃ M : ℝ, 0 < M ∧ ∀ y : ℝ, 0 ≤ y → (3 + y) ^ (3 : ℕ) * Real.exp (-c * y) ≤ M := by
  refine ⟨216 * (1 + 6 / c ^ 3), by positivity, fun y hy ↦ ?_⟩
  have hexp : 1 + (c * y) ^ 3 / 6 ≤ Real.exp (c * y) := by
    have h := Real.sum_le_exp_of_nonneg (by positivity : 0 ≤ c * y) 4
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, Nat.factorial_zero,
      Nat.cast_one, div_one, pow_one, Nat.factorial_one, Nat.factorial_two, Nat.cast_ofNat,
      show Nat.factorial 3 = 6 by decide] at h
    have h1 : 0 ≤ c * y := by positivity
    have h2 : 0 ≤ (c * y) ^ 2 / 2 := by positivity
    linarith
  have hcub : (3 + y) ^ (3 : ℕ) ≤ 216 * (1 + y ^ 3) := by
    rcases le_or_gt y 3 with hy3 | hy3
    · have h1 : (3 + y) ^ (3 : ℕ) ≤ (6 : ℝ) ^ (3 : ℕ) :=
        pow_le_pow_left₀ (by linarith) (by linarith) 3
      have h2 : (0 : ℝ) ≤ y ^ 3 := pow_nonneg hy 3
      nlinarith
    · have h1 : (3 + y) ^ (3 : ℕ) ≤ (2 * y) ^ (3 : ℕ) :=
        pow_le_pow_left₀ (by linarith) (by linarith) 3
      have h2 : (2 * y) ^ (3 : ℕ) = 8 * y ^ 3 := by ring
      have h3 : (0 : ℝ) ≤ y ^ 3 := pow_nonneg hy 3
      nlinarith
  have hdiv : (1 + y ^ 3) * Real.exp (-c * y) ≤ 1 + 6 / c ^ 3 := by
    rw [show -c * y = -(c * y) by ring, Real.exp_neg, ← div_eq_mul_inv,
      div_le_iff₀ (Real.exp_pos _)]
    have h1 : (1 : ℝ) ≤ Real.exp (c * y) := Real.one_le_exp (by positivity)
    have h2 : y ^ 3 ≤ (6 / c ^ 3) * Real.exp (c * y) := by
      have h3 : (c * y) ^ 3 / 6 ≤ Real.exp (c * y) := by linarith
      have h4 : y ^ 3 = (6 / c ^ 3) * ((c * y) ^ 3 / 6) := by
        rw [mul_pow]; field_simp [hc.ne']
      rw [h4]
      exact mul_le_mul_of_nonneg_left h3 (by positivity)
    linarith
  calc (3 + y) ^ (3 : ℕ) * Real.exp (-c * y)
      ≤ 216 * (1 + y ^ 3) * Real.exp (-c * y) :=
        mul_le_mul_of_nonneg_right hcub (Real.exp_pos _).le
    _ = 216 * ((1 + y ^ 3) * Real.exp (-c * y)) := by ring
    _ ≤ 216 * (1 + 6 / c ^ 3) := mul_le_mul_of_nonneg_left hdiv (by norm_num)

private lemma exists_norm_Gamma_strip_le {c₀ : ℝ} (hc₀ : 0 < c₀) :
    ∃ C : ℝ, 0 < C ∧ ∀ w : ℂ, (-1 / 2 : ℝ) ≤ w.re → w.re ≤ 2 → c₀ ≤ ‖w‖ →
      ‖Complex.Gamma w‖ ≤ C * Real.exp (-(153 / 100 : ℝ) * |w.im|) := by
  have hcont : ContinuousOn Real.Gamma (Set.Icc (1 / 2 : ℝ) 3) := fun x hx ↦
    (Real.differentiableAt_Gamma (fun m hm ↦ by
      have : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      linarith [hx.1])).continuousAt.continuousWithinAt
  obtain ⟨MΓ0, hMΓ0⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  set MΓ : ℝ := max MΓ0 1
  have hMΓ_pos : 0 < MΓ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hG72_pos : 0 < Real.Gamma (7 / 2 : ℝ) := Real.Gamma_pos_of_pos (by norm_num)
  have hpi_gap : (0 : ℝ) < π / 2 - 153 / 100 := by linarith [Real.pi_gt_d2]
  obtain ⟨Mp, hMp, hpoly⟩ := poly3_mul_exp_neg_le hpi_gap
  set C : ℝ := (1 / c₀) * (MΓ / Real.Gamma (7 / 2 : ℝ)) * Real.sqrt (2 * π) * Mp
  refine ⟨C, by positivity, fun w hlo hhi hnorm ↦ ?_⟩
  have hw0 : w ≠ 0 := fun h ↦ by rw [h, norm_zero] at hnorm; linarith
  have hGw : Complex.Gamma w = Complex.Gamma (w + 1) / w := by
    rw [Complex.Gamma_add_one w hw0, mul_div_cancel_left₀ _ hw0]
  set u : ℂ := w + 1
  have hu_re_lo : (1 / 2 : ℝ) ≤ u.re := by simp [u]; linarith
  have hu_re_hi : u.re ≤ 3 := by simp [u]; linarith
  set b : ℝ := 7 / 2 - u.re
  have hb_pos : 0 < b := by dsimp only [b]; linarith
  have hub_eq : u + (b : ℂ) = ((7 / 2 : ℝ) : ℂ) + (w.im : ℂ) * I := by
    apply Complex.ext
    · simp [u, b]
    · simp [u]
  have hbeta := norm_Gamma_le_of_re_pos (u := u) (by linarith) hb_pos
  have hre_sum : u.re + b = 7 / 2 := by dsimp only [b]; ring
  rw [hre_sum, hub_eq] at hbeta
  have hGu_le : Real.Gamma u.re ≤ MΓ := by
    have hmem : u.re ∈ Set.Icc (1 / 2 : ℝ) 3 := ⟨hu_re_lo, hu_re_hi⟩
    have hbnd := hMΓ0 u.re hmem
    rw [Real.norm_of_nonneg (Real.Gamma_pos_of_pos (by linarith)).le] at hbnd
    exact hbnd.trans (le_max_left _ _)
  -- Step Gamma(7/2 + v*I) down to Gamma(1/2 + v*I).
  set s0 : ℂ := ((1 / 2 : ℝ) : ℂ) + (w.im : ℂ) * I
  have hs0 : s0 ≠ 0 := fun h ↦ by have := congrArg Complex.re h; simp [s0] at this
  have hs1 : s0 + 1 ≠ 0 := fun h ↦ by have := congrArg Complex.re h; simp [s0] at this; norm_num at this
  have hs2 : s0 + 2 ≠ 0 := fun h ↦ by have := congrArg Complex.re h; simp [s0] at this; norm_num at this
  have hstep : Complex.Gamma (((7 / 2 : ℝ) : ℂ) + (w.im : ℂ) * I) =
      (s0 + 2) * ((s0 + 1) * (s0 * Complex.Gamma s0)) := by
    have e1 : ((7 / 2 : ℝ) : ℂ) + (w.im : ℂ) * I = (s0 + 2) + 1 := by
      simp only [s0]; push_cast; ring
    have e2 : s0 + 2 = (s0 + 1) + 1 := by ring
    rw [e1, Complex.Gamma_add_one _ hs2, e2, Complex.Gamma_add_one _ hs1,
      Complex.Gamma_add_one _ hs0]
  have hnorm_s0 : ‖s0‖ ≤ 3 + |w.im| := by
    have h := Complex.norm_le_abs_re_add_abs_im s0
    simp only [s0, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
      sub_self, add_zero, add_im, mul_im, zero_add] at h
    rw [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)] at h
    linarith
  have hnorm_s1 : ‖s0 + 1‖ ≤ 3 + |w.im| := by
    have h := Complex.norm_le_abs_re_add_abs_im (s0 + 1)
    have hre : (s0 + 1).re = 3 / 2 := by simp [s0]; norm_num
    have him : (s0 + 1).im = w.im := by simp [s0]
    rw [hre, him, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 2)] at h
    linarith
  have hnorm_s2 : ‖s0 + 2‖ ≤ 3 + |w.im| := by
    have h := Complex.norm_le_abs_re_add_abs_im (s0 + 2)
    have hre : (s0 + 2).re = 5 / 2 := by simp [s0]; norm_num
    have him : (s0 + 2).im = w.im := by simp [s0]
    rw [hre, him, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 5 / 2)] at h
    linarith
  have hG72 : ‖Complex.Gamma (((7 / 2 : ℝ) : ℂ) + (w.im : ℂ) * I)‖ ≤
      (3 + |w.im|) ^ (3 : ℕ) * Real.sqrt (2 * π) * Real.exp (-π * |w.im| / 2) := by
    rw [hstep, norm_mul, norm_mul, norm_mul]
    have hhalf := norm_Gamma_half_add_mul_I_le w.im
    calc ‖s0 + 2‖ * (‖s0 + 1‖ * (‖s0‖ * ‖Complex.Gamma s0‖))
        ≤ (3 + |w.im|) * ((3 + |w.im|) * ((3 + |w.im|) *
            (Real.sqrt (2 * π) * Real.exp (-π * |w.im| / 2)))) := by gcongr
      _ = (3 + |w.im|) ^ (3 : ℕ) * Real.sqrt (2 * π) * Real.exp (-π * |w.im| / 2) := by ring
  have hexp_split : Real.exp (-π * |w.im| / 2) =
      Real.exp (-(π / 2 - 153 / 100) * |w.im|) * Real.exp (-(153 / 100 : ℝ) * |w.im|) := by
    rw [← Real.exp_add]; congr 1; ring
  have hG72' : ‖Complex.Gamma (((7 / 2 : ℝ) : ℂ) + (w.im : ℂ) * I)‖ ≤
      Real.sqrt (2 * π) * Mp * Real.exp (-(153 / 100 : ℝ) * |w.im|) := by
    calc ‖Complex.Gamma (((7 / 2 : ℝ) : ℂ) + (w.im : ℂ) * I)‖
        ≤ (3 + |w.im|) ^ (3 : ℕ) * Real.sqrt (2 * π) *
            (Real.exp (-(π / 2 - 153 / 100) * |w.im|) *
              Real.exp (-(153 / 100 : ℝ) * |w.im|)) := by rw [← hexp_split]; exact hG72
      _ = Real.sqrt (2 * π) * ((3 + |w.im|) ^ (3 : ℕ) *
            Real.exp (-(π / 2 - 153 / 100) * |w.im|)) *
            Real.exp (-(153 / 100 : ℝ) * |w.im|) := by ring
      _ ≤ Real.sqrt (2 * π) * Mp * Real.exp (-(153 / 100 : ℝ) * |w.im|) := by
            gcongr; exact hpoly |w.im| (abs_nonneg _)
  rw [hGw, norm_div]
  calc ‖Complex.Gamma (w + 1)‖ / ‖w‖
      ≤ ‖Complex.Gamma (w + 1)‖ / c₀ :=
        div_le_div_of_nonneg_left (norm_nonneg _) hc₀ hnorm
    _ = (1 / c₀) * ‖Complex.Gamma u‖ := by ring
    _ ≤ (1 / c₀) * ((MΓ / Real.Gamma (7 / 2 : ℝ)) *
          (Real.sqrt (2 * π) * Mp * Real.exp (-(153 / 100 : ℝ) * |w.im|))) := by
        refine mul_le_mul_of_nonneg_left (hbeta.trans ?_) (by positivity)
        exact mul_le_mul (div_le_div_of_nonneg_right hGu_le hG72_pos.le) hG72'
          (norm_nonneg _) (by positivity)
    _ = C * Real.exp (-(153 / 100 : ℝ) * |w.im|) := by dsimp only [C]; ring

/- ### Section 2: Integrability of Two-Sided Exponentials and Mellin Inversion -/

private lemma integrable_exp_neg_abs_mul {c : ℝ} (hc : 0 < c) :
    Integrable (fun v : ℝ ↦ Real.exp (-c * |v|)) := by
  rw [← integrableOn_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ))]
  refine IntegrableOn.union ?_ ?_
  · refine (integrableOn_exp_mul_Iic hc 0).congr_fun (fun v hv ↦ ?_) measurableSet_Iic
    rw [Set.mem_Iic] at hv; rw [abs_of_nonpos hv]; ring_nf
  · refine (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hc) 0).congr_fun
      (fun v hv ↦ ?_) measurableSet_Ioi
    rw [Set.mem_Ioi] at hv; rw [abs_of_pos hv]

private lemma verticalIntegrable_Gamma_two : VerticalIntegrable Complex.Gamma 2 := by
  obtain ⟨C, _, hΓ⟩ := exists_norm_Gamma_strip_le (c₀ := 1) one_pos
  have hcont : Continuous fun t : ℝ ↦ Complex.Gamma ((2 : ℝ) + (t : ℂ) * I) := by
    refine continuous_iff_continuousAt.mpr fun t ↦ ?_
    refine (Complex.differentiableAt_Gamma _ fun m hm ↦ ?_).continuousAt.comp
      (by fun_prop : Continuous fun t : ℝ ↦ ((2 : ℝ) : ℂ) + (t : ℂ) * I).continuousAt
    have hre := congrArg Complex.re hm
    simp at hre
    linarith [Nat.cast_nonneg (α := ℝ) m]
  refine ((integrable_exp_neg_abs_mul (by norm_num : (0 : ℝ) < 153 / 100)).const_mul C).mono'
    hcont.aestronglyMeasurable (Eventually.of_forall fun t ↦ ?_)
  have hnorm : (1 : ℝ) ≤ ‖((2 : ℝ) : ℂ) + (t : ℂ) * I‖ := by
    have := Complex.abs_re_le_norm (((2 : ℝ) : ℂ) + (t : ℂ) * I)
    simp only [ofReal_ofNat] at this ⊢
    simp at this; linarith
  simpa using hΓ (((2 : ℝ) : ℂ) + (t : ℂ) * I) (by simp; norm_num) (by simp) hnorm

private lemma mellinInv_Gamma_two {x : ℝ} (hx : 0 < x) :
    mellinInv 2 Complex.Gamma x = Real.exp (-x) := by
  have hline : ∀ t : ℝ, Complex.Gamma ((2 : ℝ) + (t : ℂ) * I) =
      mellin (fun u : ℝ ↦ (Real.exp (-u) : ℂ)) ((2 : ℝ) + (t : ℂ) * I) := fun t ↦ by
    rw [← Complex.GammaIntegral_eq_mellin, Complex.Gamma_eq_integral (by simp)]
  have hint : VerticalIntegrable (mellin fun u : ℝ ↦ (Real.exp (-u) : ℂ)) 2 :=
    verticalIntegrable_Gamma_two.congr (Eventually.of_forall hline)
  have hconv : MellinConvergent (fun u : ℝ ↦ (Real.exp (-u) : ℂ)) 2 := by
    refine (Complex.GammaIntegral_convergent (s := (2 : ℂ)) (by simp)).congr_fun
      (fun u _ ↦ ?_) measurableSet_Ioi
    simp [smul_eq_mul, mul_comm]
  have h := mellinInv_mellin_eq 2 _ hx hconv hint (by fun_prop)
  rw [← h, mellinInv, mellinInv]
  simp_rw [hline]

private lemma integral_cpow_neg_mul_Gamma_two {y : ℝ} (hy : 0 < y) :
    ∫ t : ℝ, (y : ℂ) ^ (-((2 : ℂ) + (t : ℂ) * I)) * Complex.Gamma ((2 : ℂ) + (t : ℂ) * I) =
      2 * (π : ℂ) * (Real.exp (-y) : ℂ) := by
  have h := mellinInv_Gamma_two hy
  rw [mellinInv, Complex.real_smul] at h
  simp only [smul_eq_mul, ofReal_ofNat] at h
  rw [← h, ← mul_assoc,
    show (2 * (π : ℂ)) * ((1 / (2 * π) : ℝ) : ℂ) = 1 by push_cast; field_simp [Real.pi_ne_zero],
    one_mul]

private lemma hasSum_mellinInv_Gamma_mul_LSeries_two {f : ℕ → ℂ} (hf : f 0 = 0)
    (hs : LSeriesSummable f (2 : ℂ)) {x : ℝ} (hx : 0 < x) :
    HasSum (fun n : ℕ ↦ f n * (Real.exp (-(n : ℝ) * x) : ℂ))
      (((2 * π : ℝ) : ℂ)⁻¹ *
        ∫ t : ℝ, (x : ℂ) ^ (-((2 : ℂ) + (t : ℂ) * I)) *
          (Complex.Gamma ((2 : ℂ) + (t : ℂ) * I) * LSeries f ((2 : ℂ) + (t : ℂ) * I))) := by
  set g : ℕ → ℝ → ℂ := fun n t ↦
    f n * (((n * x : ℝ) : ℂ) ^ (-((2 : ℂ) + (t : ℂ) * I)) *
      Complex.Gamma ((2 : ℂ) + (t : ℂ) * I))
  have hg (n : ℕ) (t : ℝ) :
      (x : ℂ) ^ (-((2 : ℂ) + (t : ℂ) * I)) *
        (Complex.Gamma ((2 : ℂ) + (t : ℂ) * I) * LSeries.term f ((2 : ℂ) + (t : ℂ) * I) n) =
        g n t := by
    rcases eq_or_ne n 0 with rfl | hn
    · simp [g, hf, LSeries.term]
    · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      simp only [g, LSeries.term, hn, ↓reduceIte]
      rw [Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg hn_pos.le hx.le,
        Complex.ofReal_natCast, Complex.cpow_neg (n : ℂ)]
      field_simp
  have hint (n : ℕ) : Integrable (g n) := by
    rcases eq_or_ne n 0 with rfl | hn
    · simp [g, hf]
    · have hnx : 0 < (n : ℝ) * x := mul_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)) hx
      have hcont_pow : Continuous fun t : ℝ ↦
          (((n : ℝ) * x : ℝ) : ℂ) ^ (-((2 : ℂ) + (t : ℂ) * I)) :=
        Continuous.const_cpow (by fun_prop) (Or.inl (ofReal_ne_zero.mpr hnx.ne'))
      have hV' : Integrable fun t : ℝ ↦
          (((n : ℝ) * x : ℝ) : ℂ) ^ (-((2 : ℂ) + (t : ℂ) * I)) *
            Complex.Gamma ((2 : ℂ) + (t : ℂ) * I) := by
        have hG_int : Integrable fun t : ℝ ↦ Complex.Gamma ((2 : ℂ) + (t : ℂ) * I) := by
          simpa only [VerticalIntegrable, ofReal_ofNat] using verticalIntegrable_Gamma_two
        refine (hG_int.norm.const_mul (((n : ℝ) * x) ^ (-(2 : ℝ)))).mono'
          (hcont_pow.aestronglyMeasurable.mul hG_int.aestronglyMeasurable)
          (Eventually.of_forall fun t ↦ ?_)
        rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hnx]
        simp
      exact hV'.const_mul (f n)
  have h_sum : Summable fun n : ℕ ↦ ‖f n‖ / (n : ℝ) ^ (2 : ℝ) := by
    refine hs.norm.congr fun n ↦ ?_
    rw [LSeries.norm_term_eq]
    rcases eq_or_ne n 0 with rfl | hn
    · simp [hf]
    · simp [hn]
  have hnorm (n : ℕ) : ∫ t : ℝ, ‖g n t‖ =
      x ^ (-(2 : ℝ)) * (‖f n‖ / (n : ℝ) ^ (2 : ℝ)) *
        ∫ t : ℝ, ‖Complex.Gamma ((2 : ℂ) + (t : ℂ) * I)‖ := by
    rw [← MeasureTheory.integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
    rcases eq_or_ne n 0 with rfl | hn
    · simp [g, hf]
    · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      simp only [g, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos (mul_pos hn_pos hx)]
      rw [show (-((2 : ℂ) + (t : ℂ) * I)).re = -(2 : ℝ) by simp,
        Real.mul_rpow hn_pos.le hx.le, Real.rpow_neg hn_pos.le]
      field_simp
  have key := hasSum_integral_of_summable_integral_norm hint
    (by simpa only [hnorm] using (h_sum.mul_left _).mul_right _)
  have hterm (n : ℕ) : ∫ t : ℝ, g n t = 2 * (π : ℂ) * (f n * (Real.exp (-(n : ℝ) * x) : ℂ)) := by
    rcases eq_or_ne n 0 with rfl | hn
    · simp [g, hf]
    · have hnx : 0 < (n : ℝ) * x := mul_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)) hx
      simp only [g, MeasureTheory.integral_const_mul, integral_cpow_neg_mul_Gamma_two hnx, neg_mul]
      ring
  have hfull :
      (((2 * π : ℝ) : ℂ)⁻¹ *
        ∫ t : ℝ, (x : ℂ) ^ (-((2 : ℂ) + (t : ℂ) * I)) *
          (Complex.Gamma ((2 : ℂ) + (t : ℂ) * I) * LSeries f ((2 : ℂ) + (t : ℂ) * I))) =
      ((1 / (2 * π) : ℝ) : ℂ) • ∫ t : ℝ, ∑' n : ℕ, g n t := by
    simp only [smul_eq_mul, one_div, ofReal_inv]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
    dsimp only
    unfold LSeries
    rw [← tsum_mul_left, ← tsum_mul_left]
    exact tsum_congr fun n ↦ hg n t
  rw [hfull]
  have key' := key.const_smul (((1 / (2 * π) : ℝ) : ℂ))
  refine key'.congr_fun fun n ↦ ?_
  rw [hterm n, smul_eq_mul]
  push_cast
  have hpi : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp [hpi]

/- ### Section 3: Euler-Maclaurin Growth Bound for Riemann Zeta on `Re s >= 1/2` -/

private lemma norm_riemannZeta_le_two_of_two_le_re {s : ℂ} (hs : 2 ≤ s.re) :
    ‖riemannZeta s‖ ≤ 2 := by
  have hs1 : 1 < s.re := by linarith
  have hsum : Summable (fun n : ℕ ↦ ((n : ℝ) + 1) ^ (-s.re)) := by
    simpa using (summable_nat_add_iff 1).2 (Real.summable_nat_rpow.2 (by linarith : -s.re < -1))
  have hterm : ∀ n : ℕ, ‖(1 : ℂ) / ((n : ℂ) + 1) ^ s‖ = ((n : ℝ) + 1) ^ (-s.re) := fun n ↦ by
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hcast : ((n : ℂ) + 1) = (((n : ℝ) + 1 : ℝ) : ℂ) := by push_cast; ring
    rw [hcast, one_div, norm_inv, Complex.norm_cpow_eq_rpow_re_of_pos hn, Real.rpow_neg hn.le]
  have hnorm_sum : Summable (fun n : ℕ ↦ ‖(1 : ℂ) / ((n : ℂ) + 1) ^ s‖) := by
    simpa only [hterm] using hsum
  rw [zeta_eq_tsum_one_div_nat_add_one_cpow hs1]
  refine (norm_tsum_le_tsum_norm hnorm_sum).trans ?_
  simp_rw [hterm]
  rw [hsum.tsum_eq_zero_add]
  simp only [Nat.cast_zero, zero_add, Real.one_rpow]
  have hshift : Summable (fun n : ℕ ↦ (((n + 1 : ℕ) : ℝ) + 1) ^ (-s.re)) :=
    (summable_nat_add_iff 1).mpr hsum
  have htele : HasSum (fun n : ℕ ↦ (1 : ℝ) / (((n : ℝ) + 1) * ((n : ℝ) + 2))) 1 := by
    have hsplit : ∀ n : ℕ, (1 : ℝ) / (((n : ℝ) + 1) * ((n : ℝ) + 2)) =
        1 / ((n : ℝ) + 1) - 1 / ((n : ℝ) + 2) := fun n ↦ by
      have ha : (n : ℝ) + 1 ≠ 0 := by positivity
      have hb : (n : ℝ) + 2 ≠ 0 := by positivity
      field_simp; ring
    simp_rw [hsplit]
    refine (hasSum_iff_tendsto_nat_of_nonneg (fun n ↦ by rw [← hsplit n]; positivity) 1).mpr ?_
    have hpar : ∀ N : ℕ, ∑ n ∈ range N, (1 / ((n : ℝ) + 1) - 1 / ((n : ℝ) + 2)) =
        1 - 1 / ((N : ℝ) + 1) := by
      intro N; induction N with
      | zero => simp
      | succ k ih => rw [Finset.sum_range_succ, ih, Nat.cast_succ]; ring
    simp_rw [hpar]
    simpa using tendsto_const_nhds.sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hle : ∑' n : ℕ, (((n + 1 : ℕ) : ℝ) + 1) ^ (-s.re) ≤ 1 := by
    calc ∑' n : ℕ, (((n + 1 : ℕ) : ℝ) + 1) ^ (-s.re)
        ≤ ∑' n : ℕ, (1 : ℝ) / (((n : ℝ) + 1) * ((n : ℝ) + 2)) := by
          refine hshift.tsum_le_tsum (fun n ↦ ?_) htele.summable
          have hn : (0 : ℝ) < (n : ℝ) + 2 := by positivity
          rw [Nat.cast_add, Nat.cast_one, show (n : ℝ) + 1 + 1 = (n : ℝ) + 2 by ring,
            Real.rpow_neg hn.le, one_div]
          refine inv_anti₀ (by positivity) ?_
          calc ((n : ℝ) + 1) * ((n : ℝ) + 2) ≤ ((n : ℝ) + 2) ^ (2 : ℝ) := by
                  rw [Real.rpow_two, sq]; nlinarith [Nat.cast_nonneg (α := ℝ) n]
            _ ≤ ((n : ℝ) + 2) ^ s.re :=
                  Real.rpow_le_rpow_of_exponent_le (by linarith [Nat.cast_nonneg (α := ℝ) n]) hs
      _ = 1 := htele.tsum_eq
  linarith

private noncomputable def sawtooth1 (t : ℝ) : ℂ :=
  if (1 : ℝ) ≤ t then ((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ) else 0

private lemma norm_sawtooth1_le (t : ℝ) : ‖sawtooth1 t‖ ≤ 1 := by
  dsimp only [sawtooth1]
  split_ifs with h
  · rw [Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr (Nat.floor_le (by linarith)))]
    linarith [Nat.lt_floor_add_one t]
  · simp

private lemma integral_Ioi_sawtooth1_eq_mellin (s : ℂ) :
    ∫ t in Set.Ioi (1 : ℝ), ((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1)) =
      mellin sawtooth1 (-s) := by
  have hEq : Set.EqOn (fun t : ℝ ↦ (t : ℂ) ^ (-s - 1) • sawtooth1 t)
      ((Set.Ici (1 : ℝ)).indicator fun t ↦
        ((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1))) (Set.Ioi 0) := by
    intro t _
    dsimp only [sawtooth1]
    by_cases h : (1 : ℝ) ≤ t
    · simp only [Set.indicator_of_mem (Set.mem_Ici.mpr h), h, ↓reduceIte, smul_eq_mul, mul_comm,
        neg_add']
    · have hnot : t ∉ Set.Ici (1 : ℝ) := fun ht ↦ h ht
      simp only [Set.indicator_of_notMem hnot, h, ↓reduceIte, smul_zero]
  rw [mellin, setIntegral_congr_fun measurableSet_Ioi hEq,
    setIntegral_indicator measurableSet_Ici,
    Set.inter_eq_right.mpr (Set.Ici_subset_Ioi.mpr zero_lt_one), integral_Ici_eq_integral_Ioi]

private lemma differentiableOn_sawtooth1_integral :
    DifferentiableOn ℂ
      (fun s : ℂ ↦ ∫ t in Set.Ioi (1 : ℝ), ((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1)))
      {s : ℂ | 0 < s.re} := by
  have hmeas : Measurable sawtooth1 := by
    change Measurable (fun t : ℝ ↦ if (1 : ℝ) ≤ t then ((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ) else 0)
    refine Measurable.ite measurableSet_Ici ?_ measurable_const
    exact Complex.continuous_ofReal.measurable.comp
      (measurable_id.sub (measurable_from_top.comp Nat.measurable_floor))
  have hloc : LocallyIntegrableOn sawtooth1 (Set.Ioi 0) volume :=
    (locallyIntegrableOn_const (1 : ℝ)).mono hmeas.aestronglyMeasurable
      (Eventually.of_forall fun t ↦ by simpa using norm_sawtooth1_le t)
  intro s hs
  have hO_inf : sawtooth1 =O[atTop] fun t : ℝ ↦ t ^ (-(0 : ℝ)) :=
    Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun t ↦ by simpa using norm_sawtooth1_le t)
  have hO_zero : sawtooth1 =O[𝓝[>] (0 : ℝ)] fun t : ℝ ↦ t ^ (-((-s.re - 1) : ℝ)) := by
    refine Asymptotics.IsBigO.of_bound 0 ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    simp [sawtooth1, not_le.mpr ht.2]
  have hmellin : DifferentiableAt ℂ (fun z : ℂ ↦ mellin sawtooth1 (-z)) s :=
    (mellin_differentiableAt_of_isBigO_rpow (a := (0 : ℝ)) (b := -s.re - 1) hloc hO_inf
      (by simpa using hs) hO_zero (by simp only [neg_re]; linarith)).comp s differentiableAt_id.neg
  simp_rw [integral_Ioi_sawtooth1_eq_mellin]
  exact hmellin.differentiableWithinAt

private lemma integrableOn_sawtooth1_mul_cpow {s : ℂ} (hs : 0 < s.re) :
    IntegrableOn (fun t : ℝ ↦ ((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1))) (Set.Ioi 1) := by
  have hdom : IntegrableOn (fun t : ℝ ↦ t ^ (-(s.re + 1))) (Set.Ioi 1) :=
    integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one
  have hcpow_meas : AEStronglyMeasurable (fun t : ℝ ↦ (t : ℂ) ^ (-(s + 1)))
      (volume.restrict (Set.Ioi (1 : ℝ))) :=
    ContinuousOn.aestronglyMeasurable (fun t ht ↦
      (Complex.continuousAt_ofReal_cpow_const t (-(s + 1))
        (Or.inr (zero_lt_one.trans ht).ne')).continuousWithinAt) measurableSet_Ioi
  have hm : Measurable (fun t : ℝ ↦ ((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.measurable.comp
      (measurable_id.sub (measurable_from_top.comp Nat.measurable_floor))
  refine hdom.mono' (hm.aestronglyMeasurable.mul hcpow_meas) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht_pos : 0 < t := zero_lt_one.trans ht
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (sub_nonneg.mpr (Nat.floor_le ht_pos.le)),
    Complex.norm_cpow_eq_rpow_re_of_pos ht_pos]
  simp only [neg_re, add_re, one_re]
  exact mul_le_of_le_one_left (Real.rpow_nonneg ht_pos.le _) (by linarith [Nat.lt_floor_add_one t])

private lemma integral_Ioi_one_cpow_eq {s : ℂ} (hs : 1 < s.re) :
    ∫ t in Set.Ioi (1 : ℝ), (t : ℂ) ^ (-s) = 1 / (s - 1) := by
  have hint : IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ (-s)) (Set.Ioi 1) := by
    refine (integrableOn_Ioi_rpow_of_lt (by linarith : -s.re < -1) zero_lt_one).mono'
      (ContinuousOn.aestronglyMeasurable (fun t ht ↦
        (Complex.continuousAt_ofReal_cpow_const t (-s)
          (Or.inr (zero_lt_one.trans ht).ne')).continuousWithinAt) measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [Complex.norm_cpow_eq_rpow_re_of_pos (zero_lt_one.trans ht)]; simp
  have hlim : Tendsto (fun R : ℝ ↦ ∫ t in (1 : ℝ)..R, (t : ℂ) ^ (-s)) atTop
      (𝓝 (∫ t in Set.Ioi (1 : ℝ), (t : ℂ) ^ (-s))) :=
    intervalIntegral_tendsto_integral_Ioi (1 : ℝ) hint tendsto_id
  have heval : ∀ᶠ R : ℝ in atTop,
      ∫ t in (1 : ℝ)..R, (t : ℂ) ^ (-s) = ((R : ℂ) ^ (1 - s) - 1) / (1 - s) := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
    have hF : ∀ t ∈ Set.uIcc (1 : ℝ) R,
        HasDerivAt (fun x : ℝ ↦ (x : ℂ) ^ (1 - s) / (1 - s)) ((t : ℂ) ^ (-s)) t := by
      intro t ht
      rw [Set.uIcc_of_le hR] at ht
      have ht_pos : 0 < t := zero_lt_one.trans_le ht.1
      have hne : -s ≠ -1 := fun h ↦ by have := congrArg Complex.re h; simp at this; linarith
      simpa only [show -s + 1 = 1 - s by ring] using hasDerivAt_ofReal_cpow_const' ht_pos.ne' hne
    have hcont : IntervalIntegrable (fun t : ℝ ↦ (t : ℂ) ^ (-s)) volume (1 : ℝ) R :=
      ContinuousOn.intervalIntegrable fun t ht ↦ by
        rw [Set.uIcc_of_le hR] at ht
        exact (Complex.continuousAt_ofReal_cpow_const t (-s)
          (Or.inr (zero_lt_one.trans_le ht.1).ne')).continuousWithinAt
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hcont]
    simp only [Complex.ofReal_one, Complex.one_cpow]
    ring
  have hlim2 : Tendsto (fun R : ℝ ↦ ((R : ℂ) ^ (1 - s) - 1) / (1 - s)) atTop
      (𝓝 (1 / (s - 1))) := by
    have hR0 : Tendsto (fun R : ℝ ↦ (R : ℂ) ^ (1 - s)) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hre : (1 - s).re < 0 := by simp; linarith
      refine (tendsto_rpow_neg_atTop (neg_pos.mpr hre)).congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hR, neg_neg]
    have hlim' := (hR0.sub_const (1 : ℂ)).div_const (1 - s)
    convert hlim' using 2
    have hne : s - 1 ≠ 0 := sub_ne_zero.mpr fun h ↦ by simp [h] at hs
    have hne' : 1 - s ≠ 0 := sub_ne_zero.mpr fun h ↦ by simp [← h] at hs
    field_simp [hne, hne']; ring
  exact tendsto_nhds_unique hlim (hlim2.congr' (heval.mono fun _ h ↦ h.symm))

private lemma riemannZeta_eq_one_add_inv_sub_mul_integral {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1) :
    riemannZeta s = 1 + 1 / (s - 1) -
      s * ∫ t in Set.Ioi (1 : ℝ), ((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1)) := by
  set RHS : ℂ → ℂ := fun z ↦
    z - (z - 1) * z *
      ∫ t in Set.Ioi (1 : ℝ), ((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ) * (t : ℂ) ^ (-(z + 1))
  have hopen : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const continuous_re
  have hRHS_an : AnalyticOnNhd ℂ RHS {z : ℂ | 0 < z.re} :=
    (differentiable_id.differentiableOn.sub
      (((differentiable_id.sub_const 1).mul differentiable_id).differentiableOn.mul
        differentiableOn_sawtooth1_integral)).analyticOnNhd hopen
  have hZ_an : AnalyticOnNhd ℂ riemannZeta₁ {z : ℂ | 0 < z.re} :=
    differentiable_riemannZeta₁.differentiableOn.analyticOnNhd hopen
  have heq : RHS =ᶠ[𝓝 2] riemannZeta₁ := by
    filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds
      (by norm_num : (2 : ℂ) ∈ {z : ℂ | 1 < z.re})] with z hz
    have hz1 : z ≠ 1 := fun h ↦ by simp [h] at hz
    have hz1' : z - 1 ≠ 0 := sub_ne_zero.mpr hz1
    have hO1 : (fun n : ℕ ↦ ∑ k ∈ Icc 1 n, (1 : ℂ)) =O[atTop] fun n ↦ (n : ℝ) ^ (1 : ℝ) :=
      Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun n ↦ by simp)
    have hL1 : riemannZeta z =
        z * ∫ t in Set.Ioi (1 : ℝ), (⌊t⌋₊ : ℂ) * (t : ℂ) ^ (-(z + 1)) := by
      have h := LSeries_eq_mul_integral (1 : ℕ → ℂ) zero_le_one hz
        (LSeriesSummable_one_iff.mpr hz) hO1
      rw [LSeries_one_eq_riemannZeta hz] at h
      rw [h]; congr 1
      exact setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by simp
    have ht_int : IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ (-z)) (Set.Ioi 1) := by
      refine (integrableOn_Ioi_rpow_of_lt (by linarith : -z.re < -1) zero_lt_one).mono'
        (ContinuousOn.aestronglyMeasurable (fun t ht ↦
          (Complex.continuousAt_ofReal_cpow_const t (-z)
            (Or.inr (zero_lt_one.trans ht).ne')).continuousWithinAt) measurableSet_Ioi) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      rw [Complex.norm_cpow_eq_rpow_re_of_pos (zero_lt_one.trans ht)]; simp
    have hsub_eq : Set.EqOn (fun t : ℝ ↦ (⌊t⌋₊ : ℂ) * (t : ℂ) ^ (-(z + 1)))
        (fun t : ℝ ↦ (t : ℂ) ^ (-z) - ((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ) * (t : ℂ) ^ (-(z + 1)))
        (Set.Ioi (1 : ℝ)) := by
      intro t ht
      have ht_pos : 0 < t := zero_lt_one.trans ht
      have ht_ne : (t : ℂ) ≠ 0 := by exact_mod_cast ht_pos.ne'
      have hpow : (t : ℂ) ^ (-z) = (t : ℂ) * (t : ℂ) ^ (-(z + 1)) := by
        rw [show (-z : ℂ) = 1 + -(z + 1) by ring, Complex.cpow_add _ _ ht_ne, Complex.cpow_one]
      dsimp only
      rw [hpow, Complex.ofReal_sub, Complex.ofReal_natCast]; ring
    rw [setIntegral_congr_fun measurableSet_Ioi hsub_eq,
      integral_sub ht_int (integrableOn_sawtooth1_mul_cpow (zero_lt_one.trans hz)),
      integral_Ioi_one_cpow_eq hz, mul_sub] at hL1
    have hzeta1 : riemannZeta₁ z = (z - 1) * riemannZeta z := by
      rw [riemannZeta_eq_inv_sub_mul hz1]; field_simp [hz1']
    rw [hzeta1, hL1]
    dsimp only [RHS]
    field_simp [hz1']
  have hident := hRHS_an.eqOn_of_preconnected_of_eventuallyEq hZ_an
    (convex_halfSpace_re_gt 0).isPreconnected
    (by norm_num : (2 : ℂ) ∈ {z : ℂ | 0 < z.re}) heq hs
  dsimp only [RHS] at hident
  rw [riemannZeta_eq_inv_sub_mul hs1, ← hident]
  have hs1' : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
  field_simp [hs1']; ring

private lemma norm_riemannZeta_le_of_half_le_re {s : ℂ} (hre : (1 / 2 : ℝ) ≤ s.re)
    (him : 1 ≤ |s.im|) :
    ‖riemannZeta s‖ ≤ 4 * (1 + |s.im|) + 2 * s.re := by
  have hs_pos : 0 < s.re := by linarith
  have ht_ne : s.im ≠ 0 := fun h ↦ by rw [h, abs_zero] at him; linarith
  have hs1 : s ≠ 1 := fun h ↦ ht_ne (by simp [h])
  rw [riemannZeta_eq_one_add_inv_sub_mul_integral hs_pos hs1]
  have h1 : ‖(1 : ℂ) / (s - 1)‖ ≤ 1 := by
    rw [one_div, norm_inv]
    have hle : |s.im| ≤ ‖s - 1‖ := by simpa using Complex.abs_im_le_norm (s - 1)
    exact inv_le_one_of_one_le₀ (him.trans hle)
  set I_saw : ℂ :=
    ∫ t in Set.Ioi (1 : ℝ), ((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1))
  have hint_le : ‖I_saw‖ ≤ 1 / s.re := by
    have hdom : IntegrableOn (fun t : ℝ ↦ t ^ (-(s.re + 1))) (Set.Ioi 1) :=
      integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one
    have hle : ‖I_saw‖ ≤ ∫ t in Set.Ioi (1 : ℝ), t ^ (-(s.re + 1)) := by
      refine (norm_integral_le_integral_norm _).trans ?_
      refine setIntegral_mono_on (integrableOn_sawtooth1_mul_cpow hs_pos).norm hdom
        measurableSet_Ioi fun t ht ↦ ?_
      have ht_pos : 0 < t := zero_lt_one.trans ht
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (sub_nonneg.mpr (Nat.floor_le ht_pos.le)),
        Complex.norm_cpow_eq_rpow_re_of_pos ht_pos]
      simp only [neg_re, add_re, one_re]
      exact mul_le_of_le_one_left (Real.rpow_nonneg ht_pos.le _)
        (by linarith [Nat.lt_floor_add_one t])
    refine hle.trans_eq ?_
    rw [integral_Ioi_rpow_of_lt (by linarith) zero_lt_one, Real.one_rpow]
    have hne : -s.re ≠ 0 := by linarith
    have h1' : -(s.re + 1) + 1 = -s.re := by ring
    rw [h1']; field_simp [hne]
  have hs_le : ‖s‖ ≤ s.re + |s.im| := by
    calc ‖s‖ ≤ |s.re| + |s.im| := Complex.norm_le_abs_re_add_abs_im s
      _ = s.re + |s.im| := by rw [abs_of_pos hs_pos]
  have hmul_le : ‖s * I_saw‖ ≤ 2 * (s.re + |s.im|) := by
    rw [norm_mul]
    calc ‖s‖ * ‖I_saw‖ ≤ (s.re + |s.im|) * (1 / s.re) :=
          mul_le_mul hs_le hint_le (norm_nonneg _) (by positivity)
      _ = (s.re + |s.im|) / s.re := by ring
      _ ≤ (s.re + |s.im|) / (1 / 2) := div_le_div_of_nonneg_left (by positivity) (by norm_num) hre
      _ = 2 * (s.re + |s.im|) := by ring
  have htri : ‖(1 : ℂ) + 1 / (s - 1) - s * I_saw‖ ≤ ‖(1 : ℂ)‖ + ‖(1 : ℂ) / (s - 1)‖ + ‖s * I_saw‖ := by
    calc ‖(1 : ℂ) + 1 / (s - 1) - s * I_saw‖
        ≤ ‖(1 : ℂ) + 1 / (s - 1)‖ + ‖s * I_saw‖ := norm_sub_le _ _
      _ ≤ (‖(1 : ℂ)‖ + ‖(1 : ℂ) / (s - 1)‖) + ‖s * I_saw‖ := by gcongr; exact norm_add_le _ _
  rw [norm_one] at htri
  linarith

private lemma exists_norm_riemannZeta_half_linear :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, ‖riemannZeta ((1 / 2 : ℝ) + (t : ℂ) * I)‖ ≤ C * (1 + |t|) := by
  have hcont : Continuous fun t : ℝ ↦ riemannZeta ((1 / 2 : ℝ) + (t : ℂ) * I) := by
    refine continuous_iff_continuousAt.mpr fun t ↦ ?_
    have hne : ((1 / 2 : ℝ) : ℂ) + (t : ℂ) * I ≠ 1 := fun h ↦ by
      have := congrArg Complex.re h; simp at this
    exact (differentiableAt_riemannZeta hne).continuousAt.comp
      (f := fun t : ℝ ↦ ((1 / 2 : ℝ) : ℂ) + (t : ℂ) * I)
      (by fun_prop : Continuous fun t : ℝ ↦ ((1 / 2 : ℝ) : ℂ) + (t : ℂ) * I).continuousAt
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Set.Icc (-1 : ℝ) 1) hcont.continuousOn
  refine ⟨max 5 (max M 1), by positivity, fun t ↦ ?_⟩
  rcases le_or_gt 1 |t| with ht | ht
  · have h1 := norm_riemannZeta_le_of_half_le_re (s := ((1 / 2 : ℝ) : ℂ) + (t : ℂ) * I)
      (by simp) (by simpa using ht)
    simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
      add_zero, add_im, mul_im, zero_add] at h1
    have hC5 : (5 : ℝ) ≤ max 5 (max M 1) := le_max_left _ _
    nlinarith [abs_nonneg t]
  · have hb := hM t (abs_le.mp ht.le)
    have hCM : M ≤ max 5 (max M 1) := (le_max_left _ _).trans (le_max_right _ _)
    have hCpos : (0 : ℝ) ≤ max 5 (max M 1) := le_trans (by norm_num) (le_max_left _ _)
    nlinarith [abs_nonneg t]

/- ### Section 4: Truncated Moebius Mollifier and Convolution -/

private noncomputable def mollifierDirichlet (X₀ : ℕ) (s : ℂ) : ℂ :=
  ∑ m ∈ Finset.Icc 1 X₀, ((ArithmeticFunction.moebius m : ℤ) : ℂ) * (m : ℂ) ^ (-s)

private def mollifierConv (X₀ : ℕ) (n : ℕ) : ℂ :=
  if n = 0 then 0 else ∑ d ∈ n.divisors.filter (· ≤ X₀), ((ArithmeticFunction.moebius d : ℤ) : ℂ)

private lemma mollifierConv_zero (X₀ : ℕ) : mollifierConv X₀ 0 = 0 := by
  simp [mollifierConv]

private lemma mollifierConv_one {X₀ : ℕ} (hX : 1 ≤ X₀) : mollifierConv X₀ 1 = 1 := by
  simp [mollifierConv, Finset.filter_singleton, hX]

private lemma mollifierConv_eq_zero_of_le {X₀ n : ℕ} (h2 : 2 ≤ n) (hle : n ≤ X₀) :
    mollifierConv X₀ n = 0 := by
  have hn0 : n ≠ 0 := by omega
  simp only [mollifierConv, hn0, ↓reduceIte]
  have hfilt : n.divisors.filter (· ≤ X₀) = n.divisors :=
    Finset.filter_true_of_mem fun d hd ↦
      (Nat.le_of_dvd (by omega) (Nat.mem_divisors.mp hd).1).trans hle
  rw [hfilt]
  have h := congrFun (congrArg DFunLike.coe ArithmeticFunction.moebius_mul_coe_zeta) n
  simp only [ArithmeticFunction.mul_apply, ArithmeticFunction.natCoe_apply,
    ArithmeticFunction.zeta_apply, ArithmeticFunction.one_apply, show n ≠ 1 by omega,
    ↓reduceIte] at h
  have hsum_int : ∑ d ∈ n.divisors, (μ d : ℤ) = 0 := by
    rw [← Nat.sum_divisorsAntidiagonal (f := fun d _ ↦ (μ d : ℤ))]
    convert h using 1
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hp2 : p.2 ≠ 0 := by
      have hm := (Nat.mem_divisorsAntidiagonal.mp hp).1
      intro h0; rw [h0, mul_zero] at hm; exact hn0 hm.symm
    simp [hp2]
  exact_mod_cast hsum_int

private lemma norm_mollifierConv_le_sigma0 (X₀ n : ℕ) :
    ‖mollifierConv X₀ n‖ ≤ (ArithmeticFunction.sigma 0 n : ℝ) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [mollifierConv]
  · simp only [mollifierConv, hn, ↓reduceIte]
    have hsig : (ArithmeticFunction.sigma 0 n : ℝ) = ∑ _d ∈ n.divisors, (1 : ℝ) := by
      simp [ArithmeticFunction.sigma_apply]
    rw [hsig]
    refine (norm_sum_le _ _).trans ?_
    calc ∑ d ∈ n.divisors.filter (· ≤ X₀), ‖(μ d : ℂ)‖
        ≤ ∑ d ∈ n.divisors.filter (· ≤ X₀), (1 : ℝ) := by
          refine Finset.sum_le_sum fun d _ ↦ ?_
          rw [Complex.norm_intCast]
          exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := d)
      _ ≤ ∑ _d ∈ n.divisors, (1 : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦ zero_le_one

private lemma norm_mollifierConv_le_nat (X₀ n : ℕ) : ‖mollifierConv X₀ n‖ ≤ (n : ℝ) := by
  refine (norm_mollifierConv_le_sigma0 X₀ n).trans ?_
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [ArithmeticFunction.sigma_apply]
    simp only [pow_zero, Finset.sum_const, smul_eq_mul, mul_one]
    have hsub : n.divisors ⊆ Finset.Icc 1 n := fun d hd ↦ by
      rw [Nat.mem_divisors] at hd
      rw [Finset.mem_Icc]
      exact ⟨Nat.pos_of_dvd_of_pos hd.1 (Nat.pos_of_ne_zero hn),
        Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd.1⟩
    have hcard : n.divisors.card ≤ n := (Finset.card_le_card hsub).trans (by simp)
    exact_mod_cast hcard

private lemma norm_mollifierDirichlet_le_two_sqrt {X₀ : ℕ} {s : ℂ} (hs : (1 / 2 : ℝ) ≤ s.re) :
    ‖mollifierDirichlet X₀ s‖ ≤ 2 * Real.sqrt (X₀ : ℝ) := by
  refine (norm_sum_le _ _).trans ?_
  have h1 : ∀ m ∈ Finset.Icc 1 X₀,
      ‖(μ m : ℂ) * (m : ℂ) ^ (-s)‖ ≤
        2 * (Real.sqrt (m : ℝ) - Real.sqrt ((m - 1 : ℕ) : ℝ)) := by
    intro m hm
    rw [Finset.mem_Icc] at hm
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    have hμ : ‖(μ m : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_intCast]; exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := m)
    have hpow : ‖(m : ℂ) ^ (-s)‖ ≤ (m : ℝ) ^ (-1 / 2 : ℝ) := by
      rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hm_pos, neg_re]
      exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hm.1) (by linarith)
    have hsqrt : (m : ℝ) ^ (-1 / 2 : ℝ) ≤
        2 * (Real.sqrt (m : ℝ) - Real.sqrt ((m - 1 : ℕ) : ℝ)) := by
      have hm1 : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by rw [Nat.cast_sub hm.1, Nat.cast_one]
      have hsq_pos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hm_pos
      have hdiff_id : (Real.sqrt (m : ℝ) - Real.sqrt ((m - 1 : ℕ) : ℝ)) *
          (Real.sqrt (m : ℝ) + Real.sqrt ((m - 1 : ℕ) : ℝ)) = 1 := by
        have h1' : (Real.sqrt (m : ℝ)) ^ 2 = (m : ℝ) := Real.sq_sqrt hm_pos.le
        have h2' : (Real.sqrt ((m - 1 : ℕ) : ℝ)) ^ 2 = (m : ℝ) - 1 := by
          rw [Real.sq_sqrt (Nat.cast_nonneg _), hm1]
        nlinarith
      have hle_sum : Real.sqrt (m : ℝ) + Real.sqrt ((m - 1 : ℕ) : ℝ) ≤ 2 * Real.sqrt (m : ℝ) := by
        have := Real.sqrt_le_sqrt (show ((m - 1 : ℕ) : ℝ) ≤ (m : ℝ) by
          exact_mod_cast Nat.sub_le m 1)
        linarith
      have hrpow_inv : (m : ℝ) ^ (-1 / 2 : ℝ) = (Real.sqrt (m : ℝ))⁻¹ := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hm_pos.le]; congr 1; ring
      rw [hrpow_inv]
      have h2_le : 1 / (2 * Real.sqrt (m : ℝ)) ≤
          Real.sqrt (m : ℝ) - Real.sqrt ((m - 1 : ℕ) : ℝ) := by
        rw [div_le_iff₀ (by positivity)]
        calc (1 : ℝ) = (Real.sqrt (m : ℝ) - Real.sqrt ((m - 1 : ℕ) : ℝ)) *
              (Real.sqrt (m : ℝ) + Real.sqrt ((m - 1 : ℕ) : ℝ)) := hdiff_id.symm
          _ ≤ (Real.sqrt (m : ℝ) - Real.sqrt ((m - 1 : ℕ) : ℝ)) * (2 * Real.sqrt (m : ℝ)) := by
              have hnn : 0 ≤ Real.sqrt (m : ℝ) - Real.sqrt ((m - 1 : ℕ) : ℝ) := by
                have := Real.sqrt_le_sqrt (show ((m - 1 : ℕ) : ℝ) ≤ (m : ℝ) by
                  exact_mod_cast Nat.sub_le m 1)
                linarith
              gcongr
      have heq : (Real.sqrt (m : ℝ))⁻¹ = 2 * (1 / (2 * Real.sqrt (m : ℝ))) := by
        field_simp [hsq_pos.ne']
      linarith
    calc ‖(μ m : ℂ) * (m : ℂ) ^ (-s)‖ = ‖(μ m : ℂ)‖ * ‖(m : ℂ) ^ (-s)‖ := norm_mul _ _
      _ ≤ 1 * (m : ℝ) ^ (-1 / 2 : ℝ) := mul_le_mul hμ hpow (norm_nonneg _) zero_le_one
      _ = (m : ℝ) ^ (-1 / 2 : ℝ) := one_mul _
      _ ≤ 2 * (Real.sqrt (m : ℝ) - Real.sqrt ((m - 1 : ℕ) : ℝ)) := hsqrt
  have htel : ∀ N : ℕ, ∑ m ∈ Finset.Icc 1 N,
      2 * (Real.sqrt (m : ℝ) - Real.sqrt ((m - 1 : ℕ) : ℝ)) = 2 * Real.sqrt (N : ℝ) := by
    intro N; induction N with
    | zero => simp
    | succ k ih =>
      rw [show Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) by
            ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
        Finset.sum_insert (by simp), ih]
      simp only [Nat.add_sub_cancel]; ring
  exact (Finset.sum_le_sum h1).trans_eq (htel X₀)

private lemma LSeries_mollifierConv_eq (X₀ : ℕ) {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (mollifierConv X₀) s ∧
    LSeries (mollifierConv X₀) s = riemannZeta s * mollifierDirichlet X₀ s := by
  set g : ℕ → ℂ := fun m ↦ if 1 ≤ m ∧ m ≤ X₀ then (μ m : ℂ) else 0
  have hg_sum : LSeriesSummable g s := by
    refine summable_of_ne_finset_zero (s := Finset.Icc 1 X₀) fun n hn ↦ ?_
    rw [Finset.mem_Icc] at hn; simp [LSeries.term, g, hn]
  have h1_sum : LSeriesSummable (1 : ℕ → ℂ) s := LSeriesSummable_one_iff.mpr hs
  have hconv_eq : LSeries.convolution (1 : ℕ → ℂ) g = mollifierConv X₀ := by
    ext n
    rcases eq_or_ne n 0 with rfl | hn
    · simp [mollifierConv]
    · rw [LSeries.convolution_def]
      simp only [mollifierConv, hn, ↓reduceIte, Pi.one_apply, one_mul]
      have hswap : ∑ p ∈ n.divisorsAntidiagonal, g p.2 = ∑ d ∈ n.divisors, g d := by
        rw [Nat.sum_divisorsAntidiagonal (f := fun _ d ↦ g d)]
        exact Finset.sum_nbij (fun d ↦ n / d)
          (fun d hd ↦ Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.mem_divisors.mp hd).1, hn⟩)
          (fun d₁ hd₁ d₂ hd₂ h ↦ by
            have h1 := Nat.mul_div_cancel' (Nat.mem_divisors.mp hd₁).1
            have h2 := Nat.mul_div_cancel' (Nat.mem_divisors.mp hd₂).1
            dsimp only at h
            have hq0 : n / d₁ ≠ 0 := by
              intro hz; rw [hz, mul_zero] at h1; exact hn h1.symm
            exact Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hq0) (by rw [h1, h, h2]))
          (fun q hq ↦ ⟨n / q,
            Finset.mem_coe.mpr (Nat.mem_divisors.mpr
              ⟨Nat.div_dvd_of_dvd (Nat.mem_divisors.mp hq).1, hn⟩),
            by dsimp only; exact Nat.div_div_self (Nat.mem_divisors.mp hq).1 hn⟩)
          (fun _ _ ↦ rfl)
      rw [hswap]
      simp only [g]
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
      ext d
      simp only [Finset.mem_filter, Nat.mem_divisors]
      constructor
      · rintro ⟨⟨hdvd, hn0⟩, _, hle⟩; exact ⟨⟨hdvd, hn0⟩, hle⟩
      · rintro ⟨⟨hdvd, hn0⟩, hle⟩
        exact ⟨⟨hdvd, hn0⟩, Nat.pos_of_dvd_of_pos hdvd (Nat.pos_of_ne_zero hn0), hle⟩
  have hg_val : LSeries g s = mollifierDirichlet X₀ s := by
    rw [LSeries, tsum_eq_sum (s := Finset.Icc 1 X₀) (fun n hn ↦ by
      rw [Finset.mem_Icc] at hn; simp [LSeries.term, g, hn])]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [Finset.mem_Icc] at hm
    have hm0 : m ≠ 0 := by omega
    simp only [LSeries.term, g, hm, hm0, and_self, ↓reduceIte, Complex.cpow_neg, div_eq_mul_inv]
  refine ⟨?_, ?_⟩
  · rw [← hconv_eq]; exact h1_sum.convolution hg_sum
  · rw [← hconv_eq, LSeries_convolution' h1_sum hg_sum, LSeries_one_eq_riemannZeta hs, hg_val]

/- ### Section 5: Elementary Rectangular Pole Integral and Contour Shift -/

private lemma integral_horiz_inv_sub (x₁ x₂ y : ℝ) (z₀ : ℂ) (hy : y ≠ z₀.im) :
    ∫ x : ℝ in x₁..x₂, ((x : ℂ) + (y : ℂ) * I - z₀)⁻¹ =
      (((1 / 2 : ℝ) * Real.log ((x₂ - z₀.re) ^ 2 + (y - z₀.im) ^ 2) : ℝ) : ℂ) -
        I * (Real.arctan ((x₂ - z₀.re) / (y - z₀.im)) : ℂ) -
      ((((1 / 2 : ℝ) * Real.log ((x₁ - z₀.re) ^ 2 + (y - z₀.im) ^ 2) : ℝ) : ℂ) -
        I * (Real.arctan ((x₁ - z₀.re) / (y - z₀.im)) : ℂ)) := by
  set a : ℝ := z₀.re
  set b : ℝ := z₀.im
  have hby : y - b ≠ 0 := sub_ne_zero.mpr hy
  have hdenom_pos : ∀ x : ℝ, 0 < (x - a) ^ 2 + (y - b) ^ 2 := fun x ↦ by
    have : 0 < (y - b) ^ 2 := sq_pos_of_ne_zero hby
    nlinarith [sq_nonneg (x - a)]
  have hderiv : ∀ x : ℝ, HasDerivAt
      (fun u : ℝ ↦ (((1 / 2 : ℝ) * Real.log ((u - a) ^ 2 + (y - b) ^ 2) : ℝ) : ℂ) -
        I * (Real.arctan ((u - a) / (y - b)) : ℂ))
      (((x : ℂ) + (y : ℂ) * I - z₀)⁻¹) x := by
    intro x
    have hd_sq : HasDerivAt (fun u : ℝ ↦ (u - a) ^ 2 + (y - b) ^ 2) (2 * (x - a)) x := by
      have h1 : HasDerivAt (fun u : ℝ ↦ u - a) 1 x := (hasDerivAt_id x).sub_const a
      simpa using ((h1.pow 2).add_const ((y - b) ^ 2))
    have hd_log : HasDerivAt
        (fun u : ℝ ↦ (1 / 2 : ℝ) * Real.log ((u - a) ^ 2 + (y - b) ^ 2))
        ((x - a) / ((x - a) ^ 2 + (y - b) ^ 2)) x :=
      ((hd_sq.log (hdenom_pos x).ne').const_mul (1 / 2 : ℝ)).congr_deriv (by ring)
    have hd_atan : HasDerivAt (fun u : ℝ ↦ Real.arctan ((u - a) / (y - b)))
        ((y - b) / ((x - a) ^ 2 + (y - b) ^ 2)) x := by
      have h1 : HasDerivAt (fun u : ℝ ↦ (u - a) / (y - b)) (1 / (y - b)) x :=
        ((hasDerivAt_id x).sub_const a).div_const (y - b)
      refine h1.arctan.congr_deriv ?_
      have hpos : (x - a) ^ 2 + (y - b) ^ 2 ≠ 0 := (hdenom_pos x).ne'
      have hpos2 : 1 + ((x - a) / (y - b)) ^ 2 ≠ 0 := by positivity
      field_simp [hby, hpos, hpos2]
      ring
    refine ((hd_log.ofReal_comp).fun_sub ((hd_atan.ofReal_comp).const_mul I)).congr_deriv ?_
    have hsub : (x : ℂ) + (y : ℂ) * I - z₀ = ((x - a : ℝ) : ℂ) + ((y - b : ℝ) : ℂ) * I := by
      apply Complex.ext <;> simp [a, b]
    have hdenC : (((x - a) ^ 2 + (y - b) ^ 2 : ℝ) : ℂ) ≠ 0 :=
      ofReal_ne_zero.mpr (hdenom_pos x).ne'
    rw [hsub]
    refine eq_inv_of_mul_eq_one_left ?_
    push_cast at hdenC ⊢
    field_simp [hdenC]
    linear_combination -((((y : ℂ) - (b : ℂ)) ^ 2) * Complex.I_sq)
  have hcont : Continuous fun x : ℝ ↦ ((x : ℂ) + (y : ℂ) * I - z₀)⁻¹ := by
    refine Continuous.inv₀ (by fun_prop) fun x h ↦ ?_
    have := congrArg Complex.im h; simp at this; exact hby this
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hderiv x)
    (hcont.intervalIntegrable x₁ x₂)

private lemma integral_vert_inv_sub (x y₁ y₂ : ℝ) (z₀ : ℂ) (hx : x ≠ z₀.re) :
    I * ∫ y : ℝ in y₁..y₂, ((x : ℂ) + (y : ℂ) * I - z₀)⁻¹ =
      (((1 / 2 : ℝ) * Real.log ((x - z₀.re) ^ 2 + (y₂ - z₀.im) ^ 2) : ℝ) : ℂ) +
        I * (Real.arctan ((y₂ - z₀.im) / (x - z₀.re)) : ℂ) -
      ((((1 / 2 : ℝ) * Real.log ((x - z₀.re) ^ 2 + (y₁ - z₀.im) ^ 2) : ℝ) : ℂ) +
        I * (Real.arctan ((y₁ - z₀.im) / (x - z₀.re)) : ℂ)) := by
  set a : ℝ := z₀.re
  set b : ℝ := z₀.im
  have hax : x - a ≠ 0 := sub_ne_zero.mpr hx
  have hdenom_pos : ∀ y : ℝ, 0 < (x - a) ^ 2 + (y - b) ^ 2 := fun y ↦ by
    have : 0 < (x - a) ^ 2 := sq_pos_of_ne_zero hax
    nlinarith [sq_nonneg (y - b)]
  rw [← intervalIntegral.integral_const_mul]
  have hderiv : ∀ y : ℝ, HasDerivAt
      (fun v : ℝ ↦ (((1 / 2 : ℝ) * Real.log ((x - a) ^ 2 + (v - b) ^ 2) : ℝ) : ℂ) +
        I * (Real.arctan ((v - b) / (x - a)) : ℂ))
      (I * ((x : ℂ) + (y : ℂ) * I - z₀)⁻¹) y := by
    intro y
    have hd_sq : HasDerivAt (fun v : ℝ ↦ (x - a) ^ 2 + (v - b) ^ 2) (2 * (y - b)) y := by
      have h1 : HasDerivAt (fun v : ℝ ↦ v - b) 1 y := (hasDerivAt_id y).sub_const b
      simpa using ((h1.pow 2).const_add ((x - a) ^ 2))
    have hd_log : HasDerivAt
        (fun v : ℝ ↦ (1 / 2 : ℝ) * Real.log ((x - a) ^ 2 + (v - b) ^ 2))
        ((y - b) / ((x - a) ^ 2 + (y - b) ^ 2)) y :=
      ((hd_sq.log (hdenom_pos y).ne').const_mul (1 / 2 : ℝ)).congr_deriv (by ring)
    have hd_atan : HasDerivAt (fun v : ℝ ↦ Real.arctan ((v - b) / (x - a)))
        ((x - a) / ((x - a) ^ 2 + (y - b) ^ 2)) y := by
      have h1 : HasDerivAt (fun v : ℝ ↦ (v - b) / (x - a)) (1 / (x - a)) y :=
        ((hasDerivAt_id y).sub_const b).div_const (x - a)
      refine h1.arctan.congr_deriv ?_
      have hpos : (x - a) ^ 2 + (y - b) ^ 2 ≠ 0 := (hdenom_pos y).ne'
      have hpos2 : 1 + ((y - b) / (x - a)) ^ 2 ≠ 0 := by positivity
      field_simp [hax, hpos, hpos2]
    refine ((hd_log.ofReal_comp).fun_add ((hd_atan.ofReal_comp).const_mul I)).congr_deriv ?_
    have hsub : (x : ℂ) + (y : ℂ) * I - z₀ = ((x - a : ℝ) : ℂ) + ((y - b : ℝ) : ℂ) * I := by
      apply Complex.ext <;> simp [a, b]
    have hne : ((x - a : ℝ) : ℂ) + ((y - b : ℝ) : ℂ) * I ≠ 0 := fun h ↦ by
      have := congrArg Complex.re h; simp at this; exact hax this
    have hdenC : (((x - a) ^ 2 + (y - b) ^ 2 : ℝ) : ℂ) ≠ 0 :=
      ofReal_ne_zero.mpr (hdenom_pos y).ne'
    rw [hsub]
    apply (eq_mul_inv_iff_mul_eq₀ hne).mpr
    push_cast at hdenC ⊢
    field_simp [hdenC]
    linear_combination (((x : ℂ) - (a : ℂ)) * ((y : ℂ) - (b : ℂ))) * Complex.I_sq
  have hcont : Continuous fun y : ℝ ↦ I * ((x : ℂ) + (y : ℂ) * I - z₀)⁻¹ := by
    refine Continuous.mul continuous_const (Continuous.inv₀ (by fun_prop) fun y h ↦ ?_)
    have := congrArg Complex.re h; simp at this; exact hax this
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ ↦ hderiv y)
    (hcont.intervalIntegrable y₁ y₂)

private lemma integral_boundary_rect_inv_sub (z w z₀ : ℂ)
    (hx1 : z.re < z₀.re) (hx2 : z₀.re < w.re) (hy1 : z.im < z₀.im) (hy2 : z₀.im < w.im) :
    (∫ x : ℝ in z.re..w.re, ((x : ℂ) + (z.im : ℂ) * I - z₀)⁻¹) -
      (∫ x : ℝ in z.re..w.re, ((x : ℂ) + (w.im : ℂ) * I - z₀)⁻¹) +
      I • (∫ y : ℝ in z.im..w.im, ((w.re : ℂ) + (y : ℂ) * I - z₀)⁻¹) -
      I • (∫ y : ℝ in z.im..w.im, ((z.re : ℂ) + (y : ℂ) * I - z₀)⁻¹) =
      2 * (π : ℂ) * I := by
  simp only [smul_eq_mul]
  rw [integral_horiz_inv_sub z.re w.re z.im z₀ (ne_of_lt hy1),
    integral_horiz_inv_sub z.re w.re w.im z₀ (ne_of_gt hy2),
    integral_vert_inv_sub w.re z.im w.im z₀ (ne_of_gt hx2),
    integral_vert_inv_sub z.re z.im w.im z₀ (ne_of_lt hx1)]
  set p : ℝ := w.re - z₀.re
  set q : ℝ := z₀.re - z.re
  set r : ℝ := w.im - z₀.im
  set s : ℝ := z₀.im - z.im
  have hp : 0 < p := sub_pos.mpr hx2
  have hq : 0 < q := sub_pos.mpr hx1
  have hr : 0 < r := sub_pos.mpr hy2
  have hs : 0 < s := sub_pos.mpr hy1
  have hz1 : z.re - z₀.re = -q := by dsimp only [q]; ring
  have hz2 : z.im - z₀.im = -s := by dsimp only [s]; ring
  rw [hz1, hz2]
  have e1 : Real.arctan (p / -s) = -Real.arctan (p / s) := by
    rw [div_neg, Real.arctan_neg]
  have e2 : Real.arctan (-q / -s) = Real.arctan (q / s) := by rw [neg_div_neg_eq]
  have e3 : Real.arctan (-q / r) = -Real.arctan (q / r) := by
    rw [neg_div, Real.arctan_neg]
  have e4 : Real.arctan (-s / p) = -Real.arctan (s / p) := by
    rw [neg_div, Real.arctan_neg]
  have e5 : Real.arctan (r / -q) = -Real.arctan (r / q) := by
    rw [div_neg, Real.arctan_neg]
  have e6 : Real.arctan (-s / -q) = Real.arctan (s / q) := by rw [neg_div_neg_eq]
  rw [e1, e2, e3, e4, e5, e6]
  have hpair : ∀ a b : ℝ, 0 < a → 0 < b → Real.arctan (a / b) + Real.arctan (b / a) = π / 2 := by
    intro a b ha hb
    have := Real.arctan_inv_of_pos (div_pos ha hb)
    rw [inv_div] at this
    linarith
  have hps := hpair p s hp hs
  have hqs := hpair q s hq hs
  have hpr := hpair p r hp hr
  have hqr := hpair q r hq hr
  have hsum : Real.arctan (p / s) + Real.arctan (q / s) + Real.arctan (p / r) +
      Real.arctan (q / r) + Real.arctan (r / p) + Real.arctan (s / p) +
      Real.arctan (r / q) + Real.arctan (s / q) = 2 * π := by linarith
  have hsumC : ((Real.arctan (p / s) : ℂ) + (Real.arctan (q / s) : ℂ) +
      (Real.arctan (p / r) : ℂ) + (Real.arctan (q / r) : ℂ) +
      (Real.arctan (r / p) : ℂ) + (Real.arctan (s / p) : ℂ) +
      (Real.arctan (r / q) : ℂ) + (Real.arctan (s / q) : ℂ)) = 2 * (π : ℂ) := by
    exact_mod_cast hsum
  simp only [Complex.ofReal_neg]
  linear_combination I * hsumC

private lemma ofReal_inv_cpow_neg {Y : ℝ} (hY : 0 < Y) (w : ℂ) :
    ((Y⁻¹ : ℝ) : ℂ) ^ (-w) = (Y : ℂ) ^ w := by
  have hY0 : (Y : ℂ) ≠ 0 := ofReal_ne_zero.mpr hY.ne'
  have hYi0 : ((Y⁻¹ : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr (inv_pos.mpr hY).ne'
  rw [Complex.cpow_def_of_ne_zero hYi0, Complex.cpow_def_of_ne_zero hY0,
    ← Complex.ofReal_log (inv_pos.mpr hY).le, ← Complex.ofReal_log hY.le, Real.log_inv]
  push_cast; ring_nf

private lemma mellin_mollifier_contour_shift {X₀ : ℕ} {Y η : ℝ} (hY : 0 < Y) (hη : 0 < η)
    {ρ : ℂ} (hζρ : riemannZeta ρ = 0) (hρ_lo : 1 / 2 + η ≤ ρ.re) :
    let G : ℂ → ℂ := fun w ↦
      (Y : ℂ) ^ w * Complex.Gamma w * riemannZeta (w + ρ) * mollifierDirichlet X₀ (w + ρ)
    Integrable (fun v : ℝ ↦ G (((1 / 2 - ρ.re : ℝ) : ℂ) + (v : ℂ) * I)) ∧
    HasSum (fun n : ℕ ↦ mollifierConv X₀ n * (n : ℂ) ^ (-ρ) * (Real.exp (-(n : ℝ) / Y) : ℂ))
      ((Y : ℂ) ^ (1 - ρ) * Complex.Gamma (1 - ρ) * mollifierDirichlet X₀ 1 +
        ((2 * π : ℝ) : ℂ)⁻¹ * ∫ v : ℝ, G (((1 / 2 - ρ.re : ℝ) : ℂ) + (v : ℂ) * I)) := by
  intro G
  have hρ_lt1 : ρ.re < 1 := by
    by_contra h; push Not at h; exact riemannZeta_ne_zero_of_one_le_re h hζρ
  have hρ1 : ρ ≠ 1 := fun h ↦ by rw [h, one_re] at hρ_lt1; linarith
  set u₀ : ℝ := 1 / 2 - ρ.re
  have hu₀_lo : (-1 / 2 : ℝ) < u₀ := by dsimp only [u₀]; linarith
  have hu₀_hi : u₀ ≤ -η := by dsimp only [u₀]; linarith
  have hY0 : (Y : ℂ) ≠ 0 := ofReal_ne_zero.mpr hY.ne'
  -- Step 1: Smoothed Dirichlet series on Re w = 2.
  set f : ℕ → ℂ := fun n ↦ mollifierConv X₀ n * (n : ℂ) ^ (-ρ)
  have hterm_eq : ∀ (w : ℂ) (n : ℕ),
      LSeries.term f w n = LSeries.term (mollifierConv X₀) (w + ρ) n := by
    intro w n
    rcases eq_or_ne n 0 with rfl | hn
    · simp [LSeries.term]
    · have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
      simp only [LSeries.term, hn, ↓reduceIte, f, Complex.cpow_add _ _ hn0, Complex.cpow_neg]
      field_simp [Complex.cpow_ne_zero_iff.mpr (Or.inl hn0)]
  have hL_sum : LSeriesSummable f (2 : ℂ) := by
    have h := (LSeries_mollifierConv_eq (X₀ := X₀) (s := (2 : ℂ) + ρ) (by simp; linarith)).1
    exact h.congr (fun n ↦ (hterm_eq 2 n).symm)
  have hhasSum := hasSum_mellinInv_Gamma_mul_LSeries_two (f := f)
    (by simp [f, mollifierConv_zero]) hL_sum (inv_pos.mpr hY)
  have hmel_eq :
      (((2 * π : ℝ) : ℂ)⁻¹ *
        ∫ t : ℝ, ((Y⁻¹ : ℝ) : ℂ) ^ (-((2 : ℂ) + (t : ℂ) * I)) *
          (Complex.Gamma ((2 : ℂ) + (t : ℂ) * I) * LSeries f ((2 : ℂ) + (t : ℂ) * I))) =
      ((2 * π : ℝ) : ℂ)⁻¹ * ∫ v : ℝ, G ((2 : ℂ) + (v : ℂ) * I) := by
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun v ↦ ?_)
    have hw_re : (1 : ℝ) < ((2 : ℂ) + (v : ℂ) * I + ρ).re := by simp; linarith
    have hLw : LSeries f ((2 : ℂ) + (v : ℂ) * I) =
        riemannZeta ((2 : ℂ) + (v : ℂ) * I + ρ) *
          mollifierDirichlet X₀ ((2 : ℂ) + (v : ℂ) * I + ρ) := by
      have heq : LSeries f ((2 : ℂ) + (v : ℂ) * I) =
          LSeries (mollifierConv X₀) ((2 : ℂ) + (v : ℂ) * I + ρ) :=
        tsum_congr (hterm_eq ((2 : ℂ) + (v : ℂ) * I))
      rw [heq, (LSeries_mollifierConv_eq X₀ hw_re).2]
    have hpow := ofReal_inv_cpow_neg hY ((2 : ℂ) + (v : ℂ) * I)
    dsimp only [G]
    rw [hpow, hLw]; ring
  -- Step 2: Uniform Gamma decay and zeta growth on the strip.
  set c₀ : ℝ := min η 1
  have hc₀ : 0 < c₀ := lt_min hη one_pos
  obtain ⟨CΓ, hCΓ, hΓ⟩ := exists_norm_Gamma_strip_le hc₀
  obtain ⟨Cζ, hCζ, hζ_half⟩ := exists_norm_riemannZeta_half_linear
  have hpow_diff : Differentiable ℂ (fun z : ℂ ↦ (Y : ℂ) ^ z) :=
    Differentiable.const_cpow differentiable_id (Or.inl hY0)
  have hM_diff : Differentiable ℂ (fun z : ℂ ↦ mollifierDirichlet X₀ (z + ρ)) := by
    refine Differentiable.fun_sum fun m hm ↦ ?_
    rw [Finset.mem_Icc] at hm
    exact (Differentiable.const_cpow (differentiable_id.add_const ρ).neg
      (Or.inl (Nat.cast_ne_zero.mpr (by omega)))).const_mul _
  have hG_cont_line : ∀ u : ℝ, (-1 / 2 : ℝ) < u → u ≠ 0 → u ≠ 1 - ρ.re →
      Continuous fun v : ℝ ↦ G ((u : ℂ) + (v : ℂ) * I) := by
    intro u hu0 hu_nz hu1
    refine continuous_iff_continuousAt.mpr fun v ↦ ?_
    set w : ℂ := (u : ℂ) + (v : ℂ) * I
    have hGm : ∀ m : ℕ, w ≠ -(m : ℂ) := fun m h ↦ by
      have hre : u = -(m : ℝ) := by simpa [w] using congrArg Complex.re h
      rcases m with _ | m
      · rw [Nat.cast_zero, neg_zero] at hre; exact hu_nz hre
      · have hpos : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
        linarith
    have hw_ne1 : w + ρ ≠ 1 := fun h ↦ hu1 (by
      have := congrArg Complex.re h; simp [w] at this; linarith)
    have hG_d : DifferentiableAt ℂ G w :=
      (((hpow_diff w).mul (Complex.differentiableAt_Gamma w hGm)).mul
        ((differentiableAt_riemannZeta hw_ne1).comp w (differentiableAt_id.add_const ρ))).mul
        (hM_diff w)
    exact hG_d.continuousAt.comp (f := fun v : ℝ ↦ (u : ℂ) + (v : ℂ) * I)
      (by fun_prop : Continuous fun v : ℝ ↦ (u : ℂ) + (v : ℂ) * I).continuousAt
  have hInt_right : Integrable fun v : ℝ ↦ G ((2 : ℂ) + (v : ℂ) * I) := by
    have hcont : Continuous fun v : ℝ ↦ G ((2 : ℂ) + (v : ℂ) * I) := by
      simpa using hG_cont_line 2 (by norm_num) (by norm_num) (by linarith)
    refine ((integrable_exp_neg_abs_mul (by norm_num : (0 : ℝ) < 153 / 100)).const_mul
      (Y ^ (2 : ℝ) * CΓ * 2 * (2 * Real.sqrt (X₀ : ℝ)))).mono'
      hcont.aestronglyMeasurable (Eventually.of_forall fun v ↦ ?_)
    set w : ℂ := (2 : ℂ) + (v : ℂ) * I
    have hnorm_w : c₀ ≤ ‖w‖ := by
      have := Complex.abs_re_le_norm w; simp [w] at this
      exact (min_le_right η 1).trans (by linarith)
    have hG_bd : ‖Complex.Gamma w‖ ≤ CΓ * Real.exp (-(153 / 100 : ℝ) * |v|) := by
      simpa [w] using hΓ w (by simp [w]; norm_num) (by simp [w]) hnorm_w
    have hζ_bd : ‖riemannZeta (w + ρ)‖ ≤ 2 :=
      norm_riemannZeta_le_two_of_two_le_re (by simp [w]; linarith)
    have hM_bd : ‖mollifierDirichlet X₀ (w + ρ)‖ ≤ 2 * Real.sqrt (X₀ : ℝ) :=
      norm_mollifierDirichlet_le_two_sqrt (by simp [w]; linarith)
    have hpow_bd : ‖(Y : ℂ) ^ w‖ = Y ^ (2 : ℝ) := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hY]; simp [w]
    dsimp only [G]
    rw [norm_mul, norm_mul, norm_mul, hpow_bd]
    calc Y ^ (2 : ℝ) * ‖Complex.Gamma w‖ * ‖riemannZeta (w + ρ)‖ * ‖mollifierDirichlet X₀ (w + ρ)‖
        ≤ Y ^ (2 : ℝ) * (CΓ * Real.exp (-(153 / 100 : ℝ) * |v|)) * 2 *
            (2 * Real.sqrt (X₀ : ℝ)) := by gcongr
      _ = Y ^ (2 : ℝ) * CΓ * 2 * (2 * Real.sqrt (X₀ : ℝ)) *
            Real.exp (-(153 / 100 : ℝ) * |v|) := by ring
  have hlin_exp : ∀ y : ℝ, 0 ≤ y → (1 + y) * Real.exp (-(1 / 2 : ℝ) * y) ≤ 2 := by
    intro y hy
    have h1 : 1 + y / 2 ≤ Real.exp (y / 2) := by linarith [Real.add_one_le_exp (y / 2)]
    rw [show -(1 / 2 : ℝ) * y = -(y / 2) by ring, Real.exp_neg, ← div_eq_mul_inv,
      div_le_iff₀ (Real.exp_pos _)]
    linarith
  have hInt_left : Integrable fun v : ℝ ↦ G ((u₀ : ℂ) + (v : ℂ) * I) := by
    have hcont := hG_cont_line u₀ hu₀_lo (by linarith) (by dsimp only [u₀]; linarith)
    refine ((integrable_exp_neg_abs_mul (by norm_num : (0 : ℝ) < 103 / 100)).const_mul
      (Y ^ u₀ * CΓ * Cζ * (1 + |ρ.im|) * 2 * (2 * Real.sqrt (X₀ : ℝ)))).mono'
      hcont.aestronglyMeasurable (Eventually.of_forall fun v ↦ ?_)
    set w : ℂ := (u₀ : ℂ) + (v : ℂ) * I
    have hnorm_w : c₀ ≤ ‖w‖ := by
      have := Complex.abs_re_le_norm w
      have hre : w.re = u₀ := by simp [w]
      rw [hre, abs_of_neg (by linarith)] at this
      exact (min_le_left η 1).trans (by linarith)
    have hG_bd : ‖Complex.Gamma w‖ ≤ CΓ * Real.exp (-(153 / 100 : ℝ) * |v|) := by
      simpa [w] using hΓ w (by simp [w]; linarith) (by simp [w]; linarith) hnorm_w
    have hwρ_eq : w + ρ = ((1 / 2 : ℝ) : ℂ) + ((ρ.im + v : ℝ) : ℂ) * I := by
      apply Complex.ext
      · simp [w, u₀]
      · simp [w]; ring
    have hζ_bd : ‖riemannZeta (w + ρ)‖ ≤ Cζ * (1 + |ρ.im|) * (1 + |v|) := by
      rw [hwρ_eq]
      have h1 := hζ_half (ρ.im + v)
      have htri : 1 + |ρ.im + v| ≤ (1 + |ρ.im|) * (1 + |v|) := by
        have := abs_add_le ρ.im v; nlinarith [abs_nonneg ρ.im, abs_nonneg v]
      calc ‖riemannZeta ((1 / 2 : ℝ) + ((ρ.im + v : ℝ) : ℂ) * I)‖
          ≤ Cζ * (1 + |ρ.im + v|) := h1
        _ ≤ Cζ * ((1 + |ρ.im|) * (1 + |v|)) := mul_le_mul_of_nonneg_left htri hCζ.le
        _ = Cζ * (1 + |ρ.im|) * (1 + |v|) := by ring
    have hM_bd : ‖mollifierDirichlet X₀ (w + ρ)‖ ≤ 2 * Real.sqrt (X₀ : ℝ) :=
      norm_mollifierDirichlet_le_two_sqrt (by rw [hwρ_eq]; simp)
    have hpow_bd : ‖(Y : ℂ) ^ w‖ = Y ^ u₀ := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hY]; simp [w]
    have hexp_split : Real.exp (-(153 / 100 : ℝ) * |v|) =
        Real.exp (-(1 / 2 : ℝ) * |v|) * Real.exp (-(103 / 100 : ℝ) * |v|) := by
      rw [← Real.exp_add]; congr 1; ring
    dsimp only [G]
    rw [norm_mul, norm_mul, norm_mul, hpow_bd]
    calc Y ^ u₀ * ‖Complex.Gamma w‖ * ‖riemannZeta (w + ρ)‖ * ‖mollifierDirichlet X₀ (w + ρ)‖
        ≤ Y ^ u₀ * (CΓ * Real.exp (-(153 / 100 : ℝ) * |v|)) *
            (Cζ * (1 + |ρ.im|) * (1 + |v|)) * (2 * Real.sqrt (X₀ : ℝ)) := by gcongr
      _ = Y ^ u₀ * CΓ * Cζ * (1 + |ρ.im|) * ((1 + |v|) * Real.exp (-(1 / 2 : ℝ) * |v|)) *
            (2 * Real.sqrt (X₀ : ℝ)) * Real.exp (-(103 / 100 : ℝ) * |v|) := by
          rw [hexp_split]; ring
      _ ≤ Y ^ u₀ * CΓ * Cζ * (1 + |ρ.im|) * 2 * (2 * Real.sqrt (X₀ : ℝ)) *
            Real.exp (-(103 / 100 : ℝ) * |v|) := by
          gcongr; exact hlin_exp |v| (abs_nonneg _)
  -- Step 3: Rectangle contour shift via pole subtraction and Cauchy-Goursat.
  set res : ℂ := (Y : ℂ) ^ (1 - ρ) * Complex.Gamma (1 - ρ) * mollifierDirichlet X₀ 1
  set F : ℂ → ℂ := fun w ↦ (Y : ℂ) ^ w * Complex.Gamma w * mollifierDirichlet X₀ (w + ρ)
  have hF_res : F (1 - ρ) = res := by simp [F, res]
  have hF_diff_1ρ : DifferentiableAt ℂ F (1 - ρ) := by
    have hGm : ∀ m : ℕ, (1 - ρ) ≠ -(m : ℂ) := fun m h ↦ by
      have hre := congrArg Complex.re h
      simp at hre
      linarith [Nat.cast_nonneg (α := ℝ) m]
    exact ((hpow_diff (1 - ρ)).mul (Complex.differentiableAt_Gamma _ hGm)).mul (hM_diff (1 - ρ))
  have hζ_diff_0 : DifferentiableAt ℂ (fun z : ℂ ↦ riemannZeta (z + ρ)) 0 :=
    (differentiableAt_riemannZeta (by simpa using hρ1)).comp 0 (differentiableAt_id.add_const ρ)
  set H : ℂ → ℂ := fun w ↦
    if w = 0 then
      (Y : ℂ) ^ (0 : ℂ) * Complex.Gamma 1 * deriv (fun z : ℂ ↦ riemannZeta (z + ρ)) 0 *
        mollifierDirichlet X₀ ρ - res * (0 - (1 - ρ))⁻¹
    else if w = 1 - ρ then
      F (1 - ρ) * riemannZeta₀ 1 + deriv F (1 - ρ)
    else
      G w - res * (w - (1 - ρ))⁻¹
  have h0_ne_1ρ : (0 : ℂ) ≠ 1 - ρ := fun h ↦ hρ1 (by linear_combination h)
  have hH_cont_0 : ContinuousAt H 0 := by
    set H0 : ℂ → ℂ := fun w ↦
      (Y : ℂ) ^ w * Complex.Gamma (w + 1) * dslope (fun z : ℂ ↦ riemannZeta (z + ρ)) 0 w *
        mollifierDirichlet X₀ (w + ρ) - res * (w - (1 - ρ))⁻¹
    have hH0_cont : ContinuousAt H0 0 := by
      have hG1 : ContinuousAt (fun w : ℂ ↦ Complex.Gamma (w + 1)) 0 := by
        refine (Complex.differentiableAt_Gamma ((0 : ℂ) + 1) fun m hm ↦ ?_).continuousAt.comp
          (f := fun w : ℂ ↦ w + 1) (continuous_id.add continuous_const).continuousAt
        have := congrArg Complex.re hm; simp at this
        linarith [Nat.cast_nonneg (α := ℝ) m]
      have hdsl : ContinuousAt (dslope (fun z : ℂ ↦ riemannZeta (z + ρ)) 0) 0 :=
        continuousAt_dslope_same.mpr hζ_diff_0
      have hinv : ContinuousAt (fun w : ℂ ↦ res * (w - (1 - ρ))⁻¹) 0 :=
        continuousAt_const.mul
          ((continuousAt_id.sub continuousAt_const).inv₀ (sub_ne_zero.mpr h0_ne_1ρ))
      exact ((((hpow_diff.continuous.continuousAt).mul hG1).mul hdsl).mul
        hM_diff.continuous.continuousAt).sub hinv
    have hev : H =ᶠ[𝓝 0] H0 := by
      filter_upwards [(isOpen_ne (x := (1 - ρ))).mem_nhds h0_ne_1ρ] with w hw1
      dsimp only [H, H0]
      by_cases hw0 : w = 0
      · subst hw0; simp [dslope_same]
      · simp only [hw0, hw1, ↓reduceIte, dslope_of_ne _ hw0, slope_def_field, zero_add, hζρ,
          sub_zero, G]
        rw [Complex.Gamma_add_one w hw0]
        field_simp [hw0]
    exact hH0_cont.congr hev.symm
  have hH_cont_1ρ : ContinuousAt H (1 - ρ) := by
    set H1 : ℂ → ℂ := fun w ↦ F w * riemannZeta₀ (w + ρ) + dslope F (1 - ρ) w
    have hH1_cont : ContinuousAt H1 (1 - ρ) := by
      have hz0_cont : ContinuousAt (fun w : ℂ ↦ riemannZeta₀ (w + ρ)) (1 - ρ) :=
        differentiable_riemannZeta₀.continuous.continuousAt.comp
          (continuous_id.add continuous_const).continuousAt
      have hdsl : ContinuousAt (dslope F (1 - ρ)) (1 - ρ) :=
        continuousAt_dslope_same.mpr hF_diff_1ρ
      exact (hF_diff_1ρ.continuousAt.mul hz0_cont).add hdsl
    have hev : H =ᶠ[𝓝 (1 - ρ)] H1 := by
      filter_upwards [(isOpen_ne (x := (0 : ℂ))).mem_nhds h0_ne_1ρ.symm] with w hw0
      dsimp only [H, H1]
      by_cases hw1 : w = 1 - ρ
      · subst hw1; simp [hw0, dslope_same, sub_add_cancel]
      · have hne1 : w + ρ ≠ 1 := fun h ↦ hw1 (by linear_combination h)
        have hsub : w + ρ - 1 = w - (1 - ρ) := by ring
        simp only [hw0, hw1, ↓reduceIte, dslope_of_ne _ hw1, slope_def_field, G, F, hF_res]
        rw [riemannZeta_eq_inv_sub_add hne1, hsub]
        have hsub0 : w - (1 - ρ) ≠ 0 := sub_ne_zero.mpr hw1
        field_simp [hsub0]; ring
    exact hH1_cont.congr hev.symm
  have hH_diff_off : ∀ w : ℂ, (-1 / 2 : ℝ) < w.re → w ≠ 0 → w ≠ 1 - ρ → DifferentiableAt ℂ H w := by
    intro w hre hw0 hw1
    have hGm : ∀ m : ℕ, w ≠ -(m : ℂ) := fun m h ↦ by
      have hm := congrArg Complex.re h; simp at hm
      rcases m with _ | m
      · exact hw0 (by simpa using h)
      · have hpos : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
        linarith
    have hw_ne1 : w + ρ ≠ 1 := fun h ↦ hw1 (by linear_combination h)
    have hdiff_raw : DifferentiableAt ℂ (fun z : ℂ ↦ G z - res * (z - (1 - ρ))⁻¹) w :=
      ((((hpow_diff w).mul (Complex.differentiableAt_Gamma w hGm)).mul
        ((differentiableAt_riemannZeta hw_ne1).comp w (differentiableAt_id.add_const ρ))).mul
        (hM_diff w)).sub
        (((differentiableAt_id.sub_const (1 - ρ)).inv (sub_ne_zero.mpr hw1)).const_mul res)
    have hev : H =ᶠ[𝓝 w] fun z : ℂ ↦ G z - res * (z - (1 - ρ))⁻¹ := by
      have hopen : IsOpen ({(0 : ℂ), 1 - ρ}ᶜ) := (Set.toFinite _).isClosed.isOpen_compl
      filter_upwards [hopen.mem_nhds (by simp [hw0, hw1])] with z hz
      simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hz
      simp [H, hz.1, hz.2]
    exact hdiff_raw.congr_of_eventuallyEq hev
  have hrect_eq : ∀ R : ℝ, |ρ.im| + 2 ≤ R →
      ((2 * π : ℝ) : ℂ)⁻¹ * (∫ v in (-R)..R, G ((2 : ℂ) + (v : ℂ) * I)) -
      ((2 * π : ℝ) : ℂ)⁻¹ * (∫ v in (-R)..R, G ((u₀ : ℂ) + (v : ℂ) * I)) +
      (2 * (π : ℂ) * I)⁻¹ *
        ((∫ u in u₀..2, G ((u : ℂ) + ((-R : ℝ) : ℂ) * I)) -
          (∫ u in u₀..2, G ((u : ℂ) + (R : ℂ) * I))) = res := by
    intro R hR
    have hR_pos : 0 < R := by linarith [abs_nonneg ρ.im]
    set z_bl : ℂ := (u₀ : ℂ) + ((-R : ℝ) : ℂ) * I
    set w_tr : ℂ := (2 : ℂ) + (R : ℂ) * I
    have hz_re : z_bl.re = u₀ := by simp [z_bl]
    have hw_re : w_tr.re = 2 := by simp [w_tr]
    have hz_im : z_bl.im = -R := by simp [z_bl]
    have hw_im : w_tr.im = R := by simp [w_tr]
    have hH_cont_rect : ContinuousOn H (Set.uIcc z_bl.re w_tr.re ×ℂ Set.uIcc z_bl.im w_tr.im) := by
      intro w hw
      rw [Complex.mem_reProdIm, hz_re, hw_re, Set.uIcc_of_le (by linarith)] at hw
      by_cases hw0 : w = 0
      · subst hw0; exact hH_cont_0.continuousWithinAt
      · by_cases hw1 : w = 1 - ρ
        · subst hw1; exact hH_cont_1ρ.continuousWithinAt
        · exact (hH_diff_off w (by linarith [hw.1.1]) hw0 hw1).continuousAt.continuousWithinAt
    have hcauchy := Complex.integral_boundary_rect_eq_zero_of_differentiable_on_off_countable
      H z_bl w_tr {(0 : ℂ), 1 - ρ} (Set.toFinite _).countable hH_cont_rect fun w hw ↦ by
        have hre : (-1 / 2 : ℝ) < w.re := by
          have hmem := hw.1.1
          rw [hz_re, hw_re, min_eq_left (by linarith)] at hmem
          linarith [hmem.1]
        have hnot : w ≠ 0 ∧ w ≠ 1 - ρ := by
          have h2 := hw.2
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at h2
          exact h2
        exact hH_diff_off w hre hnot.1 hnot.2
    have hH_eq_bot : ∀ x : ℝ, H ((x : ℂ) + (z_bl.im : ℂ) * I) =
        G ((x : ℂ) + (z_bl.im : ℂ) * I) - res * (((x : ℂ) + (z_bl.im : ℂ) * I) - (1 - ρ))⁻¹ := by
      intro x
      have h1 : (x : ℂ) + (z_bl.im : ℂ) * I ≠ 0 := fun h ↦ by
        have := congrArg Complex.im h; simp [hz_im] at this; linarith
      have h2 : (x : ℂ) + (z_bl.im : ℂ) * I ≠ 1 - ρ := fun h ↦ by
        have := congrArg Complex.im h; simp [hz_im] at this
        have := abs_lt.mp (by linarith : |ρ.im| < R); linarith
      simp [H, h1, h2]
    have hH_eq_top : ∀ x : ℝ, H ((x : ℂ) + (w_tr.im : ℂ) * I) =
        G ((x : ℂ) + (w_tr.im : ℂ) * I) - res * (((x : ℂ) + (w_tr.im : ℂ) * I) - (1 - ρ))⁻¹ := by
      intro x
      have h1 : (x : ℂ) + (w_tr.im : ℂ) * I ≠ 0 := fun h ↦ by
        have := congrArg Complex.im h; simp [hw_im] at this; linarith
      have h2 : (x : ℂ) + (w_tr.im : ℂ) * I ≠ 1 - ρ := fun h ↦ by
        have := congrArg Complex.im h; simp [hw_im] at this
        have := abs_lt.mp (by linarith : |ρ.im| < R); linarith
      simp [H, h1, h2]
    have hH_eq_right : ∀ y : ℝ, H ((w_tr.re : ℂ) + (y : ℂ) * I) =
        G ((w_tr.re : ℂ) + (y : ℂ) * I) - res * (((w_tr.re : ℂ) + (y : ℂ) * I) - (1 - ρ))⁻¹ := by
      intro y
      have h1 : (w_tr.re : ℂ) + (y : ℂ) * I ≠ 0 := fun h ↦ by
        have := congrArg Complex.re h; simp [hw_re] at this
      have h2 : (w_tr.re : ℂ) + (y : ℂ) * I ≠ 1 - ρ := fun h ↦ by
        have := congrArg Complex.re h; simp [hw_re] at this; linarith
      simp [H, h1, h2]
    have hH_eq_left : ∀ y : ℝ, H ((z_bl.re : ℂ) + (y : ℂ) * I) =
        G ((z_bl.re : ℂ) + (y : ℂ) * I) - res * (((z_bl.re : ℂ) + (y : ℂ) * I) - (1 - ρ))⁻¹ := by
      intro y
      have h1 : (z_bl.re : ℂ) + (y : ℂ) * I ≠ 0 := fun h ↦ by
        have := congrArg Complex.re h; simp [hz_re] at this; linarith
      have h2 : (z_bl.re : ℂ) + (y : ℂ) * I ≠ 1 - ρ := fun h ↦ by
        have := congrArg Complex.re h; simp [hz_re, u₀] at this
      simp [H, h1, h2]
    have hcont_G_horiz : ∀ y : ℝ, y ≠ 0 → y ≠ -ρ.im →
        ContinuousOn (fun x : ℝ ↦ G ((x : ℂ) + (y : ℂ) * I)) (Set.uIcc z_bl.re w_tr.re) := by
      intro y hy0 hyρ x hx
      rw [hz_re, hw_re, Set.uIcc_of_le (by linarith)] at hx
      set w : ℂ := (x : ℂ) + (y : ℂ) * I
      have hw0 : w ≠ 0 := fun h ↦ hy0 (by simpa [w] using congrArg Complex.im h)
      have hw1 : w + ρ ≠ 1 := fun h ↦ hyρ (by
        have := congrArg Complex.im h; simp [w] at this; linarith)
      have hGm : ∀ m : ℕ, w ≠ -(m : ℂ) := fun m h ↦ by
        have := congrArg Complex.im h; simp [w] at this; exact hy0 this
      have hGd : DifferentiableAt ℂ G w :=
        (((hpow_diff w).mul (Complex.differentiableAt_Gamma w hGm)).mul
          ((differentiableAt_riemannZeta hw1).comp w (differentiableAt_id.add_const ρ))).mul
          (hM_diff w)
      exact (hGd.continuousAt.comp (f := fun x : ℝ ↦ (x : ℂ) + (y : ℂ) * I)
        (by fun_prop : Continuous fun x : ℝ ↦ (x : ℂ) + (y : ℂ) * I).continuousAt).continuousWithinAt
    have hcont_inv_horiz : ∀ y : ℝ, y ≠ -ρ.im →
        Continuous (fun x : ℝ ↦ res * ((x : ℂ) + (y : ℂ) * I - (1 - ρ))⁻¹) := by
      intro y hyρ
      refine Continuous.mul continuous_const (Continuous.inv₀ (by fun_prop) fun x h ↦ ?_)
      have := congrArg Complex.im h; simp at this; exact hyρ (by linarith)
    have hcont_inv_vert : ∀ x : ℝ, x ≠ 1 - ρ.re →
        Continuous (fun y : ℝ ↦ res * ((x : ℂ) + (y : ℂ) * I - (1 - ρ))⁻¹) := by
      intro x hxρ
      refine Continuous.mul continuous_const (Continuous.inv₀ (by fun_prop) fun y h ↦ ?_)
      have := congrArg Complex.re h; simp at this; exact hxρ (by linarith)
    have hρim_lt : |ρ.im| < R := by linarith
    have hρim_bounds := abs_lt.mp hρim_lt
    have hi_bot : IntervalIntegrable (fun x : ℝ ↦ G ((x : ℂ) + (z_bl.im : ℂ) * I)) volume z_bl.re w_tr.re :=
      (hcont_G_horiz z_bl.im (by rw [hz_im]; linarith) (by rw [hz_im]; linarith)).intervalIntegrable
    have hi_top : IntervalIntegrable (fun x : ℝ ↦ G ((x : ℂ) + (w_tr.im : ℂ) * I)) volume z_bl.re w_tr.re :=
      (hcont_G_horiz w_tr.im (by rw [hw_im]; linarith) (by rw [hw_im]; linarith)).intervalIntegrable
    have hcont_right : Continuous fun y : ℝ ↦ G ((w_tr.re : ℂ) + (y : ℂ) * I) := by
      simpa [hw_re] using hG_cont_line 2 (by norm_num) (by norm_num) (by linarith)
    have hi_right : IntervalIntegrable (fun y : ℝ ↦ G ((w_tr.re : ℂ) + (y : ℂ) * I)) volume z_bl.im w_tr.im :=
      hcont_right.intervalIntegrable _ _
    have hcont_left : Continuous fun y : ℝ ↦ G ((z_bl.re : ℂ) + (y : ℂ) * I) := by
      simpa [hz_re] using hG_cont_line u₀ hu₀_lo (by linarith) (by dsimp only [u₀]; linarith)
    have hi_left : IntervalIntegrable (fun y : ℝ ↦ G ((z_bl.re : ℂ) + (y : ℂ) * I)) volume z_bl.im w_tr.im :=
      hcont_left.intervalIntegrable _ _
    have hp_bot : IntervalIntegrable (fun x : ℝ ↦ res * ((x : ℂ) + (z_bl.im : ℂ) * I - (1 - ρ))⁻¹) volume z_bl.re w_tr.re :=
      (hcont_inv_horiz z_bl.im (by rw [hz_im]; linarith)).intervalIntegrable _ _
    have hp_top : IntervalIntegrable (fun x : ℝ ↦ res * ((x : ℂ) + (w_tr.im : ℂ) * I - (1 - ρ))⁻¹) volume z_bl.re w_tr.re :=
      (hcont_inv_horiz w_tr.im (by rw [hw_im]; linarith)).intervalIntegrable _ _
    have hp_right : IntervalIntegrable (fun y : ℝ ↦ res * ((w_tr.re : ℂ) + (y : ℂ) * I - (1 - ρ))⁻¹) volume z_bl.im w_tr.im :=
      (hcont_inv_vert w_tr.re (by rw [hw_re]; linarith)).intervalIntegrable _ _
    have hp_left : IntervalIntegrable (fun y : ℝ ↦ res * ((z_bl.re : ℂ) + (y : ℂ) * I - (1 - ρ))⁻¹) volume z_bl.im w_tr.im :=
      (hcont_inv_vert z_bl.re (by rw [hz_re]; dsimp only [u₀]; linarith)).intervalIntegrable _ _
    simp_rw [hH_eq_bot, hH_eq_top, hH_eq_right, hH_eq_left] at hcauchy
    rw [intervalIntegral.integral_sub hi_bot hp_bot, intervalIntegral.integral_sub hi_top hp_top,
      intervalIntegral.integral_sub hi_right hp_right, intervalIntegral.integral_sub hi_left hp_left,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hcauchy
    have hpole := integral_boundary_rect_inv_sub z_bl w_tr (1 - ρ)
      (by simp [hz_re, u₀]; linarith) (by simp [hw_re]; linarith)
      (by simp [hz_im]; linarith) (by simp [hw_im]; linarith)
    simp only [smul_eq_mul] at hcauchy hpole
    have hrect_G :
        (∫ x : ℝ in z_bl.re..w_tr.re, G ((x : ℂ) + (z_bl.im : ℂ) * I)) -
        (∫ x : ℝ in z_bl.re..w_tr.re, G ((x : ℂ) + (w_tr.im : ℂ) * I)) +
        I * (∫ y : ℝ in z_bl.im..w_tr.im, G ((w_tr.re : ℂ) + (y : ℂ) * I)) -
        I * (∫ y : ℝ in z_bl.im..w_tr.im, G ((z_bl.re : ℂ) + (y : ℂ) * I)) =
        2 * (π : ℂ) * I * res := by
      linear_combination hcauchy + res * hpole
    rw [hz_re, hw_re, hz_im, hw_im] at hrect_G
    have hI_right : (∫ y : ℝ in (-R)..R, G (((2 : ℝ) : ℂ) + (y : ℂ) * I)) =
        ∫ v : ℝ in (-R)..R, G ((2 : ℂ) + (v : ℂ) * I) := by simp only [ofReal_ofNat]
    rw [hI_right] at hrect_G
    have hpiC : (π : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
    set I_r : ℂ := ∫ v : ℝ in (-R)..R, G ((2 : ℂ) + (v : ℂ) * I)
    set I_l : ℂ := ∫ v : ℝ in (-R)..R, G ((u₀ : ℂ) + (v : ℂ) * I)
    set I_b : ℂ := ∫ u : ℝ in u₀..2, G ((u : ℂ) + ((-R : ℝ) : ℂ) * I)
    set I_t : ℂ := ∫ u : ℝ in u₀..2, G ((u : ℂ) + (R : ℂ) * I)
    simp only [ofReal_mul, ofReal_ofNat]
    field_simp [hpiC, Complex.I_ne_zero]
    linear_combination hrect_G
  -- Step 4: Horizontal segments vanish as R -> infinity.
  have hhor_zero : ∀ sgn : ℝ, |sgn| = 1 →
      Tendsto (fun R : ℝ ↦ ∫ u in u₀..2, G ((u : ℂ) + ((sgn * R : ℝ) : ℂ) * I)) atTop (𝓝 0) := by
    intro sgn hsgn
    set C_hor : ℝ := (2 - u₀) * max (Y ^ u₀) (Y ^ (2 : ℝ)) * CΓ * 36 * (2 * Real.sqrt (X₀ : ℝ))
    have hbd : ∀ᶠ R : ℝ in atTop,
        ‖∫ u in u₀..2, G ((u : ℂ) + ((sgn * R : ℝ) : ℂ) * I)‖ ≤
          C_hor * Real.exp (-(103 / 100 : ℝ) * R) := by
      filter_upwards [Filter.eventually_ge_atTop (2 * |ρ.im| + 4)] with R hR
      have hR_pos : 0 < R := by linarith [abs_nonneg ρ.im]
      refine (intervalIntegral.norm_integral_le_of_norm_le_const (C :=
        max (Y ^ u₀) (Y ^ (2 : ℝ)) * CΓ * 36 * (2 * Real.sqrt (X₀ : ℝ)) *
          Real.exp (-(103 / 100 : ℝ) * R)) (fun u hu ↦ ?_)).trans ?_
      · rw [Set.uIoc_of_le (by linarith)] at hu
        set w : ℂ := (u : ℂ) + ((sgn * R : ℝ) : ℂ) * I
        have hw_im : |w.im| = R := by simp [w, abs_mul, hsgn, abs_of_pos hR_pos]
        have hnorm_w : c₀ ≤ ‖w‖ := by
          have := Complex.abs_im_le_norm w; rw [hw_im] at this
          exact (min_le_right η 1).trans (by linarith [abs_nonneg ρ.im])
        have hw_re : w.re = u := by simp [w]
        have hG_bd : ‖Complex.Gamma w‖ ≤ CΓ * Real.exp (-(153 / 100 : ℝ) * R) := by
          simpa [hw_im] using hΓ w (by rw [hw_re]; linarith [hu.1]) (by rw [hw_re]; exact hu.2)
            hnorm_w
        have hwρ_im_ge : 1 ≤ |(w + ρ).im| := by
          have h1 : |(w + ρ).im| = |sgn * R + ρ.im| := by simp [w]
          rw [h1]
          have h2 := abs_sub_abs_le_abs_sub (sgn * R) (-ρ.im)
          rw [sub_neg_eq_add, abs_neg, abs_mul, hsgn, one_mul, abs_of_pos hR_pos] at h2
          linarith
        have hwρ_im_le : |(w + ρ).im| ≤ 2 * R := by
          have h1 : |(w + ρ).im| = |sgn * R + ρ.im| := by simp [w]
          rw [h1]
          have h2 : |sgn * R + ρ.im| ≤ |sgn * R| + |ρ.im| := abs_add_le _ _
          rw [abs_mul, hsgn, one_mul, abs_of_pos hR_pos] at h2
          linarith [abs_nonneg ρ.im]
        have hwρ_re_ge : (1 / 2 : ℝ) ≤ (w + ρ).re := by
          have hre : (w + ρ).re = u + ρ.re := by simp [w]
          have hu_lo : u₀ < u := hu.1
          dsimp only [u₀] at hu_lo; linarith
        have hwρ_re_le : (w + ρ).re ≤ 3 := by
          have hre : (w + ρ).re = u + ρ.re := by simp [w]
          linarith [hu.2]
        have hζ_bd : ‖riemannZeta (w + ρ)‖ ≤ 18 * (1 + R) := by
          have h1 := norm_riemannZeta_le_of_half_le_re hwρ_re_ge hwρ_im_ge
          linarith
        have hM_bd : ‖mollifierDirichlet X₀ (w + ρ)‖ ≤ 2 * Real.sqrt (X₀ : ℝ) :=
          norm_mollifierDirichlet_le_two_sqrt hwρ_re_ge
        have hpow_bd : ‖(Y : ℂ) ^ w‖ ≤ max (Y ^ u₀) (Y ^ (2 : ℝ)) := by
          rw [Complex.norm_cpow_eq_rpow_re_of_pos hY, hw_re]
          rcases le_or_gt 1 Y with hY1 | hY1
          · exact (Real.rpow_le_rpow_of_exponent_le hY1 hu.2).trans (le_max_right _ _)
          · exact (Real.rpow_le_rpow_of_exponent_ge hY hY1.le hu.1.le).trans (le_max_left _ _)
        have hexp_split : Real.exp (-(153 / 100 : ℝ) * R) =
            Real.exp (-(1 / 2 : ℝ) * R) * Real.exp (-(103 / 100 : ℝ) * R) := by
          rw [← Real.exp_add]; congr 1; ring
        dsimp only [G]
        rw [norm_mul, norm_mul, norm_mul]
        calc ‖(Y : ℂ) ^ w‖ * ‖Complex.Gamma w‖ * ‖riemannZeta (w + ρ)‖ *
              ‖mollifierDirichlet X₀ (w + ρ)‖
            ≤ max (Y ^ u₀) (Y ^ (2 : ℝ)) * (CΓ * Real.exp (-(153 / 100 : ℝ) * R)) *
                (18 * (1 + R)) * (2 * Real.sqrt (X₀ : ℝ)) := by gcongr
          _ = max (Y ^ u₀) (Y ^ (2 : ℝ)) * CΓ * 18 * ((1 + R) * Real.exp (-(1 / 2 : ℝ) * R)) *
                (2 * Real.sqrt (X₀ : ℝ)) * Real.exp (-(103 / 100 : ℝ) * R) := by
              rw [hexp_split]; ring
          _ ≤ max (Y ^ u₀) (Y ^ (2 : ℝ)) * CΓ * 18 * 2 * (2 * Real.sqrt (X₀ : ℝ)) *
                Real.exp (-(103 / 100 : ℝ) * R) := by
              gcongr; exact hlin_exp R hR_pos.le
          _ = max (Y ^ u₀) (Y ^ (2 : ℝ)) * CΓ * 36 * (2 * Real.sqrt (X₀ : ℝ)) *
                Real.exp (-(103 / 100 : ℝ) * R) := by ring
      · rw [abs_of_nonneg (by linarith)]; dsimp only [C_hor]; ring_nf; exact le_rfl
    have hlim_exp : Tendsto (fun R : ℝ ↦ C_hor * Real.exp (-(103 / 100 : ℝ) * R)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun R : ℝ ↦ -(103 / 100 : ℝ) * R) atTop atBot :=
        Tendsto.const_mul_atTop_of_neg (by norm_num) tendsto_id
      simpa using (Real.tendsto_exp_atBot.comp h1).const_mul C_hor
    exact squeeze_zero_norm' hbd hlim_exp
  have hlim_top : Tendsto (fun R : ℝ ↦ ∫ u in u₀..2, G ((u : ℂ) + (R : ℂ) * I)) atTop (𝓝 0) := by
    simpa using hhor_zero 1 (by norm_num)
  have hlim_bot :
      Tendsto (fun R : ℝ ↦ ∫ u in u₀..2, G ((u : ℂ) + ((-R : ℝ) : ℂ) * I)) atTop (𝓝 0) := by
    simpa using hhor_zero (-1) (by norm_num)
  have hlim_right : Tendsto (fun R : ℝ ↦ ∫ v in (-R)..R, G ((2 : ℂ) + (v : ℂ) * I)) atTop
      (𝓝 (∫ v : ℝ, G ((2 : ℂ) + (v : ℂ) * I))) :=
    MeasureTheory.intervalIntegral_tendsto_integral hInt_right tendsto_neg_atTop_atBot tendsto_id
  have hlim_left : Tendsto (fun R : ℝ ↦ ∫ v in (-R)..R, G ((u₀ : ℂ) + (v : ℂ) * I)) atTop
      (𝓝 (∫ v : ℝ, G ((u₀ : ℂ) + (v : ℂ) * I))) :=
    MeasureTheory.intervalIntegral_tendsto_integral hInt_left tendsto_neg_atTop_atBot tendsto_id
  have hlim_lhs : Tendsto (fun R : ℝ ↦
      ((2 * π : ℝ) : ℂ)⁻¹ * (∫ v in (-R)..R, G ((2 : ℂ) + (v : ℂ) * I)) -
      ((2 * π : ℝ) : ℂ)⁻¹ * (∫ v in (-R)..R, G ((u₀ : ℂ) + (v : ℂ) * I)) +
      (2 * (π : ℂ) * I)⁻¹ *
        ((∫ u in u₀..2, G ((u : ℂ) + ((-R : ℝ) : ℂ) * I)) -
          (∫ u in u₀..2, G ((u : ℂ) + (R : ℂ) * I)))) atTop
      (𝓝 (((2 * π : ℝ) : ℂ)⁻¹ * (∫ v : ℝ, G ((2 : ℂ) + (v : ℂ) * I)) -
        ((2 * π : ℝ) : ℂ)⁻¹ * (∫ v : ℝ, G ((u₀ : ℂ) + (v : ℂ) * I)) +
        (2 * (π : ℂ) * I)⁻¹ * ((0 : ℂ) - 0))) :=
    ((hlim_right.const_mul _).sub (hlim_left.const_mul _)).add
      ((hlim_bot.sub hlim_top).const_mul _)
  have hlim_const : Tendsto (fun R : ℝ ↦
      ((2 * π : ℝ) : ℂ)⁻¹ * (∫ v in (-R)..R, G ((2 : ℂ) + (v : ℂ) * I)) -
      ((2 * π : ℝ) : ℂ)⁻¹ * (∫ v in (-R)..R, G ((u₀ : ℂ) + (v : ℂ) * I)) +
      (2 * (π : ℂ) * I)⁻¹ *
        ((∫ u in u₀..2, G ((u : ℂ) + ((-R : ℝ) : ℂ) * I)) -
          (∫ u in u₀..2, G ((u : ℂ) + (R : ℂ) * I)))) atTop (𝓝 res) :=
    tendsto_const_nhds.congr' (by
      filter_upwards [Filter.eventually_ge_atTop (|ρ.im| + 2)] with R hR
      exact (hrect_eq R hR).symm)
  have hshift_eq : ((2 * π : ℝ) : ℂ)⁻¹ * (∫ v : ℝ, G ((2 : ℂ) + (v : ℂ) * I)) =
      res + ((2 * π : ℝ) : ℂ)⁻¹ * (∫ v : ℝ, G ((u₀ : ℂ) + (v : ℂ) * I)) := by
    have h := tendsto_nhds_unique hlim_lhs hlim_const
    simp only [sub_zero, mul_zero, add_zero] at h
    linear_combination h
  rw [hmel_eq, hshift_eq] at hhasSum
  refine ⟨hInt_left, hhasSum.congr_fun fun n ↦ ?_⟩
  dsimp only [f]
  rw [div_eq_mul_inv]

/- ### Section 6: Proof of H3 -/

private lemma exists_large_threshold_exp_rpow {η : ℝ} (hη : 0 < η) :
    ∃ T₂ : ℝ, ∀ Y : ℝ, T₂ ≤ Y → 8 * Y ^ (2 : ℕ) * Real.exp (-(Y ^ η) / 2) ≤ 1 / 8 := by
  set k : ℕ := Nat.ceil (2 / η)
  have hk_ge : 2 / η ≤ (k : ℝ) := Nat.le_ceil _
  have hlim : Tendsto (fun u : ℝ ↦ 8 * (2 * u) ^ k * Real.exp (-u)) atTop (𝓝 0) := by
    have h := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k).const_mul (8 * (2 : ℝ) ^ k)
    simpa [mul_pow, mul_assoc] using h
  obtain ⟨U₀, hU₀⟩ := Filter.eventually_atTop.mp
    (hlim.eventually (Metric.ball_mem_nhds 0 (by norm_num : (0 : ℝ) < 1 / 8)))
  have hpow_top : Tendsto (fun Y : ℝ ↦ Y ^ η / 2) atTop atTop :=
    (tendsto_rpow_atTop hη).atTop_div_const two_pos
  obtain ⟨T₂, hT₂⟩ := Filter.eventually_atTop.mp (hpow_top.eventually_ge_atTop (max U₀ 1))
  refine ⟨max T₂ 1, fun Y hY ↦ ?_⟩
  have hY1 : 1 ≤ Y := (le_max_right _ _).trans hY
  have hY0 : 0 < Y := by linarith
  set u : ℝ := Y ^ η / 2
  have hu_ge : max U₀ 1 ≤ u := hT₂ Y ((le_max_left _ _).trans hY)
  have hu_U0 : U₀ ≤ u := (le_max_left _ _).trans hu_ge
  have hu_1 : 1 ≤ u := (le_max_right _ _).trans hu_ge
  have h2u : 2 * u = Y ^ η := by dsimp only [u]; ring
  have hY2_le : Y ^ (2 : ℕ) ≤ (2 * u) ^ k := by
    rw [h2u, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hY0.le]
    refine Real.rpow_le_rpow_of_exponent_le hY1 ?_
    have hmul := (div_le_iff₀ hη).mp hk_ge
    push_cast; linarith
  have hball := hU₀ u hu_U0
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hball
  calc 8 * Y ^ (2 : ℕ) * Real.exp (-(Y ^ η) / 2)
      = 8 * Y ^ (2 : ℕ) * Real.exp (-u) := by dsimp only [u]; ring_nf
    _ ≤ 8 * (2 * u) ^ k * Real.exp (-u) := by gcongr
    _ ≤ 1 / 8 := hball.le

private lemma bound_sum_tail {X₀ U : ℕ} {Y η : ℝ} (hY16 : (16 : ℝ) ≤ Y) (hη : 0 < η)
    {ρ : ℂ} (hρ_re : 1 / 2 + η ≤ ρ.re)
    (hU : U = ⌊Y ^ (1 + η)⌋₊)
    (hT2 : 8 * Y ^ (2 : ℕ) * Real.exp (-(Y ^ η) / 2) ≤ 1 / 8)
    {S : ℂ}
    (htail_hasSum : HasSum
      (fun k : ℕ ↦ mollifierConv X₀ (U + 1 + k) * ((U + 1 + k : ℕ) : ℂ) ^ (-ρ) *
        (Real.exp (-((U + 1 + k : ℕ) : ℝ) / Y) : ℂ)) S) :
    ‖S‖ ≤ 1 / 8 := by
  have hY_pos : 0 < Y := by linarith
  set term : ℕ → ℂ := fun n ↦
    mollifierConv X₀ n * (n : ℂ) ^ (-ρ) * (Real.exp (-(n : ℝ) / Y) : ℂ)
  set r : ℝ := Real.exp (-(1 : ℝ) / (2 * Y))
  have hr_pos : 0 < r := Real.exp_pos _
  have hr_lt1 : r < 1 := Real.exp_lt_one_iff.mpr
    (div_neg_of_neg_of_pos (by norm_num : (-1 : ℝ) < 0) (by positivity))
  have h1mr : 1 / (4 * Y) ≤ 1 - r := by
    have hinv : r ≤ 1 / (1 + 1 / (2 * Y)) := by
      dsimp only [r]
      rw [show -(1 : ℝ) / (2 * Y) = -(1 / (2 * Y)) by ring, Real.exp_neg,
        one_div (1 + 1 / (2 * Y))]
      exact inv_anti₀ (by positivity) (by linarith [Real.add_one_le_exp (1 / (2 * Y))])
    have h2 : 1 - 1 / (1 + 1 / (2 * Y)) = (1 / (2 * Y)) / (1 + 1 / (2 * Y)) := by
      field_simp [hY_pos.ne']; ring
    have h3 : 1 + 1 / (2 * Y) ≤ 2 := by
      have : 1 / (2 * Y) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
      linarith
    have h4 : 1 / (4 * Y) ≤ (1 / (2 * Y)) / (1 + 1 / (2 * Y)) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [div_mul_cancel₀ (1 : ℝ) (by positivity : (2 * Y) ≠ 0)]
    linarith
  have hterm_tail : ∀ k : ℕ, ‖term (U + 1 + k)‖ ≤
      (2 * Y * Real.exp (-((U + 1 : ℕ) : ℝ) / (2 * Y))) * r ^ k := by
    intro k
    set n : ℕ := U + 1 + k
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hconv_le : ‖mollifierConv X₀ n‖ ≤ (n : ℝ) := norm_mollifierConv_le_nat X₀ n
    have hnpow : ‖(n : ℂ) ^ (-ρ)‖ ≤ 1 := by
      rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hn_pos, neg_re]
      exact Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast (by omega : 1 ≤ n))
        (by linarith)
    have hue : (n : ℝ) * Real.exp (-(n : ℝ) / (2 * Y)) ≤ 2 * Y := by
      have h1 : (n : ℝ) / (2 * Y) ≤ Real.exp ((n : ℝ) / (2 * Y)) := by
        linarith [Real.add_one_le_exp ((n : ℝ) / (2 * Y))]
      have h2 : (n : ℝ) / (2 * Y) * Real.exp (-((n : ℝ) / (2 * Y))) ≤ 1 := by
        rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]; exact h1
      have h3 : (n : ℝ) * Real.exp (-(n : ℝ) / (2 * Y)) =
          (2 * Y) * ((n : ℝ) / (2 * Y) * Real.exp (-((n : ℝ) / (2 * Y)))) := by
        rw [show -(n : ℝ) / (2 * Y) = -((n : ℝ) / (2 * Y)) by ring]
        field_simp [hY_pos.ne']
      rw [h3]; nlinarith
    have hexp_n : Real.exp (-(n : ℝ) / Y) =
        Real.exp (-(n : ℝ) / (2 * Y)) * Real.exp (-(n : ℝ) / (2 * Y)) := by
      rw [← Real.exp_add]; congr 1; ring
    have hrk : Real.exp (-(n : ℝ) / (2 * Y)) =
        Real.exp (-((U + 1 : ℕ) : ℝ) / (2 * Y)) * r ^ k := by
      have hpow : r ^ k = Real.exp (-(k : ℝ) / (2 * Y)) := by
        dsimp only [r]; rw [← Real.exp_nat_mul]; congr 1; ring
      rw [hpow, ← Real.exp_add]
      congr 1; dsimp only [n]; push_cast; ring
    dsimp only [term]
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, hexp_n]
    calc ‖mollifierConv X₀ n‖ * ‖(n : ℂ) ^ (-ρ)‖ *
          (Real.exp (-(n : ℝ) / (2 * Y)) * Real.exp (-(n : ℝ) / (2 * Y)))
        ≤ (n : ℝ) * 1 * (Real.exp (-(n : ℝ) / (2 * Y)) * Real.exp (-(n : ℝ) / (2 * Y))) := by
          gcongr
      _ = ((n : ℝ) * Real.exp (-(n : ℝ) / (2 * Y))) * Real.exp (-(n : ℝ) / (2 * Y)) := by ring
      _ ≤ (2 * Y) * (Real.exp (-((U + 1 : ℕ) : ℝ) / (2 * Y)) * r ^ k) := by
          rw [← hrk]; exact mul_le_mul_of_nonneg_right hue (Real.exp_pos _).le
      _ = (2 * Y * Real.exp (-((U + 1 : ℕ) : ℝ) / (2 * Y))) * r ^ k := by ring
  have hgeom : HasSum (fun k : ℕ ↦ (2 * Y * Real.exp (-((U + 1 : ℕ) : ℝ) / (2 * Y))) * r ^ k)
      ((2 * Y * Real.exp (-((U + 1 : ℕ) : ℝ) / (2 * Y))) * (1 - r)⁻¹) :=
    (hasSum_geometric_of_lt_one hr_pos.le hr_lt1).mul_left _
  have hnorm_sum : Summable (fun k : ℕ ↦ ‖term (U + 1 + k)‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_tail hgeom.summable
  have hU_div : Y ^ η / 2 ≤ ((U + 1 : ℕ) : ℝ) / (2 * Y) := by
    have hU_gt : Y ^ (1 + η) < ((U + 1 : ℕ) : ℝ) := by
      rw [hU]; push_cast; exact Nat.lt_floor_add_one (Y ^ (1 + η))
    have hY_split : Y ^ (1 + η) = Y * Y ^ η := by
      rw [Real.rpow_add hY_pos, Real.rpow_one]
    rw [div_le_div_iff₀ two_pos (by positivity)]
    nlinarith
  calc ‖S‖ = ‖∑' k : ℕ, term (U + 1 + k)‖ := by rw [htail_hasSum.tsum_eq]
    _ ≤ ∑' k : ℕ, ‖term (U + 1 + k)‖ := norm_tsum_le_tsum_norm hnorm_sum
    _ ≤ ∑' k : ℕ, (2 * Y * Real.exp (-((U + 1 : ℕ) : ℝ) / (2 * Y))) * r ^ k :=
        hnorm_sum.tsum_le_tsum hterm_tail hgeom.summable
    _ = (2 * Y * Real.exp (-((U + 1 : ℕ) : ℝ) / (2 * Y))) / (1 - r) := by
        rw [hgeom.tsum_eq, ← div_eq_mul_inv]
    _ ≤ (2 * Y * Real.exp (-(Y ^ η) / 2)) / (1 / (4 * Y)) := by
        refine div_le_div₀ (by positivity) ?_ (by positivity) h1mr
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
        rw [neg_div, neg_div]; linarith
    _ = 8 * Y ^ (2 : ℕ) * Real.exp (-(Y ^ η) / 2) := by
        field_simp [hY_pos.ne']; ring
    _ ≤ 1 / 8 := hT2

private lemma bound_int_tail {X₀ : ℕ} {X Y η CΓ Cζ : ℝ}
    (hη₀ : 0 < η) (hY16 : (16 : ℝ) ≤ Y) (hX₀_le : (X₀ : ℝ) ≤ X)
    (hCΓ : 0 < CΓ) (hCζ : 0 < Cζ)
    (hΓ : ∀ w : ℂ, (-1 / 2 : ℝ) ≤ w.re → w.re ≤ 2 → min η 1 ≤ ‖w‖ →
      ‖Complex.Gamma w‖ ≤ CΓ * Real.exp (-(153 / 100 : ℝ) * |w.im|))
    (hζ_half : ∀ t : ℝ, ‖riemannZeta ((1 / 2 : ℝ) + (t : ℂ) * I)‖ ≤ Cζ * (1 + |t|))
    {ρ : ℂ} (hρ_re : 1 / 2 + η ≤ ρ.re) (hρ_lt1 : ρ.re < 1)
    (hX_im : X ≤ ρ.im) (hγ16 : (16 : ℝ) ≤ ρ.im)
    (hInt_left : Integrable fun v : ℝ ↦
      (Y : ℂ) ^ (((1 / 2 - ρ.re : ℝ) : ℂ) + (v : ℂ) * I) *
        Complex.Gamma (((1 / 2 - ρ.re : ℝ) : ℂ) + (v : ℂ) * I) *
        riemannZeta ((((1 / 2 - ρ.re : ℝ) : ℂ) + (v : ℂ) * I) + ρ) *
        mollifierDirichlet X₀ ((((1 / 2 - ρ.re : ℝ) : ℂ) + (v : ℂ) * I) + ρ))
    (hT3 : (200 * Cζ * CΓ * (∫ v : ℝ, Real.exp (-(1 / 100 : ℝ) * |v|)) / π) *
      ρ.im ^ (-(1 / 100 : ℝ)) ≤ 1 / 8) :
    ‖((2 * π : ℝ) : ℂ)⁻¹ *
      ∫ v in (Set.Icc (-Real.log ρ.im) (Real.log ρ.im))ᶜ,
        (Y : ℂ) ^ (((1 / 2 - ρ.re : ℝ) : ℂ) + (v : ℂ) * I) *
          Complex.Gamma (((1 / 2 - ρ.re : ℝ) : ℂ) + (v : ℂ) * I) *
          riemannZeta ((((1 / 2 - ρ.re : ℝ) : ℂ) + (v : ℂ) * I) + ρ) *
          mollifierDirichlet X₀ ((((1 / 2 - ρ.re : ℝ) : ℂ) + (v : ℂ) * I) + ρ)‖ ≤ 1 / 8 := by
  set γ : ℝ := ρ.im
  set L : ℝ := Real.log γ
  set u₀ : ℝ := 1 / 2 - ρ.re
  set G : ℂ → ℂ := fun w ↦
    (Y : ℂ) ^ w * Complex.Gamma w * riemannZeta (w + ρ) * mollifierDirichlet X₀ (w + ρ)
  have hY_pos : 0 < Y := by linarith
  have hγ_pos : 0 < γ := by linarith
  have hI0_int : Integrable (fun v : ℝ ↦ Real.exp (-(1 / 100 : ℝ) * |v|)) :=
    integrable_exp_neg_abs_mul (by norm_num)
  set I₀ : ℝ := ∫ v : ℝ, Real.exp (-(1 / 100 : ℝ) * |v|)
  have hG_tail : ∀ v ∈ (Set.Icc (-L) L)ᶜ,
      ‖G ((u₀ : ℂ) + (v : ℂ) * I)‖ ≤
        (400 * Cζ * CΓ * γ ^ (-(1 / 100 : ℝ))) * Real.exp (-(1 / 100 : ℝ) * |v|) := by
    intro v hv
    have hLv : L < |v| := by
      by_contra h; push Not at h; exact hv (abs_le.mp h)
    set w : ℂ := (u₀ : ℂ) + (v : ℂ) * I
    have hnorm_w : min η 1 ≤ ‖w‖ := by
      have h := Complex.abs_re_le_norm w
      have hre : w.re = u₀ := by simp [w]
      rw [hre, abs_of_neg (by dsimp only [u₀]; linarith)] at h
      exact (min_le_left η 1).trans (by dsimp only [u₀] at h; linarith)
    have hG_bd : ‖Complex.Gamma w‖ ≤ CΓ * Real.exp (-(153 / 100 : ℝ) * |v|) := by
      simpa [w] using hΓ w (by simp [w, u₀]; linarith) (by simp [w, u₀]; linarith) hnorm_w
    have hwρ_eq : w + ρ = ((1 / 2 : ℝ) : ℂ) + ((γ + v : ℝ) : ℂ) * I := by
      apply Complex.ext
      · simp [w, u₀]
      · simp [w, γ]; ring
    have hpow_bd : ‖(Y : ℂ) ^ w‖ ≤ 1 := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hY_pos]
      have hre : w.re = u₀ := by simp [w]
      rw [hre]
      exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by dsimp only [u₀]; linarith)
    have hM_bd : ‖mollifierDirichlet X₀ (w + ρ)‖ ≤ 2 * γ ^ (1 / 2 : ℝ) := by
      have h1 := norm_mollifierDirichlet_le_two_sqrt (X₀ := X₀) (s := w + ρ) (by rw [hwρ_eq]; simp)
      have h2 : Real.sqrt (X₀ : ℝ) ≤ γ ^ (1 / 2 : ℝ) := by
        rw [← Real.sqrt_eq_rpow]
        exact Real.sqrt_le_sqrt (hX₀_le.trans hX_im)
      linarith
    have hζ_bd : ‖riemannZeta (w + ρ)‖ ≤ 2 * Cζ * γ * (1 + |v|) := by
      rw [hwρ_eq]
      have h1 := hζ_half (γ + v)
      have htri : 1 + |γ + v| ≤ (1 + γ) * (1 + |v|) := by
        have := abs_add_le γ v
        rw [abs_of_pos hγ_pos] at this
        nlinarith [abs_nonneg v]
      have h1g : 1 + γ ≤ 2 * γ := by linarith
      calc ‖riemannZeta ((1 / 2 : ℝ) + ((γ + v : ℝ) : ℂ) * I)‖
          ≤ Cζ * (1 + |γ + v|) := h1
        _ ≤ Cζ * ((2 * γ) * (1 + |v|)) := by
            refine mul_le_mul_of_nonneg_left (htri.trans ?_) hCζ.le
            exact mul_le_mul_of_nonneg_right h1g (by positivity)
        _ = 2 * Cζ * γ * (1 + |v|) := by ring
    have hlin100 : (1 + |v|) * Real.exp (-(1 / 100 : ℝ) * |v|) ≤ 100 := by
      have h1 : 1 + |v| / 100 ≤ Real.exp (|v| / 100) := by
        linarith [Real.add_one_le_exp (|v| / 100)]
      rw [show -(1 / 100 : ℝ) * |v| = -(|v| / 100) by ring, Real.exp_neg, ← div_eq_mul_inv,
        div_le_iff₀ (Real.exp_pos _)]
      nlinarith [abs_nonneg v]
    have hexp_L : Real.exp (-(151 / 100 : ℝ) * |v|) ≤ γ ^ (-(151 / 100 : ℝ)) := by
      have h1 : Real.exp (-(151 / 100 : ℝ) * |v|) ≤ Real.exp (-(151 / 100 : ℝ) * L) :=
        Real.exp_le_exp.mpr (by nlinarith)
      refine h1.trans_eq ?_
      rw [Real.rpow_def_of_pos hγ_pos]; dsimp only [L]; ring_nf
    have hexp_split : Real.exp (-(153 / 100 : ℝ) * |v|) =
        Real.exp (-(151 / 100 : ℝ) * |v|) * Real.exp (-(1 / 100 : ℝ) * |v|) *
          Real.exp (-(1 / 100 : ℝ) * |v|) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    have hγ_exp : γ ^ (1 / 2 : ℝ) * γ * γ ^ (-(151 / 100 : ℝ)) = γ ^ (-(1 / 100 : ℝ)) := by
      calc γ ^ (1 / 2 : ℝ) * γ * γ ^ (-(151 / 100 : ℝ))
          = γ ^ (1 / 2 : ℝ) * γ ^ (1 : ℝ) * γ ^ (-(151 / 100 : ℝ)) := by rw [Real.rpow_one]
        _ = γ ^ ((1 / 2 : ℝ) + 1 + -(151 / 100 : ℝ)) := by
            rw [← Real.rpow_add hγ_pos, ← Real.rpow_add hγ_pos]
        _ = γ ^ (-(1 / 100 : ℝ)) := by congr 1; norm_num
    dsimp only [G]
    rw [norm_mul, norm_mul, norm_mul]
    calc ‖(Y : ℂ) ^ w‖ * ‖Complex.Gamma w‖ * ‖riemannZeta (w + ρ)‖ *
          ‖mollifierDirichlet X₀ (w + ρ)‖
        ≤ 1 * (CΓ * Real.exp (-(153 / 100 : ℝ) * |v|)) *
            (2 * Cζ * γ * (1 + |v|)) * (2 * γ ^ (1 / 2 : ℝ)) := by gcongr
      _ = 4 * Cζ * CΓ * (γ ^ (1 / 2 : ℝ) * γ * Real.exp (-(151 / 100 : ℝ) * |v|)) *
            ((1 + |v|) * Real.exp (-(1 / 100 : ℝ) * |v|)) *
            Real.exp (-(1 / 100 : ℝ) * |v|) := by rw [hexp_split]; ring
      _ ≤ 4 * Cζ * CΓ * (γ ^ (1 / 2 : ℝ) * γ * γ ^ (-(151 / 100 : ℝ))) * 100 *
            Real.exp (-(1 / 100 : ℝ) * |v|) := by gcongr
      _ = (400 * Cζ * CΓ * γ ^ (-(1 / 100 : ℝ))) * Real.exp (-(1 / 100 : ℝ) * |v|) := by
          rw [hγ_exp]; ring
  have hset_le : ‖∫ v in (Set.Icc (-L) L)ᶜ, G ((u₀ : ℂ) + (v : ℂ) * I)‖ ≤
      (400 * Cζ * CΓ * γ ^ (-(1 / 100 : ℝ))) * I₀ := by
    refine (norm_integral_le_integral_norm _).trans ?_
    have hmono : ∫ v in (Set.Icc (-L) L)ᶜ, ‖G ((u₀ : ℂ) + (v : ℂ) * I)‖ ≤
        ∫ v in (Set.Icc (-L) L)ᶜ,
          (400 * Cζ * CΓ * γ ^ (-(1 / 100 : ℝ))) * Real.exp (-(1 / 100 : ℝ) * |v|) :=
      setIntegral_mono_on hInt_left.integrableOn.norm
        (hI0_int.const_mul _).integrableOn measurableSet_Icc.compl hG_tail
    refine hmono.trans ?_
    rw [MeasureTheory.integral_const_mul]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    exact setIntegral_le_integral hI0_int (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)
  rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  calc (2 * π)⁻¹ * ‖∫ v in (Set.Icc (-L) L)ᶜ, G ((u₀ : ℂ) + (v : ℂ) * I)‖
      ≤ (2 * π)⁻¹ * ((400 * Cζ * CΓ * γ ^ (-(1 / 100 : ℝ))) * I₀) :=
        mul_le_mul_of_nonneg_left hset_le (by positivity)
    _ = (200 * Cζ * CΓ * I₀ / π) * γ ^ (-(1 / 100 : ℝ)) := by
        field_simp [Real.pi_ne_zero]; ring
    _ ≤ 1 / 8 := hT3

private lemma bound_main_int {X₀ : ℕ} {Y η CΓ C : ℝ}
    (hη₀ : 0 < η) (hY_pos : 0 < Y) (hCΓ : 0 < CΓ) (hC_ge : CΓ / π ≤ C)
    (hΓ : ∀ w : ℂ, (-1 / 2 : ℝ) ≤ w.re → w.re ≤ 2 → min η 1 ≤ ‖w‖ →
      ‖Complex.Gamma w‖ ≤ CΓ * Real.exp (-(153 / 100 : ℝ) * |w.im|))
    {ρ : ℂ} (hρ_re : 1 / 2 + η ≤ ρ.re) (hρ_lt1 : ρ.re < 1) (hγ16 : (16 : ℝ) ≤ ρ.im)
    (hInt_left : Integrable fun v : ℝ ↦
      (Y : ℂ) ^ (((1 / 2 - ρ.re : ℝ) : ℂ) + (v : ℂ) * I) *
        Complex.Gamma (((1 / 2 - ρ.re : ℝ) : ℂ) + (v : ℂ) * I) *
        riemannZeta ((((1 / 2 - ρ.re : ℝ) : ℂ) + (v : ℂ) * I) + ρ) *
        mollifierDirichlet X₀ ((((1 / 2 - ρ.re : ℝ) : ℂ) + (v : ℂ) * I) + ρ)) :
    2 * ‖((2 * π : ℝ) : ℂ)⁻¹ *
      ∫ v in Set.Icc (-Real.log ρ.im) (Real.log ρ.im),
        (Y : ℂ) ^ (((1 / 2 - ρ.re : ℝ) : ℂ) + (v : ℂ) * I) *
          Complex.Gamma (((1 / 2 - ρ.re : ℝ) : ℂ) + (v : ℂ) * I) *
          riemannZeta ((((1 / 2 - ρ.re : ℝ) : ℂ) + (v : ℂ) * I) + ρ) *
          mollifierDirichlet X₀ ((((1 / 2 - ρ.re : ℝ) : ℂ) + (v : ℂ) * I) + ρ)‖ ≤
      C * Y ^ (1 / 2 - ρ.re) *
        ∫ t in (ρ.im - Real.log ρ.im)..(ρ.im + Real.log ρ.im),
          ‖riemannZeta (1 / 2 + Complex.I * t) * mollifierDirichlet X₀ (1 / 2 + Complex.I * t)‖ := by
  set L : ℝ := Real.log ρ.im
  have hL_pos : 0 < L := Real.log_pos (by linarith)
  set u₀ : ℝ := 1 / 2 - ρ.re
  set G : ℂ → ℂ := fun w ↦
    (Y : ℂ) ^ w * Complex.Gamma w * riemannZeta (w + ρ) * mollifierDirichlet X₀ (w + ρ)
  have hIcc_eq : ∫ v in Set.Icc (-L) L, G ((u₀ : ℂ) + (v : ℂ) * I) =
      ∫ v in (-L)..L, G ((u₀ : ℂ) + (v : ℂ) * I) := by
    rw [intervalIntegral.integral_of_le (by linarith), integral_Icc_eq_integral_Ioc]
  rw [hIcc_eq, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hle1 : ‖∫ v in (-L)..L, G ((u₀ : ℂ) + (v : ℂ) * I)‖ ≤
      ∫ v in (-L)..L, ‖G ((u₀ : ℂ) + (v : ℂ) * I)‖ :=
    intervalIntegral.norm_integral_le_integral_norm (by linarith)
  have hcont_rhs : Continuous fun t : ℝ ↦
      ‖riemannZeta (1 / 2 + Complex.I * (t : ℂ)) *
        mollifierDirichlet X₀ (1 / 2 + Complex.I * (t : ℂ))‖ := by
    refine Continuous.norm (Continuous.mul ?_ ?_)
    · refine continuous_iff_continuousAt.mpr fun t ↦ ?_
      have hne : (1 / 2 : ℂ) + Complex.I * (t : ℂ) ≠ 1 := fun h ↦ by
        have := congrArg Complex.re h; simp at this
      exact (differentiableAt_riemannZeta hne).continuousAt.comp
        (f := fun t : ℝ ↦ (1 / 2 : ℂ) + Complex.I * (t : ℂ))
        (by fun_prop : Continuous fun t : ℝ ↦ (1 / 2 : ℂ) + Complex.I * (t : ℂ)).continuousAt
    · refine continuous_finsetSum _ fun m hm ↦ ?_
      rw [Finset.mem_Icc] at hm
      have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      exact continuous_const.mul (Continuous.const_cpow (by fun_prop) (Or.inl hm0))
  have hpt : ∀ v ∈ Set.Icc (-L) L,
      ‖G ((u₀ : ℂ) + (v : ℂ) * I)‖ ≤
        (CΓ * Y ^ (1 / 2 - ρ.re)) *
          ‖riemannZeta (1 / 2 + Complex.I * ((ρ.im + v : ℝ) : ℂ)) *
            mollifierDirichlet X₀ (1 / 2 + Complex.I * ((ρ.im + v : ℝ) : ℂ))‖ := by
    intro v _
    set w : ℂ := (u₀ : ℂ) + (v : ℂ) * I
    have hnorm_w : min η 1 ≤ ‖w‖ := by
      have h := Complex.abs_re_le_norm w
      have hre : w.re = u₀ := by simp [w]
      rw [hre, abs_of_neg (by dsimp only [u₀]; linarith)] at h
      exact (min_le_left η 1).trans (by dsimp only [u₀] at h; linarith)
    have hG_bd : ‖Complex.Gamma w‖ ≤ CΓ := by
      have h := hΓ w (by simp [w, u₀]; linarith) (by simp [w, u₀]; linarith) hnorm_w
      have hexp : Real.exp (-(153 / 100 : ℝ) * |w.im|) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [abs_nonneg w.im])
      exact h.trans (mul_le_of_le_one_right hCΓ.le hexp)
    have hwρ_eq : w + ρ = (1 / 2 : ℂ) + Complex.I * ((ρ.im + v : ℝ) : ℂ) := by
      apply Complex.ext
      · simp [w, u₀]
      · simp [w]; ring
    have hpow_bd : ‖(Y : ℂ) ^ w‖ = Y ^ (1 / 2 - ρ.re) := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hY_pos]; simp [w, u₀]
    dsimp only [G]
    rw [mul_assoc ((Y : ℂ) ^ w * Complex.Gamma w), norm_mul, norm_mul, hpow_bd, hwρ_eq]
    calc Y ^ (1 / 2 - ρ.re) * ‖Complex.Gamma w‖ *
          ‖riemannZeta (1 / 2 + Complex.I * ((ρ.im + v : ℝ) : ℂ)) *
            mollifierDirichlet X₀ (1 / 2 + Complex.I * ((ρ.im + v : ℝ) : ℂ))‖
        ≤ Y ^ (1 / 2 - ρ.re) * CΓ *
          ‖riemannZeta (1 / 2 + Complex.I * ((ρ.im + v : ℝ) : ℂ)) *
            mollifierDirichlet X₀ (1 / 2 + Complex.I * ((ρ.im + v : ℝ) : ℂ))‖ := by gcongr
      _ = (CΓ * Y ^ (1 / 2 - ρ.re)) *
          ‖riemannZeta (1 / 2 + Complex.I * ((ρ.im + v : ℝ) : ℂ)) *
            mollifierDirichlet X₀ (1 / 2 + Complex.I * ((ρ.im + v : ℝ) : ℂ))‖ := by ring
  have hint_G_I : IntervalIntegrable (fun v : ℝ ↦ ‖G ((u₀ : ℂ) + (v : ℂ) * I)‖) volume (-L) L :=
    hInt_left.norm.intervalIntegrable
  have hint_rhs_I : IntervalIntegrable
      (fun v : ℝ ↦ (CΓ * Y ^ (1 / 2 - ρ.re)) *
        ‖riemannZeta (1 / 2 + Complex.I * ((ρ.im + v : ℝ) : ℂ)) *
          mollifierDirichlet X₀ (1 / 2 + Complex.I * ((ρ.im + v : ℝ) : ℂ))‖) volume (-L) L :=
    (continuous_const.mul (hcont_rhs.comp (continuous_const.add continuous_id))).intervalIntegrable _ _
  have hle2 : ∫ v in (-L)..L, ‖G ((u₀ : ℂ) + (v : ℂ) * I)‖ ≤
      (CΓ * Y ^ (1 / 2 - ρ.re)) *
        ∫ v in (-L)..L, ‖riemannZeta (1 / 2 + Complex.I * ((ρ.im + v : ℝ) : ℂ)) *
          mollifierDirichlet X₀ (1 / 2 + Complex.I * ((ρ.im + v : ℝ) : ℂ))‖ := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on (by linarith) hint_G_I hint_rhs_I hpt
  have hshift_var :
      ∫ v in (-L)..L, ‖riemannZeta (1 / 2 + Complex.I * ((ρ.im + v : ℝ) : ℂ)) *
          mollifierDirichlet X₀ (1 / 2 + Complex.I * ((ρ.im + v : ℝ) : ℂ))‖ =
      ∫ t in (ρ.im - Real.log ρ.im)..(ρ.im + Real.log ρ.im),
        ‖riemannZeta (1 / 2 + Complex.I * (t : ℂ)) *
          mollifierDirichlet X₀ (1 / 2 + Complex.I * (t : ℂ))‖ := by
    have h := intervalIntegral.integral_comp_add_left
      (fun t : ℝ ↦ ‖riemannZeta (1 / 2 + Complex.I * (t : ℂ)) *
        mollifierDirichlet X₀ (1 / 2 + Complex.I * (t : ℂ))‖) ρ.im (a := -L) (b := L)
    simpa only [L, sub_eq_add_neg] using h
  have hint_nn : 0 ≤ ∫ t in (ρ.im - Real.log ρ.im)..(ρ.im + Real.log ρ.im),
      ‖riemannZeta (1 / 2 + Complex.I * (t : ℂ)) *
        mollifierDirichlet X₀ (1 / 2 + Complex.I * (t : ℂ))‖ :=
    intervalIntegral.integral_nonneg (by linarith) fun _ _ ↦ norm_nonneg _
  calc 2 * ((2 * π)⁻¹ * ‖∫ v in (-L)..L, G ((u₀ : ℂ) + (v : ℂ) * I)‖)
      ≤ 2 * ((2 * π)⁻¹ * ((CΓ * Y ^ (1 / 2 - ρ.re)) *
          ∫ t in (ρ.im - Real.log ρ.im)..(ρ.im + Real.log ρ.im),
            ‖riemannZeta (1 / 2 + Complex.I * (t : ℂ)) *
              mollifierDirichlet X₀ (1 / 2 + Complex.I * (t : ℂ))‖)) := by
        rw [← hshift_var]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (hle1.trans hle2) (by positivity)) zero_le_two
    _ = (CΓ / π) * Y ^ (1 / 2 - ρ.re) *
          ∫ t in (ρ.im - Real.log ρ.im)..(ρ.im + Real.log ρ.im),
            ‖riemannZeta (1 / 2 + Complex.I * (t : ℂ)) *
              mollifierDirichlet X₀ (1 / 2 + Complex.I * (t : ℂ))‖ := by
        field_simp [Real.pi_ne_zero]
    _ ≤ C * Y ^ (1 / 2 - ρ.re) *
          ∫ t in (ρ.im - Real.log ρ.im)..(ρ.im + Real.log ρ.im),
            ‖riemannZeta (1 / 2 + Complex.I * (t : ℂ)) *
              mollifierDirichlet X₀ (1 / 2 + Complex.I * (t : ℂ))‖ := by gcongr

private lemma proof_H3 :
    OMA.R_DensityHypothesis_guth_maynard_zero_density_R1_H2_R3_H1_R1.H3 := by
  intro η hη₀ _
  set c₀ : ℝ := min η 1
  have hc₀ : 0 < c₀ := lt_min hη₀ one_pos
  obtain ⟨CΓ, hCΓ, hΓ⟩ := exists_norm_Gamma_strip_le hc₀
  obtain ⟨Cζ, hCζ, hζ_half⟩ := exists_norm_riemannZeta_half_linear
  have hlim_res : Tendsto (fun γ : ℝ ↦ CΓ * γ ^ (3 : ℕ) * Real.exp (-(153 / 100 : ℝ) * γ))
      atTop (𝓝 0) := by
    have hcomp : Tendsto (fun γ : ℝ ↦ (153 / 100 : ℝ) * γ) atTop atTop :=
      Tendsto.const_mul_atTop (by norm_num) tendsto_id
    have h0 := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 3).comp hcomp).const_mul
      (CΓ / (153 / 100 : ℝ) ^ (3 : ℕ))
    have heq : (fun γ : ℝ ↦ CΓ / (153 / 100 : ℝ) ^ (3 : ℕ) *
        (((153 / 100 : ℝ) * γ) ^ (3 : ℕ) * Real.exp (-((153 / 100 : ℝ) * γ)))) =
        fun γ : ℝ ↦ CΓ * γ ^ (3 : ℕ) * Real.exp (-(153 / 100 : ℝ) * γ) := by
      ext γ; rw [mul_pow, neg_mul]; field_simp
    simpa [Function.comp_def, heq] using h0
  obtain ⟨T₁, hT₁⟩ := Filter.eventually_atTop.mp
    (hlim_res.eventually (Metric.ball_mem_nhds 0 (by norm_num : (0 : ℝ) < 1 / 8)))
  obtain ⟨T₂, hT₂⟩ := exists_large_threshold_exp_rpow hη₀
  set I₀ : ℝ := ∫ v : ℝ, Real.exp (-(1 / 100 : ℝ) * |v|)
  have hI0_nn : 0 ≤ I₀ := integral_nonneg fun _ ↦ (Real.exp_pos _).le
  set K_tail : ℝ := (200 * Cζ * CΓ * I₀) / π
  have hK_nn : 0 ≤ K_tail := by positivity
  have hlim_tail : Tendsto (fun γ : ℝ ↦ K_tail * γ ^ (-(1 / 100 : ℝ))) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 100)).const_mul K_tail
  obtain ⟨T₃, hT₃⟩ := Filter.eventually_atTop.mp
    (hlim_tail.eventually (Metric.ball_mem_nhds 0 (by norm_num : (0 : ℝ) < 1 / 8)))
  set C : ℝ := max 2 (CΓ / π)
  set T₀ : ℝ := max 16 (max T₁ (max T₂ T₃))
  refine ⟨C, T₀, lt_of_lt_of_le two_pos (le_max_left _ _), fun X Y hX hXY ↦ ?_⟩
  have hX16 : (16 : ℝ) ≤ X := (le_max_left _ _).trans hX
  have hY16 : (16 : ℝ) ≤ Y := hX16.trans hXY
  have hX_pos : 0 < X := by linarith
  have hY_pos : 0 < Y := by linarith
  set X₀ : ℕ := ⌊X⌋₊
  set U : ℕ := ⌊Y ^ (1 + η)⌋₊
  have hX₀_ge1 : 1 ≤ X₀ := Nat.le_floor (by norm_num; linarith)
  have hX₀_le : (X₀ : ℝ) ≤ X := Nat.floor_le hX_pos.le
  set c : ℕ → ℂ := fun n ↦
    (2 : ℂ) * mollifierConv X₀ n * (Real.exp (-(n : ℝ) / Y) : ℂ)
  refine ⟨c, ?_, ?_⟩
  · intro n
    dsimp only [c]
    rw [norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le]
    have hexp_le : Real.exp (-(n : ℝ) / Y) ≤ 1 :=
      Real.exp_le_one_iff.mpr
        (div_nonpos_of_nonpos_of_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) n]) hY_pos.le)
    have hconv := norm_mollifierConv_le_sigma0 X₀ n
    have hC2 : (2 : ℝ) ≤ C := le_max_left _ _
    calc 2 * ‖mollifierConv X₀ n‖ * Real.exp (-(n : ℝ) / Y)
        ≤ 2 * (ArithmeticFunction.sigma 0 n : ℝ) * 1 := by gcongr
      _ = 2 * (ArithmeticFunction.sigma 0 n : ℝ) := mul_one _
      _ ≤ C * (ArithmeticFunction.sigma 0 n : ℝ) :=
          mul_le_mul_of_nonneg_right hC2 (Nat.cast_nonneg _)
  · intro ρ hζρ hρ_re hX_im hY_im
    have hρ_lt1 : ρ.re < 1 := by
      by_contra h; push Not at h; exact riemannZeta_ne_zero_of_one_le_re h hζρ
    have hγ16 : (16 : ℝ) ≤ ρ.im := hX16.trans hX_im
    have hγ_pos : 0 < ρ.im := by linarith only [hγ16]
    have hγ_T1 : T₁ ≤ ρ.im := ((le_max_left _ _).trans (le_max_right _ _)).trans (hX.trans hX_im)
    have hY_T2 : T₂ ≤ Y :=
      (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans (hX.trans hXY)
    have hγ_T3 : T₃ ≤ ρ.im :=
      (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans
        (hX.trans hX_im)
    set u₀ : ℝ := 1 / 2 - ρ.re
    set G : ℂ → ℂ := fun w ↦
      (Y : ℂ) ^ w * Complex.Gamma w * riemannZeta (w + ρ) * mollifierDirichlet X₀ (w + ρ)
    set term : ℕ → ℂ := fun n ↦
      mollifierConv X₀ n * (n : ℂ) ^ (-ρ) * (Real.exp (-(n : ℝ) / Y) : ℂ)
    set res : ℂ := (Y : ℂ) ^ (1 - ρ) * Complex.Gamma (1 - ρ) * mollifierDirichlet X₀ 1
    set left_int : ℂ := ((2 * π : ℝ) : ℂ)⁻¹ * ∫ v : ℝ, G ((u₀ : ℂ) + (v : ℂ) * I)
    obtain ⟨hInt_left, hshift⟩ := mellin_mollifier_contour_shift (X₀ := X₀) hY_pos hη₀ hζρ hρ_re
    have hres_bd : ‖res‖ ≤ 1 / 8 := by
      have h1ρ_norm : c₀ ≤ ‖1 - ρ‖ := by
        have h := Complex.abs_im_le_norm (1 - ρ)
        have him : |(1 - ρ).im| = ρ.im := by simp [abs_of_pos hγ_pos]
        rw [him] at h
        exact (min_le_right η 1).trans (by linarith only [hγ16, h])
      have hG_bd : ‖Complex.Gamma (1 - ρ)‖ ≤ CΓ * Real.exp (-(153 / 100 : ℝ) * ρ.im) := by
        have h := hΓ (1 - ρ) (by simp; linarith only [hρ_lt1]) (by simp; linarith only [hρ_re, hη₀])
          h1ρ_norm
        simpa [abs_of_pos hγ_pos] using h
      have hpow_bd : ‖(Y : ℂ) ^ (1 - ρ)‖ ≤ ρ.im ^ (2 : ℕ) := by
        rw [Complex.norm_cpow_eq_rpow_re_of_pos hY_pos]
        have h1 : Y ^ (1 - ρ).re ≤ Y ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith only [hY16])
            (by simp; linarith only [hρ_re, hη₀])
        rw [Real.rpow_one] at h1
        exact h1.trans hY_im
      have hM1_bd : ‖mollifierDirichlet X₀ 1‖ ≤ ρ.im := by
        refine (norm_mollifierDirichlet_le_two_sqrt (by simp; norm_num)).trans ?_
        have hsq : 2 * Real.sqrt (X₀ : ℝ) ≤ X := by
          have h1 : Real.sqrt (X₀ : ℝ) ≤ Real.sqrt X := Real.sqrt_le_sqrt hX₀_le
          have h2 : (2 * Real.sqrt X) ^ 2 ≤ X ^ 2 := by
            rw [mul_pow, Real.sq_sqrt hX_pos.le]; nlinarith only [hX16]
          exact le_trans (by linarith only [h1]) (le_of_pow_le_pow_left₀ two_ne_zero hX_pos.le h2)
        exact hsq.trans hX_im
      have hball := hT₁ ρ.im hγ_T1
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hball
      dsimp only [res]
      rw [norm_mul, norm_mul]
      calc ‖(Y : ℂ) ^ (1 - ρ)‖ * ‖Complex.Gamma (1 - ρ)‖ * ‖mollifierDirichlet X₀ 1‖
          ≤ ρ.im ^ (2 : ℕ) * (CΓ * Real.exp (-(153 / 100 : ℝ) * ρ.im)) * ρ.im := by gcongr
        _ = CΓ * ρ.im ^ (3 : ℕ) * Real.exp (-(153 / 100 : ℝ) * ρ.im) := by ring
        _ ≤ 1 / 8 := hball.le
    have htail_hasSum : HasSum (fun k : ℕ ↦ term (U + 1 + k))
        (res + left_int - ∑ n ∈ Finset.range (U + 1), term n) := by
      have h := (hasSum_nat_add_iff' (U + 1)).mpr hshift
      exact h.congr_fun fun k ↦ by dsimp only [term]; rw [add_comm (U + 1) k]
    have hsum_tail_bd : ‖res + left_int - ∑ n ∈ Finset.range (U + 1), term n‖ ≤ 1 / 8 :=
      bound_sum_tail hY16 hη₀ hρ_re rfl (hT₂ Y hY_T2) htail_hasSum
    set L : ℝ := Real.log ρ.im
    set main_int : ℂ := ((2 * π : ℝ) : ℂ)⁻¹ * ∫ v in Set.Icc (-L) L, G ((u₀ : ℂ) + (v : ℂ) * I)
    set int_tail : ℂ := ((2 * π : ℝ) : ℂ)⁻¹ * ∫ v in (Set.Icc (-L) L)ᶜ, G ((u₀ : ℂ) + (v : ℂ) * I)
    have hleft_split : left_int = main_int + int_tail := by
      dsimp only [left_int, main_int, int_tail]
      rw [← mul_add, MeasureTheory.integral_add_compl measurableSet_Icc hInt_left]
    have hT3_le : K_tail * ρ.im ^ (-(1 / 100 : ℝ)) ≤ 1 / 8 := by
      have hball := hT₃ ρ.im hγ_T3
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hball
      exact hball.le
    have hint_tail_bd : ‖int_tail‖ ≤ 1 / 8 :=
      bound_int_tail hη₀ hY16 hX₀_le hCΓ hCζ hΓ hζ_half hρ_re hρ_lt1 hX_im hγ16 hInt_left hT3_le
    have hmain_bd : 2 * ‖main_int‖ ≤
        C * Y ^ (1 / 2 - ρ.re) *
          ∫ t in (ρ.im - Real.log ρ.im)..(ρ.im + Real.log ρ.im),
            ‖riemannZeta (1 / 2 + Complex.I * t) *
              mollifierDirichlet X₀ (1 / 2 + Complex.I * t)‖ :=
      bound_main_int hη₀ hY_pos hCΓ (le_max_right _ _) hΓ hρ_re hρ_lt1 hγ16 hInt_left
    have hX₀_le_U : X₀ ≤ U := by
      have h1 : X ≤ Y ^ (1 + η) := by
        calc X ≤ Y := hXY
          _ = Y ^ (1 : ℝ) := (Real.rpow_one Y).symm
          _ ≤ Y ^ (1 + η) :=
              Real.rpow_le_rpow_of_exponent_le (by linarith only [hY16]) (by linarith only [hη₀])
      exact Nat.floor_mono h1
    have hfin_split : ∑ n ∈ Finset.range (U + 1), term n =
        term 1 + ∑ n ∈ Finset.Ioc X₀ U, term n := by
      have hsub : Finset.Ioc X₀ U ⊆ Finset.range (U + 1) := fun n hn ↦
        Finset.mem_range.mpr (by rw [Finset.mem_Ioc] at hn; omega)
      have h1_mem : (1 : ℕ) ∈ Finset.range (U + 1) := Finset.mem_range.mpr (by omega)
      have h1_not : (1 : ℕ) ∉ Finset.Ioc X₀ U := fun h ↦ by rw [Finset.mem_Ioc] at h; omega
      have hsub' : insert 1 (Finset.Ioc X₀ U) ⊆ Finset.range (U + 1) :=
        Finset.insert_subset_iff.mpr ⟨h1_mem, hsub⟩
      rw [← Finset.sum_insert h1_not]
      refine (Finset.sum_subset hsub' fun n hn hnot ↦ ?_).symm
      rw [Finset.mem_range] at hn
      rw [Finset.mem_insert, Finset.mem_Ioc] at hnot
      push Not at hnot
      rcases eq_or_ne n 0 with rfl | hn0
      · simp [term, mollifierConv_zero]
      · have h2 : 2 ≤ n := by omega
        have hle : n ≤ X₀ := by by_contra hgt; have := hnot.2 (by omega); omega
        simp [term, mollifierConv_eq_zero_of_le h2 hle]
    have hterm1 : (7 / 8 : ℝ) ≤ ‖term 1‖ := by
      have h1 : term 1 = (Real.exp (-1 / Y) : ℂ) := by
        simp [term, mollifierConv_one hX₀_ge1]
      rw [h1, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
      have h2 : 1 - 1 / Y ≤ Real.exp (-1 / Y) := by
        rw [neg_div]; linarith only [Real.add_one_le_exp (-(1 / Y))]
      have h3 : 1 / Y ≤ 1 / 16 := div_le_div_of_nonneg_left zero_le_one (by norm_num) hY16
      linarith only [h2, h3]
    set sumI : ℂ := ∑ n ∈ Finset.Ioc X₀ U, term n
    have hsum_c : ∑ n ∈ Finset.Ioc X₀ U, c n * (n : ℂ) ^ (-ρ) = (2 : ℂ) * sumI := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      dsimp only [c, term]; ring
    have htri : ‖term 1‖ ≤ ‖res‖ + ‖main_int‖ + ‖int_tail‖ + ‖sumI‖ +
        ‖res + left_int - ∑ n ∈ Finset.range (U + 1), term n‖ := by
      have hid : term 1 = res + main_int + int_tail - sumI -
          (res + left_int - ∑ n ∈ Finset.range (U + 1), term n) := by
        rw [hfin_split, hleft_split]; ring
      calc ‖term 1‖
          = ‖res + main_int + int_tail - sumI -
              (res + left_int - ∑ n ∈ Finset.range (U + 1), term n)‖ := by rw [hid]
        _ ≤ ‖res + main_int + int_tail - sumI‖ +
              ‖res + left_int - ∑ n ∈ Finset.range (U + 1), term n‖ := norm_sub_le _ _
        _ ≤ (‖res + main_int + int_tail‖ + ‖sumI‖) +
              ‖res + left_int - ∑ n ∈ Finset.range (U + 1), term n‖ := by
              gcongr; exact norm_sub_le _ _
        _ ≤ ((‖res + main_int‖ + ‖int_tail‖) + ‖sumI‖) +
              ‖res + left_int - ∑ n ∈ Finset.range (U + 1), term n‖ := by
              gcongr; exact norm_add_le _ _
        _ ≤ (((‖res‖ + ‖main_int‖) + ‖int_tail‖) + ‖sumI‖) +
              ‖res + left_int - ∑ n ∈ Finset.range (U + 1), term n‖ := by
              gcongr; exact norm_add_le _ _
        _ = ‖res‖ + ‖main_int‖ + ‖int_tail‖ + ‖sumI‖ +
              ‖res + left_int - ∑ n ∈ Finset.range (U + 1), term n‖ := by ring
    have h2sumI : ‖∑ n ∈ Finset.Ioc X₀ U, c n * (n : ℂ) ^ (-ρ)‖ = 2 * ‖sumI‖ := by
      rw [hsum_c, norm_mul, Complex.norm_ofNat]
    change 1 ≤ ‖∑ n ∈ Finset.Ioc X₀ U, c n * (n : ℂ) ^ (-ρ)‖ +
      C * Y ^ (1 / 2 - ρ.re) *
        ∫ t in (ρ.im - Real.log ρ.im)..(ρ.im + Real.log ρ.im),
          ‖riemannZeta (1 / 2 + Complex.I * t) *
            mollifierDirichlet X₀ (1 / 2 + Complex.I * t)‖
    linarith only [hterm1, hres_bd, hint_tail_bd, hsum_tail_bd, htri, h2sumI, hmain_bd]

end ZeroDetectionH3

theorem OMA.solution : OMA.R_DensityHypothesis_guth_maynard_zero_density_R1_H2_R3_H1_R1.H3 :=
  ZeroDetectionH3.proof_H3
