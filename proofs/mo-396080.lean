import OMAStatements.S_mo_396080
import Mathlib

-- Credit: @zazesty
-- Agent: antigravity
-- Model: Gemini 4 Neon

namespace OMA.P_mo_396080

open OMA.S_mo_396080
open scoped BigOperators Topology

/-! ### Part 1: Elementary algebraic bounds -/

private lemma mobius_norm_le_one {a b : ℂ} (ha : ‖a‖ < 1) (hb : ‖b‖ ≤ 1) :
    ‖(b - a) / (1 - star a * b)‖ ≤ 1 := by
  have hden_pos : 0 < ‖1 - star a * b‖ := by
    have h1 : ‖star a * b‖ < 1 := by
      rw [norm_mul, norm_star]
      calc ‖a‖ * ‖b‖ ≤ ‖a‖ * 1 := mul_le_mul_of_nonneg_left hb (norm_nonneg _)
        _ < 1 := by linarith
    have h2 : 1 - ‖star a * b‖ ≤ ‖1 - star a * b‖ := by
      simpa using norm_sub_norm_le (1 : ℂ) (star a * b)
    linarith
  rw [norm_div, div_le_one hden_pos]
  have hsq : ‖b - a‖ ^ 2 ≤ ‖1 - star a * b‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
    have hdiff : Complex.normSq (1 - star a * b) - Complex.normSq (b - a) =
        (1 - Complex.normSq a) * (1 - Complex.normSq b) := by
      simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re,
        Complex.mul_im, Complex.one_re, Complex.one_im, Complex.star_def, Complex.conj_re,
        Complex.conj_im]
      ring
    have ha' : Complex.normSq a ≤ 1 := by
      rw [Complex.normSq_eq_norm_sq]; nlinarith [norm_nonneg a]
    have hb' : Complex.normSq b ≤ 1 := by
      rw [Complex.normSq_eq_norm_sq]; nlinarith [norm_nonneg b]
    nlinarith
  nlinarith [norm_nonneg (b - a), norm_nonneg (1 - star a * b)]

private lemma case2_poly {t w : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hw0 : 0 ≤ w) (hwt : w ≤ t)
    (hC : 0 ≤ 16 * (1 - t) * w - t * (1 - w) ^ 2) :
    (1 - 3 / 4 * t) * (1 + w) ^ 2 ≤ (89 / 64 - t + w) ^ 2 := by
  have hrem : (89 / 64 - t + w) ^ 2 - (1 - 3 / 4 * t) * (1 + w) ^ 2 -
      (1 / 8) * (16 * (1 - t) * w - t * (1 - w) ^ 2) =
      (3825 / 4096 - 61 / 32 * t + t ^ 2) + (5 / 4 * t - 39 / 32) * w + 7 / 8 * t * w ^ 2 := by
    ring
  have hpos : 0 ≤ (3825 / 4096 - 61 / 32 * t + t ^ 2) + (5 / 4 * t - 39 / 32) * w +
      7 / 8 * t * w ^ 2 := by
    by_cases hsign : 0 ≤ 5 / 4 * t - 39 / 32
    · nlinarith [sq_nonneg (t - 61 / 64), sq_nonneg w]
    · push_neg at hsign
      by_cases ht_small : t ≤ 1 / 2
      · have h1 : (5 / 4 * t - 39 / 32) * t ≤ (5 / 4 * t - 39 / 32) * w := by nlinarith
        have h2 : 0 ≤ 7 / 8 * t * w ^ 2 := by positivity
        nlinarith [sq_nonneg (t - 1 / 2)]
      · push_neg at ht_small
        have hdisc : (39 / 32 - 5 / 4 * t) ^ 2 ≤
            4 * (7 / 8 * t) * (3825 / 4096 - 61 / 32 * t + t ^ 2) := by
          set u' : ℝ := t - 1 / 2 with hu'_def
          have hu'0 : 0 ≤ u' := by linarith
          have hu'1 : u' ≤ 1 / 2 := by linarith
          have hpoly : 4 * (7 / 8 * t) * (3825 / 4096 - 61 / 32 * t + t ^ 2) -
              (39 / 32 - 5 / 4 * t) ^ 2 =
              839 / 16384 + 5783 / 8192 * u' - 191 / 64 * u' ^ 2 + 7 / 2 * u' ^ 3 := by
            rw [hu'_def]; ring
          have hq : 0 ≤ 839 / 16384 + 5783 / 8192 * u' - 191 / 64 * u' ^ 2 + 7 / 2 * u' ^ 3 := by
            nlinarith [sq_nonneg (u' - 1 / 3), sq_nonneg (u' - 2 / 5),
              mul_nonneg hu'0 (sq_nonneg (u' - 2 / 5)),
              mul_nonneg (by linarith : 0 ≤ 1 / 2 - u') (sq_nonneg (u' - 1 / 4))]
          linarith
        have htw : 0 < 7 / 8 * t := by linarith
        nlinarith [sq_nonneg (2 * (7 / 8 * t) * w + (5 / 4 * t - 39 / 32))]
  linarith

private lemma landau_two_real_bound {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    {u : ℂ} (hu : ‖u‖ ≤ 1) :
    ‖(r : ℂ) + ((1 - r ^ 2 : ℝ) : ℂ) * (u - (r : ℂ) * u ^ 2)‖ +
      (1 - r ^ 2) * (1 - ‖u‖ ^ 2) ≤ 89 / 64 := by
  set t : ℝ := 1 - r ^ 2 with ht_def
  set s : ℝ := ‖u‖ with hs_def
  set x : ℝ := u.re with hx_def
  set y : ℝ := u.im with hy_def
  have ht0 : 0 ≤ t := by nlinarith
  have ht1 : t ≤ 1 := by nlinarith
  have hs0 : 0 ≤ s := norm_nonneg u
  have hs1 : s ≤ 1 := hu
  have hxy : x ^ 2 + y ^ 2 = s ^ 2 := by
    have := Complex.normSq_eq_norm_sq u
    rw [Complex.normSq_apply] at this
    nlinarith [sq x, sq y]
  have hxs : -s ≤ x ∧ x ≤ s := by
    constructor <;> nlinarith [sq_nonneg y]
  set B : ℝ := 89 / 64 - t * (1 - s ^ 2) with hB_def
  have hB0 : 0 ≤ B := by
    have : t * (1 - s ^ 2) ≤ 1 := by nlinarith
    linarith
  suffices hsq : ‖(r : ℂ) + (t : ℂ) * (u - (r : ℂ) * u ^ 2)‖ ^ 2 ≤ B ^ 2 by
    nlinarith [norm_nonneg ((r : ℂ) + (t : ℂ) * (u - (r : ℂ) * u ^ 2))]
  have hLHS : ‖(r : ℂ) + (t : ℂ) * (u - (r : ℂ) * u ^ 2)‖ ^ 2 =
      r ^ 2 + 2 * r * t * x - 4 * r ^ 2 * t * x ^ 2 + 2 * r ^ 2 * t * s ^ 2 +
        t ^ 2 * s ^ 2 * (1 - 2 * r * x + r ^ 2 * s ^ 2) := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, sq, ← hx_def, ← hy_def]
    linear_combination (2 * r ^ 2 * t + t ^ 2 * (1 - 2 * r * x) +
      t ^ 2 * r ^ 2 * (x ^ 2 + y ^ 2 + s ^ 2)) * hxy
  rw [hLHS]
  by_cases hcase : 4 * r * s ≤ 1 - t * s ^ 2
  · have hmono : r ^ 2 + 2 * r * t * x - 4 * r ^ 2 * t * x ^ 2 + 2 * r ^ 2 * t * s ^ 2 +
        t ^ 2 * s ^ 2 * (1 - 2 * r * x + r ^ 2 * s ^ 2) ≤
        (r + t * (s - r * s ^ 2)) ^ 2 := by
      have h1 : (r + t * (s - r * s ^ 2)) ^ 2 -
          (r ^ 2 + 2 * r * t * x - 4 * r ^ 2 * t * x ^ 2 + 2 * r ^ 2 * t * s ^ 2 +
            t ^ 2 * s ^ 2 * (1 - 2 * r * x + r ^ 2 * s ^ 2)) =
          2 * r * t * (s - x) * (1 - t * s ^ 2 - 2 * r * (s + x)) := by ring
      have h2 : 0 ≤ s - x := by linarith
      have h3 : 0 ≤ 1 - t * s ^ 2 - 2 * r * (s + x) := by nlinarith
      have h4 : 0 ≤ 2 * r * t := by nlinarith
      have hprod : 0 ≤ 2 * r * t * (s - x) * (1 - t * s ^ 2 - 2 * r * (s + x)) := by positivity
      linarith
    have hlin : r + t * (s - r * s ^ 2) ≤ B := by
      rw [hB_def, ht_def]
      have h6 : 0 < 1 + r := by linarith
      have h7 : 4 * (1 + r) * (89 / 64 - (1 - r ^ 2) * (1 - s ^ 2) - (r + (1 - r ^ 2) * (s - r * s ^ 2))) =
          4 * (1 + r) * (r - 3 / 8) ^ 2 + (1 - r ^ 2) * (2 * (1 + r) * s - 1) ^ 2 := by ring
      nlinarith [sq_nonneg (r - 3 / 8), sq_nonneg (2 * (1 + r) * s - 1)]
    have hnn : 0 ≤ r + t * (s - r * s ^ 2) := by
      have : r * s ^ 2 ≤ s := by nlinarith
      nlinarith
    exact le_trans hmono (pow_le_pow_left₀ hnn hlin 2)
  · push_neg at hcase
    set w : ℝ := t * s ^ 2 with hw_def
    have hw0 : 0 ≤ w := by rw [hw_def]; positivity
    have hwt : w ≤ t := by
      rw [hw_def]
      have hs2 : s ^ 2 ≤ 1 := by nlinarith
      nlinarith
    have hquad : r ^ 2 + 2 * r * t * x - 4 * r ^ 2 * t * x ^ 2 + 2 * r ^ 2 * t * s ^ 2 +
        t ^ 2 * s ^ 2 * (1 - 2 * r * x + r ^ 2 * s ^ 2) ≤
        (1 - 3 / 4 * t) * (1 + w) ^ 2 := by
      have hid : (1 - 3 / 4 * t) * (1 + w) ^ 2 -
          (r ^ 2 + 2 * r * t * x - 4 * r ^ 2 * t * x ^ 2 + 2 * r ^ 2 * t * s ^ 2 +
            t ^ 2 * s ^ 2 * (1 - 2 * r * x + r ^ 2 * s ^ 2)) =
          t * (2 * r * x - (1 - w) / 2) ^ 2 := by
        rw [hw_def, ht_def]; ring
      have hsq0 : 0 ≤ t * (2 * r * x - (1 - w) / 2) ^ 2 := by positivity
      linarith
    have hC : 0 ≤ 16 * (1 - t) * w - t * (1 - w) ^ 2 := by
      have h1w : 0 ≤ 1 - w := sub_nonneg.mpr (le_trans hwt ht1)
      have hlt : 1 - w ≤ 4 * r * s := by rw [hw_def]; exact hcase.le
      have hsq' : (1 - w) ^ 2 ≤ (4 * r * s) ^ 2 := pow_le_pow_left₀ h1w hlt 2
      have hidC : 16 * (1 - t) * w - t * (1 - w) ^ 2 = t * ((4 * r * s) ^ 2 - (1 - w) ^ 2) := by
        rw [hw_def, ht_def]; ring
      rw [hidC]
      exact mul_nonneg ht0 (sub_nonneg.mpr hsq')
    have hD : (1 - 3 / 4 * t) * (1 + w) ^ 2 ≤ B ^ 2 := by
      have hB' : B = 89 / 64 - t + w := by rw [hB_def, hw_def]; ring
      rw [hB']
      exact case2_poly ht0 ht1 hw0 hwt hC
    exact le_trans hquad hD

private lemma landau_two_complex_bound {c0 d0 d1 : ℂ}
    (hc0 : ‖c0‖ ≤ 1) (hd0 : ‖d0‖ ≤ 1) (hd1 : ‖d1‖ ≤ 1 - ‖d0‖ ^ 2) :
    ‖c0 + ((1 - ‖c0‖ ^ 2 : ℝ) : ℂ) * (d0 + (d1 - star c0 * d0 ^ 2))‖ ≤ 89 / 64 := by
  by_cases h0 : c0 = 0
  · subst h0
    simp only [norm_zero, sq, mul_zero, sub_zero, Complex.ofReal_one, one_mul, zero_add,
      star_zero, zero_mul, sub_zero]
    have htri : ‖d0 + d1‖ ≤ ‖d0‖ + ‖d1‖ := norm_add_le _ _
    nlinarith [sq_nonneg (‖d0‖ - 1 / 2)]
  · set r : ℝ := ‖c0‖ with hr_def
    have hr_pos : 0 < r := norm_pos_iff.mpr h0
    set phase : ℂ := c0 / (r : ℂ) with hph_def
    have hph_norm : ‖phase‖ = 1 := by
      rw [hph_def, norm_div, Complex.norm_real, Real.norm_of_nonneg hr_pos.le, div_self hr_pos.ne']
    have hc0_eq : c0 = (r : ℂ) * phase := by
      rw [hph_def, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hr_pos.ne')]
    have hstar_ph : star phase * phase = 1 := by
      have := Complex.mul_conj phase
      rw [mul_comm] at this
      simpa [Complex.star_def, Complex.normSq_eq_norm_sq, hph_norm] using this
    set u : ℂ := d0 * star phase with hu_def
    have hu_norm : ‖u‖ = ‖d0‖ := by
      rw [hu_def, norm_mul, norm_star, hph_norm, mul_one]
    have hmul : (c0 + ((1 - r ^ 2 : ℝ) : ℂ) * (d0 + (d1 - star c0 * d0 ^ 2))) * star phase =
        ((r : ℂ) + ((1 - r ^ 2 : ℝ) : ℂ) * (u - (r : ℂ) * u ^ 2)) +
          ((1 - r ^ 2 : ℝ) : ℂ) * (d1 * star phase) := by
      have hc0_star : star c0 = (r : ℂ) * star phase := by
        rw [hc0_eq, star_mul, Complex.star_def, Complex.conj_ofReal, mul_comm]
      calc (c0 + ((1 - r ^ 2 : ℝ) : ℂ) * (d0 + (d1 - star c0 * d0 ^ 2))) * star phase
          = (r : ℂ) * (phase * star phase) +
              ((1 - r ^ 2 : ℝ) : ℂ) * (d0 * star phase + d1 * star phase -
                (r : ℂ) * (d0 * star phase) ^ 2) := by
            rw [hc0_star, hc0_eq]; ring
        _ = ((r : ℂ) + ((1 - r ^ 2 : ℝ) : ℂ) * (u - (r : ℂ) * u ^ 2)) +
              ((1 - r ^ 2 : ℝ) : ℂ) * (d1 * star phase) := by
            rw [mul_comm phase (star phase), hstar_ph, mul_one, ← hu_def]; ring
    have hnorm_eq : ‖c0 + ((1 - r ^ 2 : ℝ) : ℂ) * (d0 + (d1 - star c0 * d0 ^ 2))‖ =
        ‖((r : ℂ) + ((1 - r ^ 2 : ℝ) : ℂ) * (u - (r : ℂ) * u ^ 2)) +
          ((1 - r ^ 2 : ℝ) : ℂ) * (d1 * star phase)‖ := by
      rw [← hmul, norm_mul, norm_star, hph_norm, mul_one]
    rw [hnorm_eq]
    have htri := norm_add_le ((r : ℂ) + ((1 - r ^ 2 : ℝ) : ℂ) * (u - (r : ℂ) * u ^ 2))
      (((1 - r ^ 2 : ℝ) : ℂ) * (d1 * star phase))
    have h2 : ‖((1 - r ^ 2 : ℝ) : ℂ) * (d1 * star phase)‖ ≤ (1 - r ^ 2) * (1 - ‖u‖ ^ 2) := by
      rw [norm_mul, norm_mul, norm_star, hph_norm, mul_one, Complex.norm_real,
        Real.norm_of_nonneg (by nlinarith : 0 ≤ 1 - r ^ 2), hu_norm]
      exact mul_le_mul_of_nonneg_left hd1 (by nlinarith)
    have h3 := landau_two_real_bound hr_pos.le hc0 (by rw [hu_norm]; exact hd0)
    linarith

/-! ### Part 2: Schur transform on the unit disk -/

private lemma isOpen_disk : IsOpen disk := isOpen_lt continuous_norm continuous_const

private lemma zero_mem_disk : (0 : ℂ) ∈ disk := by simp [disk]

private lemma schur_step {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f disk)
    (hbound : ∀ z ∈ disk, ‖f z‖ ≤ 1) (h0 : ‖f 0‖ < 1) :
    let g : ℂ → ℂ := fun z => dslope f 0 z / (1 - star (f 0) * f z)
    DifferentiableOn ℂ g disk ∧ ∀ z ∈ disk, ‖g z‖ ≤ 1 := by
  intro g
  have hden_ne : ∀ z ∈ disk, 1 - star (f 0) * f z ≠ 0 := by
    intro z hz
    have h1 : ‖star (f 0) * f z‖ < 1 := by
      rw [norm_mul, norm_star]
      calc ‖f 0‖ * ‖f z‖ ≤ ‖f 0‖ * 1 := mul_le_mul_of_nonneg_left (hbound z hz) (norm_nonneg _)
        _ < 1 := by linarith
    intro heq
    have : star (f 0) * f z = 1 := by linear_combination -heq
    rw [this, norm_one] at h1
    exact lt_irrefl 1 h1
  have hdiff_dslope : DifferentiableOn ℂ (dslope f 0) disk :=
    (Complex.differentiableOn_dslope (isOpen_disk.mem_nhds zero_mem_disk)).mpr hf
  have hdiff_g : DifferentiableOn ℂ g disk := by
    refine hdiff_dslope.div ?_ hden_ne
    exact (differentiableOn_const 1).sub ((differentiableOn_const _).mul hf)
  refine ⟨hdiff_g, ?_⟩
  intro z hz
  have hle_inv : ∀ r : ℝ, ‖z‖ < r → r < 1 → ‖g z‖ ≤ 1 / r := by
    intro r hzr hr1
    have hr0 : 0 < r := lt_of_le_of_lt (norm_nonneg z) hzr
    have hsub : Metric.closedBall (0 : ℂ) r ⊆ disk := by
      intro w hw
      simp only [Metric.mem_closedBall, dist_zero_right] at hw
      simp only [disk, Set.mem_setOf_eq]
      linarith
    have hdg : DiffContOnCl ℂ g (Metric.ball 0 r) := by
      refine ⟨hdiff_g.mono (Metric.ball_subset_closedBall.trans hsub), ?_⟩
      rw [closure_ball (0 : ℂ) hr0.ne']
      exact (hdiff_g.mono hsub).continuousOn
    have hfront : ∀ w ∈ frontier (Metric.ball (0 : ℂ) r), ‖g w‖ ≤ 1 / r := by
      intro w hw
      rw [frontier_ball (0 : ℂ) hr0.ne', Metric.mem_sphere, dist_zero_right] at hw
      have hw_ne : w ≠ 0 := by
        intro hweq; rw [hweq, norm_zero] at hw; linarith
      have hw_disk : w ∈ disk := by simp [disk, hw, hr1]
      have hgw : g w = ((f w - f 0) / (1 - star (f 0) * f w)) / w := by
        simp only [g, dslope_of_ne _ hw_ne, slope_def_field, sub_zero]
        ring
      rw [hgw, norm_div, hw]
      exact div_le_div_of_nonneg_right (mobius_norm_le_one h0 (hbound w hw_disk)) hr0.le
    exact Complex.norm_le_of_forall_mem_frontier_norm_le (Metric.isBounded_ball) hdg hfront
      (by rw [closure_ball (0 : ℂ) hr0.ne']; simp [Metric.mem_closedBall, hzr.le])
  by_contra hgt
  push_neg at hgt
  have hgz_pos : 0 < ‖g z‖ := by linarith
  have hinv_lt : 1 / ‖g z‖ < 1 := by rw [div_lt_one hgz_pos]; exact hgt
  have hz_lt : ‖z‖ < 1 := hz
  set m : ℝ := max ‖z‖ (1 / ‖g z‖)
  have hm_lt : m < 1 := max_lt hz_lt hinv_lt
  set r : ℝ := (m + 1) / 2 with hr_def
  have hzr : ‖z‖ < r := by
    have : ‖z‖ ≤ m := le_max_left _ _
    linarith
  have hr1 : r < 1 := by linarith
  have hinvr : 1 / ‖g z‖ < r := by
    have : 1 / ‖g z‖ ≤ m := le_max_right _ _
    linarith
  have hle := hle_inv r hzr hr1
  have hr_pos : 0 < r := lt_of_le_of_lt (norm_nonneg z) hzr
  have : 1 < ‖g z‖ * r := by
    rwa [div_lt_iff₀ hgz_pos, mul_comm] at hinvr
  have : ‖g z‖ * r ≤ 1 := by
    rwa [le_div_iff₀ hr_pos] at hle
  linarith

private lemma eq_const_of_norm_zero_eq_one {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f disk)
    (hbound : ∀ z ∈ disk, ‖f z‖ ≤ 1) (h0 : ‖f 0‖ = 1) :
    ∀ z ∈ disk, f z = f 0 := by
  have hconn : IsPreconnected disk := by
    have : disk = Metric.ball (0 : ℂ) 1 := by ext z; simp [disk, Metric.mem_ball]
    rw [this]
    exact (convex_ball (0 : ℂ) 1).isPreconnected
  have hmax : IsMaxOn (norm ∘ f) disk 0 := by
    intro z hz
    simp only [Function.comp_apply, h0]
    exact hbound z hz
  exact Complex.eqOn_of_isPreconnected_of_isMaxOn_norm hconn isOpen_disk hf zero_mem_disk hmax

private lemma schur_deriv_bound {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f disk)
    (hbound : ∀ z ∈ disk, ‖f z‖ ≤ 1) :
    ‖deriv f 0‖ ≤ 1 - ‖f 0‖ ^ 2 := by
  have h0_le : ‖f 0‖ ≤ 1 := hbound 0 zero_mem_disk
  by_cases h0_eq : ‖f 0‖ = 1
  · have hconst := eq_const_of_norm_zero_eq_one hf hbound h0_eq
    have hderiv : deriv f 0 = 0 := by
      have hev : f =ᶠ[𝓝 (0 : ℂ)] fun _ => f 0 :=
        Filter.eventually_of_mem (isOpen_disk.mem_nhds zero_mem_disk) hconst
      rw [hev.deriv_eq, deriv_const]
    rw [hderiv, norm_zero, h0_eq]
    norm_num
  · have h0_lt : ‖f 0‖ < 1 := lt_of_le_of_ne h0_le h0_eq
    have hg := (schur_step hf hbound h0_lt).2 0 zero_mem_disk
    simp only [dslope_same] at hg
    have hden : 1 - star (f 0) * f 0 = ((1 - ‖f 0‖ ^ 2 : ℝ) : ℂ) := by
      have := Complex.mul_conj (f 0)
      rw [mul_comm] at this
      simp only [Complex.star_def, this, Complex.normSq_eq_norm_sq, Complex.ofReal_sub,
        Complex.ofReal_one, Complex.ofReal_pow]
    rw [hden, norm_div, Complex.norm_real,
      Real.norm_of_nonneg (by nlinarith [norm_nonneg (f 0)] : 0 ≤ 1 - ‖f 0‖ ^ 2),
      div_le_one (by nlinarith [norm_nonneg (f 0)] : 0 < 1 - ‖f 0‖ ^ 2)] at hg
    exact hg

private lemma hasSum_power_shift {a : ℕ → ℂ} {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g disk)
    (hsum : ∀ z ∈ disk, HasSum (fun n => a n * z ^ n) (g z)) :
    g 0 = a 0 ∧ ∀ z ∈ disk, HasSum (fun n => a (n + 1) * z ^ n) (dslope g 0 z) := by
  have ha0 : g 0 = a 0 := by
    have h0 := hsum 0 zero_mem_disk
    have heq : (fun n => a n * (0 : ℂ) ^ n) = fun n => if n = 0 then a 0 else 0 := by
      ext n; cases n <;> simp
    rw [heq] at h0
    exact ((hasSum_ite_eq 0 (a 0)).unique h0).symm
  have hne : ∀ z ∈ disk, z ≠ 0 → HasSum (fun n => a (n + 1) * z ^ n) (dslope g 0 z) := by
    intro z hz hzne
    have h1 := hsum z hz
    rw [← hasSum_nat_add_iff' 1] at h1
    simp only [Finset.sum_range_one, pow_zero, mul_one] at h1
    have h2 : HasSum (fun n => (a (n + 1) * z ^ (n + 1)) / z) ((g z - a 0) / z) := by
      simpa only [div_eq_mul_inv] using h1.mul_right z⁻¹
    have heq : (fun n => (a (n + 1) * z ^ (n + 1)) / z) = fun n => a (n + 1) * z ^ n := by
      ext n; rw [pow_succ, ← mul_assoc, mul_div_cancel_right₀ _ hzne]
    rw [heq, ← ha0] at h2
    simpa [dslope_of_ne _ hzne, slope_def_field] using h2
  have ha1 : dslope g 0 0 = a 1 := by
    -- Extract uniform bound C on ‖a n * (1/2)^n‖
    have hhalf_mem : (1 / 2 : ℂ) ∈ disk := by simp [disk]; norm_num
    have hsumm : Summable (fun n => a n * (1 / 2 : ℂ) ^ n) := (hsum _ hhalf_mem).summable
    have hbdd : ∃ C : ℝ, 0 ≤ C ∧ ∀ n, ‖a n * (1 / 2 : ℂ) ^ n‖ ≤ C := by
      have hlim : Filter.Tendsto (fun n => ‖a n * (1 / 2 : ℂ) ^ n‖) Filter.atTop (𝓝 0) :=
        by simpa using hsumm.tendsto_atTop_zero.norm
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim 1 zero_lt_one
      let S := (Finset.range (N + 1)).image (fun n => ‖a n * (1 / 2 : ℂ) ^ n‖)
      have hSne : S.Nonempty := ⟨‖a 0 * (1 / 2 : ℂ) ^ 0‖, Finset.mem_image.mpr ⟨0, by simp, rfl⟩⟩
      refine ⟨max 1 (S.max' hSne), by positivity, ?_⟩
      intro n
      by_cases hn : n ≤ N
      · have hmem : ‖a n * (1 / 2 : ℂ) ^ n‖ ∈ S :=
          Finset.mem_image.mpr ⟨n, Finset.mem_range.mpr (by omega), rfl⟩
        exact le_trans (Finset.le_max' S _ hmem) (le_max_right _ _)
      · have := hN n (by omega)
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at this
        exact le_trans this.le (le_max_left _ _)
    obtain ⟨C, hC0, hC⟩ := hbdd
    -- Show dslope g 0 z → a 1 as z → 0 along 𝓝[≠] 0
    have hbound_tail : ∀ z : ℂ, 0 < ‖z‖ → ‖z‖ ≤ 1 / 4 →
        ‖dslope g 0 z - a 1‖ ≤ 8 * C * ‖z‖ := by
      intro z hzpos hzle
      have hzne : z ≠ 0 := norm_pos_iff.mp hzpos
      have hzdisk : z ∈ disk := by simp [disk]; linarith
      have hs1 := hne z hzdisk hzne
      rw [← hasSum_nat_add_iff' 1] at hs1
      simp only [Finset.sum_range_one, pow_zero, mul_one] at hs1
      have hterm : ∀ n, ‖a (n + 2) * z ^ (n + 1)‖ ≤ (4 * C * ‖z‖) * (1 / 2 : ℝ) ^ n := by
        intro n
        have hcn := hC (n + 2)
        rw [norm_mul, norm_pow] at hcn ⊢
        have hhalf : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
        rw [hhalf] at hcn
        have han : ‖a (n + 2)‖ ≤ C * 2 ^ (n + 2) := by
          have h12 : (1 / 2 : ℝ) ^ (n + 2) * 2 ^ (n + 2) = 1 := by
            rw [← mul_pow]; norm_num
          calc ‖a (n + 2)‖ = ‖a (n + 2)‖ * ((1 / 2 : ℝ) ^ (n + 2) * 2 ^ (n + 2)) := by rw [h12, mul_one]
            _ = (‖a (n + 2)‖ * (1 / 2 : ℝ) ^ (n + 2)) * 2 ^ (n + 2) := by ring
            _ ≤ C * 2 ^ (n + 2) := mul_le_mul_of_nonneg_right hcn (by positivity)
        have hzpow : ‖z‖ ^ (n + 1) ≤ ‖z‖ * (1 / 4 : ℝ) ^ n := by
          rw [pow_succ']
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg z) hzle n) (norm_nonneg z)
        have h24 : (2 : ℝ) ^ n * (1 / 4 : ℝ) ^ n = (1 / 2 : ℝ) ^ n := by
          rw [← mul_pow]; norm_num
        calc ‖a (n + 2)‖ * ‖z‖ ^ (n + 1)
            ≤ (C * 2 ^ (n + 2)) * (‖z‖ * (1 / 4 : ℝ) ^ n) :=
              mul_le_mul han hzpow (by positivity) (by positivity)
          _ = (4 * C * ‖z‖) * ((2 : ℝ) ^ n * (1 / 4 : ℝ) ^ n) := by rw [pow_add]; ring
          _ = (4 * C * ‖z‖) * (1 / 2 : ℝ) ^ n := by rw [h24]
      have hgeom : HasSum (fun n : ℕ => (4 * C * ‖z‖) * (1 / 2 : ℝ) ^ n) ((4 * C * ‖z‖) * 2) := by
        have hg := hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
        have : (1 - (1 / 2 : ℝ))⁻¹ = 2 := by norm_num
        rw [this] at hg
        exact hg.mul_left (4 * C * ‖z‖)
      have hle_sum : ‖dslope g 0 z - a 1‖ ≤ (4 * C * ‖z‖) * 2 := by
        rw [← hs1.tsum_eq]
        have hsumm_norm : Summable (fun n => ‖a (n + 2) * z ^ (n + 1)‖) :=
          Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm hgeom.summable
        calc ‖∑' n, a (n + 2) * z ^ (n + 1)‖
            ≤ ∑' n, ‖a (n + 2) * z ^ (n + 1)‖ := norm_tsum_le_tsum_norm hsumm_norm
          _ ≤ ∑' n, (4 * C * ‖z‖) * (1 / 2 : ℝ) ^ n :=
              hsumm_norm.tsum_le_tsum hterm hgeom.summable
          _ = (4 * C * ‖z‖) * 2 := hgeom.tsum_eq
      linarith
    have hdiff_dslope : DifferentiableOn ℂ (dslope g 0) disk :=
      (Complex.differentiableOn_dslope (isOpen_disk.mem_nhds zero_mem_disk)).mpr hg
    have hcont : ContinuousAt (dslope g 0) 0 :=
      (hdiff_dslope.continuousOn.continuousAt (isOpen_disk.mem_nhds zero_mem_disk))
    have htend1 : Filter.Tendsto (dslope g 0) (𝓝[≠] (0 : ℂ)) (𝓝 (dslope g 0 0)) :=
      hcont.tendsto.mono_left nhdsWithin_le_nhds
    have htend2 : Filter.Tendsto (dslope g 0) (𝓝[≠] (0 : ℂ)) (𝓝 (a 1)) := by
      rw [Metric.tendsto_nhdsWithin_nhds]
      intro ε hε
      refine ⟨min (1 / 4) (ε / (8 * C + 1)), lt_min (by norm_num) (by positivity), ?_⟩
      intro z hzne hdist
      rw [dist_zero_right] at hdist
      have hzpos : 0 < ‖z‖ := norm_pos_iff.mpr hzne
      have hzle : ‖z‖ ≤ 1 / 4 := le_trans hdist.le (min_le_left _ _)
      have hzlt : ‖z‖ < ε / (8 * C + 1) := lt_of_lt_of_le hdist (min_le_right _ _)
      rw [dist_eq_norm]
      have hb := hbound_tail z hzpos hzle
      have hpos_den : 0 < 8 * C + 1 := by linarith
      have : (8 * C + 1) * ‖z‖ < ε := by rwa [lt_div_iff₀' hpos_den] at hzlt
      nlinarith
    exact tendsto_nhds_unique htend1 htend2
  refine ⟨ha0, ?_⟩
  intro z hz
  by_cases hzne : z = 0
  · subst hzne
    rw [ha1]
    have heq : (fun n => a (n + 1) * (0 : ℂ) ^ n) = fun n => if n = 0 then a 1 else 0 := by
      ext n; cases n <;> simp
    rw [heq]
    exact hasSum_ite_eq 0 (a 1)
  · exact hne z hz hzne

private lemma admissible_coeff_bounds {c : ℕ → ℂ} (hc : Admissible c) :
    ‖c 0‖ ≤ 1 ∧ ‖c 1‖ ≤ 1 ∧ ‖c 2‖ ≤ 2 ∧ ‖c 0 + c 1 + c 2‖ ≤ 89 / 64 := by
  obtain ⟨f, hf_an, hf⟩ := hc
  have hf_diff : DifferentiableOn ℂ f disk := hf_an.differentiableOn
  have hf_bd : ∀ z ∈ disk, ‖f z‖ ≤ 1 := fun z hz => (hf z hz).1
  have hf_sum : ∀ z ∈ disk, HasSum (fun n => c n * z ^ n) (f z) := fun z hz => (hf z hz).2
  have h1 := hasSum_power_shift hf_diff hf_sum
  have hdiff_d1 : DifferentiableOn ℂ (dslope f 0) disk :=
    (Complex.differentiableOn_dslope (isOpen_disk.mem_nhds zero_mem_disk)).mpr hf_diff
  have h2 := hasSum_power_shift hdiff_d1 h1.2
  have hc0 : f 0 = c 0 := h1.1
  have hc1 : deriv f 0 = c 1 := by simpa [dslope_same] using h2.1
  have hc2 : deriv (dslope f 0) 0 = c 2 := by
    have hdiff_d2 : DifferentiableOn ℂ (dslope (dslope f 0) 0) disk :=
      (Complex.differentiableOn_dslope (isOpen_disk.mem_nhds zero_mem_disk)).mpr hdiff_d1
    have h3 := hasSum_power_shift hdiff_d2 h2.2
    simpa [dslope_same] using h3.1
  have hnorm_c0 : ‖c 0‖ ≤ 1 := by rw [← hc0]; exact hf_bd 0 zero_mem_disk
  by_cases hc0_eq : ‖c 0‖ = 1
  · have hconst := eq_const_of_norm_zero_eq_one hf_diff hf_bd (by rw [hc0]; exact hc0_eq)
    have hfv : f =ᶠ[𝓝 (0 : ℂ)] fun _ => f 0 :=
      Filter.eventually_of_mem (isOpen_disk.mem_nhds zero_mem_disk) hconst
    have hc1_zero : c 1 = 0 := by rw [← hc1, hfv.deriv_eq, deriv_const]
    have hdslope_zero : dslope f 0 =ᶠ[𝓝 (0 : ℂ)] fun _ => 0 := by
      filter_upwards [isOpen_disk.mem_nhds zero_mem_disk] with z hz
      by_cases hzne : z = 0
      · subst hzne; rw [dslope_same, hc1, hc1_zero]
      · rw [dslope_of_ne _ hzne, slope_def_field, hconst z hz, sub_self, zero_div]
    have hc2_zero : c 2 = 0 := by rw [← hc2, hdslope_zero.deriv_eq, deriv_const]
    refine ⟨hnorm_c0, ?_, ?_, ?_⟩ <;> simp [hc1_zero, hc2_zero, hc0_eq] <;> norm_num
  · have hc0_lt : ‖f 0‖ < 1 := by rw [hc0]; exact lt_of_le_of_ne hnorm_c0 hc0_eq
    have hschur := schur_step hf_diff hf_bd hc0_lt
    set g : ℂ → ℂ := fun z => dslope f 0 z / (1 - star (f 0) * f z)
    have hg_diff : DifferentiableOn ℂ g disk := hschur.1
    have hg_bd : ∀ z ∈ disk, ‖g z‖ ≤ 1 := hschur.2
    set d0 : ℂ := g 0
    set d1 : ℂ := deriv g 0
    have hd0_le : ‖d0‖ ≤ 1 := hg_bd 0 zero_mem_disk
    have hd1_le : ‖d1‖ ≤ 1 - ‖d0‖ ^ 2 := schur_deriv_bound hg_diff hg_bd
    set t : ℝ := 1 - ‖c 0‖ ^ 2 with ht_def
    have hc0_lt' : ‖c 0‖ < 1 := by rwa [← hc0]
    have ht_pos : 0 < t := by rw [ht_def]; nlinarith [norm_nonneg (c 0)]
    have hden0 : 1 - star (f 0) * f 0 = (t : ℂ) := by
      rw [hc0]
      have := Complex.mul_conj (c 0)
      rw [mul_comm] at this
      simp only [t, Complex.star_def, this, Complex.normSq_eq_norm_sq, Complex.ofReal_sub,
        Complex.ofReal_one, Complex.ofReal_pow]
    have ht_ne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht_pos.ne'
    have hd0_eq : c 1 = (t : ℂ) * d0 := by
      have : d0 = c 1 / (t : ℂ) := by
        simp only [d0, g, dslope_same, hc1, hden0]
      rw [this, mul_div_cancel₀ _ ht_ne]
    -- Compute deriv g 0 via HasDerivAt.div
    have hderiv_f : HasDerivAt f (c 1) 0 := by
      rw [← hc1]; exact (hf_diff.differentiableAt (isOpen_disk.mem_nhds zero_mem_disk)).hasDerivAt
    have hderiv_d1 : HasDerivAt (dslope f 0) (c 2) 0 := by
      rw [← hc2]; exact (hdiff_d1.differentiableAt (isOpen_disk.mem_nhds zero_mem_disk)).hasDerivAt
    have hderiv_den : HasDerivAt (fun z => 1 - star (f 0) * f z) (-(star (c 0) * c 1)) 0 := by
      rw [← hc0]
      exact (hderiv_f.const_mul (star (f 0))).const_sub (1 : ℂ)
    have hderiv_g : HasDerivAt g
        ((c 2 * (t : ℂ) - c 1 * (-(star (c 0) * c 1))) / (t : ℂ) ^ 2) 0 := by
      have hdiv := hderiv_d1.div hderiv_den (by rw [hden0]; exact ht_ne)
      rw [dslope_same, hc1, hden0] at hdiv
      exact hdiv
    have hd1_eq : d1 = (c 2 * (t : ℂ) + star (c 0) * c 1 ^ 2) / (t : ℂ) ^ 2 := by
      have := hderiv_g.deriv
      rw [show d1 = deriv g 0 from rfl, this]
      ring
    have hc2_eq : c 2 = (t : ℂ) * (d1 - star (c 0) * d0 ^ 2) := by
      have h1' : d1 * (t : ℂ) ^ 2 = c 2 * (t : ℂ) + star (c 0) * c 1 ^ 2 := by
        rw [hd1_eq, div_mul_cancel₀ _ (pow_ne_zero 2 ht_ne)]
      rw [hd0_eq] at h1'
      apply mul_right_cancel₀ ht_ne
      linear_combination -h1'
    have hsum_eq : c 0 + c 1 + c 2 =
        c 0 + ((1 - ‖c 0‖ ^ 2 : ℝ) : ℂ) * (d0 + (d1 - star (c 0) * d0 ^ 2)) := by
      rw [hd0_eq, hc2_eq]; ring
    refine ⟨hnorm_c0, ?_, ?_, ?_⟩
    · rw [hd0_eq, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht_pos.le]
      nlinarith [norm_nonneg (c 0), norm_nonneg d0]
    · rw [hc2_eq, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht_pos.le]
      have htri : ‖d1 - star (c 0) * d0 ^ 2‖ ≤ ‖d1‖ + ‖star (c 0) * d0 ^ 2‖ := norm_sub_le _ _
      rw [norm_mul, norm_star, norm_pow] at htri
      have : ‖d1 - star (c 0) * d0 ^ 2‖ ≤ 2 := by
        nlinarith [norm_nonneg (c 0), norm_nonneg d0, sq_nonneg ‖d0‖]
      nlinarith [norm_nonneg (c 0)]
    · rw [hsum_eq]
      exact landau_two_complex_bound hnorm_c0 hd0_le hd1_le

private lemma admissible_scale {c : ℕ → ℂ} (hc : Admissible c) {z : ℂ} (hz : z ∈ disk) :
    Admissible (fun n => c n * z ^ n) := by
  obtain ⟨f, hf_an, hf⟩ := hc
  refine ⟨fun w => f (z * w), ?_, ?_⟩
  · intro w hw
    have hzw : z * w ∈ disk := by
      simp only [disk, Set.mem_setOf_eq, norm_mul] at hz hw ⊢
      have : ‖z‖ * ‖w‖ ≤ ‖z‖ * 1 := mul_le_mul_of_nonneg_left hw.le (norm_nonneg z)
      linarith
    exact (hf_an (z * w) hzw).comp (analyticAt_const.mul analyticAt_id)
  · intro w hw
    have hzw : z * w ∈ disk := by
      simp only [disk, Set.mem_setOf_eq, norm_mul] at hz hw ⊢
      have : ‖z‖ * ‖w‖ ≤ ‖z‖ * 1 := mul_le_mul_of_nonneg_left hw.le (norm_nonneg z)
      linarith
    refine ⟨(hf (z * w) hzw).1, ?_⟩
    have hsum := (hf (z * w) hzw).2
    convert hsum using 1
    ext n; rw [mul_pow]; ring

private lemma truncNorm_five_halves_le : truncNorm (5 / 2) ≤ 89 / 64 := by
  have hfloor : ⌊(5 / 2 : ℝ)⌋₊ = 2 := by
    rw [Nat.floor_eq_iff (by norm_num)]
    norm_num
  have hne : {r : ℝ | ∃ (c : ℕ → ℂ) (z : ℂ),
      Admissible c ∧ z ∈ disk ∧ r = ‖trunc (5 / 2) c z‖}.Nonempty := by
    refine ⟨0, fun _ => 0, 0, ?_, zero_mem_disk, ?_⟩
    · refine ⟨fun _ => 0, analyticOnNhd_const, fun z _ => ⟨by simp, by simpa using hasSum_zero⟩⟩
    · simp [trunc]
  refine csSup_le hne ?_
  rintro r ⟨c, z, hc, hz, rfl⟩
  have htrunc : trunc (5 / 2) c z = c 0 + c 1 * z + c 2 * z ^ 2 := by
    simp [trunc, hfloor, Finset.sum_range_succ]
  rw [htrunc]
  have hsc := admissible_scale hc hz
  have hbd := (admissible_coeff_bounds hsc).2.2.2
  simpa using hbd

/-! ### Part 3: Bidisk upper bound (`BddAbove`) and Blaschke witness -/

private lemma admissible2_bddAbove :
    BddAbove {r : ℝ | ∃ (c : ℕ × ℕ → ℂ) (p : ℂ × ℂ),
      Admissible₂ c ∧ p ∈ bidisk ∧ r = ‖trunc₂ 1 (3 / 2) (5 / 2) c p‖} := by
  have hfloor : ⌊(5 / 2 : ℝ)⌋₊ = 2 := by
    rw [Nat.floor_eq_iff (by norm_num)]; norm_num
  have hfilt : ((Finset.range (⌊(5 / 2 : ℝ)⌋₊ + 1) ×ˢ Finset.range (⌊(5 / 2 : ℝ)⌋₊ + 1)).filter
      (fun mn : ℕ × ℕ => (1 : ℝ) * mn.1 + (3 / 2 : ℝ) * mn.2 ≤ 5 / 2)) =
      {(0, 0), (1, 0), (2, 0), (0, 1), (1, 1)} := by
    rw [hfloor]
    ext ⟨m, n⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_insert,
      Finset.mem_singleton, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨hm, hn⟩, hle⟩
      interval_cases m <;> interval_cases n <;> (try norm_num at hle) <;> norm_num
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> norm_num
  refine ⟨11, ?_⟩
  rintro r ⟨c, p, ⟨f, hf_an, hf⟩, hp, rfl⟩
  have htrunc : trunc₂ 1 (3 / 2) (5 / 2) c p =
      c (0, 0) + c (1, 0) * p.1 + c (2, 0) * p.1 ^ 2 +
        c (0, 1) * p.2 + c (1, 1) * p.1 * p.2 := by
    simp only [trunc₂, hfilt, Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton,
      Prod.mk.injEq, OfNat.zero_ne_ofNat, OfNat.one_ne_ofNat, Nat.reduceEqDiff, and_false,
      false_and, or_self, not_false_eq_true, Finset.sum_singleton, pow_zero, pow_one, mul_one]
    ring
  -- Slice 1: w = 0 gives Admissible (fun m => c (m, 0))
  have hslice1 : Admissible (fun m => c (m, 0)) := by
    refine ⟨fun z => f (z, 0), ?_, ?_⟩
    · intro z hz
      exact AnalyticAt.comp (f := fun x : ℂ => (x, (0 : ℂ))) (hf_an (z, 0) ⟨hz, zero_mem_disk⟩) (by fun_prop)
    · intro z hz
      refine ⟨(hf (z, 0) ⟨hz, zero_mem_disk⟩).1, ?_⟩
      have hsum := (hf (z, 0) ⟨hz, zero_mem_disk⟩).2
      have hinj : Function.Injective (fun m : ℕ => (m, 0)) := fun a b h => by simpa using h
      have hsum' : HasSum ((fun mn : ℕ × ℕ => c mn * z ^ mn.1 * (0 : ℂ) ^ mn.2) ∘ fun m : ℕ => (m, 0)) (f (z, 0)) :=
        (hinj.hasSum_iff (fun mn hmn => by
          simp only [Set.mem_range, not_exists] at hmn
          have hne : mn.2 ≠ 0 := fun h => hmn mn.1 (Prod.ext rfl h.symm)
          simp [zero_pow hne])).mpr hsum
      convert hsum' using 1; ext m; simp
  -- Slice 2: z = 0 gives Admissible (fun n => c (0, n))
  have hslice2 : Admissible (fun n => c (0, n)) := by
    refine ⟨fun w => f (0, w), ?_, ?_⟩
    · intro w hw
      exact (hf_an (0, w) ⟨zero_mem_disk, hw⟩).comp (by fun_prop : AnalyticAt ℂ (fun w : ℂ => ((0 : ℂ), w)) w)
    · intro w hw
      refine ⟨(hf (0, w) ⟨zero_mem_disk, hw⟩).1, ?_⟩
      have hsum := (hf (0, w) ⟨zero_mem_disk, hw⟩).2
      have hinj : Function.Injective (fun n : ℕ => (0, n)) := fun a b h => by simpa using h
      have hsum' : HasSum ((fun mn : ℕ × ℕ => c mn * (0 : ℂ) ^ mn.1 * w ^ mn.2) ∘ fun n : ℕ => (0, n)) (f (0, w)) :=
        (hinj.hasSum_iff (fun mn hmn => by
          simp only [Set.mem_range, not_exists] at hmn
          have hne : mn.1 ≠ 0 := fun h => hmn mn.2 (Prod.ext h.symm rfl)
          simp [zero_pow hne])).mpr hsum
      convert hsum' using 1; ext m; simp
  -- Slice 3: diagonal z = w gives Admissible (fun k => ∑ j ∈ range (k+1), c (j, k - j))
  have hslice3 : Admissible (fun k => ∑ j ∈ Finset.range (k + 1), c (j, k - j)) := by
    refine ⟨fun z => f (z, z), ?_, ?_⟩
    · intro z hz
      exact AnalyticAt.comp (f := fun x : ℂ => (x, x)) (hf_an (z, z) ⟨hz, hz⟩) (by fun_prop)
    · intro z hz
      refine ⟨(hf (z, z) ⟨hz, hz⟩).1, ?_⟩
      have hsum := (hf (z, z) ⟨hz, hz⟩).2
      let e : (Σ k : ℕ, Fin (k + 1)) ≃ ℕ × ℕ :=
        { toFun := fun p => (p.2.1, p.1 - p.2.1)
          invFun := fun mn => ⟨mn.1 + mn.2, ⟨mn.1, by omega⟩⟩
          left_inv := fun ⟨k, ⟨j, hj⟩⟩ => by
            refine Sigma.ext (by dsimp; omega) ?_
            exact (Fin.heq_ext_iff (by dsimp; omega)).mpr rfl
          right_inv := fun ⟨m, n⟩ => by ext <;> simp }
      have hsum_sig : HasSum (fun p : Σ k : ℕ, Fin (k + 1) =>
          c (e p) * z ^ (e p).1 * z ^ (e p).2) (f (z, z)) :=
        e.hasSum_iff.mpr hsum
      exact hsum_sig.sigma (fun k => by
          have heq : (fun j : Fin (k + 1) => c (e ⟨k, j⟩) * z ^ (e ⟨k, j⟩).1 * z ^ (e ⟨k, j⟩).2) =
              fun j : Fin (k + 1) => c (j.1, k - j.1) * z ^ k := by
            ext j
            simp only [e, Equiv.coe_fn_mk, mul_assoc, ← pow_add]
            congr 2; omega
          rw [heq, Finset.sum_mul, ← Fin.sum_univ_eq_sum_range]
          exact hasSum_fintype _)
  have hb1 := admissible_coeff_bounds hslice1
  have hb2 := admissible_coeff_bounds hslice2
  have hb3 := admissible_coeff_bounds hslice3
  have hc11 : ‖c (1, 1)‖ ≤ 6 := by
    have hdiag2 : (∑ j ∈ Finset.range 3, c (j, 2 - j)) = c (0, 2) + c (1, 1) + c (2, 0) := by
      simp [Finset.sum_range_succ]
    have h2bd : ‖c (0, 2) + c (1, 1) + c (2, 0)‖ ≤ 2 := by
      rw [← hdiag2]; exact hb3.2.2.1
    have htri : ‖c (1, 1)‖ ≤ ‖c (0, 2) + c (1, 1) + c (2, 0)‖ + ‖c (0, 2)‖ + ‖c (2, 0)‖ := by
      calc ‖c (1, 1)‖ = ‖(c (0, 2) + c (1, 1) + c (2, 0)) - c (0, 2) - c (2, 0)‖ := by congr 1; ring
        _ ≤ ‖(c (0, 2) + c (1, 1) + c (2, 0)) - c (0, 2)‖ + ‖c (2, 0)‖ := norm_sub_le _ _
        _ ≤ ‖c (0, 2) + c (1, 1) + c (2, 0)‖ + ‖c (0, 2)‖ + ‖c (2, 0)‖ := by
            linarith [norm_sub_le (c (0, 2) + c (1, 1) + c (2, 0)) (c (0, 2))]
    linarith [hb1.2.2.1, hb2.2.2.1]
  have hp1 : ‖p.1‖ < 1 := hp.1
  have hp2 : ‖p.2‖ < 1 := hp.2
  rw [htrunc]
  have h1 : ‖c (0, 0) + c (1, 0) * p.1 + c (2, 0) * p.1 ^ 2 + c (0, 1) * p.2 +
      c (1, 1) * p.1 * p.2‖ ≤
      ‖c (0, 0)‖ + ‖c (1, 0)‖ * ‖p.1‖ + ‖c (2, 0)‖ * ‖p.1‖ ^ 2 +
        ‖c (0, 1)‖ * ‖p.2‖ + ‖c (1, 1)‖ * ‖p.1‖ * ‖p.2‖ := by
    calc _ ≤ ‖c (0, 0) + c (1, 0) * p.1 + c (2, 0) * p.1 ^ 2 + c (0, 1) * p.2‖ +
          ‖c (1, 1) * p.1 * p.2‖ := norm_add_le _ _
      _ ≤ ‖c (0, 0) + c (1, 0) * p.1 + c (2, 0) * p.1 ^ 2‖ + ‖c (0, 1) * p.2‖ +
          ‖c (1, 1) * p.1 * p.2‖ := by linarith [norm_add_le (c (0, 0) + c (1, 0) * p.1 + c (2, 0) * p.1 ^ 2) (c (0, 1) * p.2)]
      _ ≤ ‖c (0, 0) + c (1, 0) * p.1‖ + ‖c (2, 0) * p.1 ^ 2‖ + ‖c (0, 1) * p.2‖ +
          ‖c (1, 1) * p.1 * p.2‖ := by linarith [norm_add_le (c (0, 0) + c (1, 0) * p.1) (c (2, 0) * p.1 ^ 2)]
      _ ≤ ‖c (0, 0)‖ + ‖c (1, 0) * p.1‖ + ‖c (2, 0) * p.1 ^ 2‖ + ‖c (0, 1) * p.2‖ +
          ‖c (1, 1) * p.1 * p.2‖ := by linarith [norm_add_le (c (0, 0)) (c (1, 0) * p.1)]
      _ = _ := by simp only [norm_mul, norm_pow]
  have hp12 : ‖p.1‖ * ‖p.2‖ ≤ 1 := mul_le_one₀ hp1.le (norm_nonneg _) hp2.le
  have hp1sq : ‖p.1‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg p.1]
  have hterm1 : ‖c (1, 0)‖ * ‖p.1‖ ≤ 1 := by nlinarith [norm_nonneg (c (1, 0)), norm_nonneg p.1, hb1.2.1]
  have hterm2 : ‖c (2, 0)‖ * ‖p.1‖ ^ 2 ≤ 2 := by nlinarith [norm_nonneg (c (2, 0)), hb1.2.2.1]
  have hterm3 : ‖c (0, 1)‖ * ‖p.2‖ ≤ 1 := by nlinarith [norm_nonneg (c (0, 1)), norm_nonneg p.2, hb2.2.1]
  have hterm4 : ‖c (1, 1)‖ * ‖p.1‖ * ‖p.2‖ ≤ 6 := by
    have : ‖c (1, 1)‖ * (‖p.1‖ * ‖p.2‖) ≤ 6 * 1 := by nlinarith [norm_nonneg (c (1, 1)), mul_nonneg (norm_nonneg p.1) (norm_nonneg p.2)]
    linarith
  linarith [hb1.1]

/-! ### Part 4: Explicit Blaschke product witness for `truncNorm₂ 1 (3/2) (5/2) > 89/64` -/

private noncomputable def blaschkeCoeff (t : ℝ) : ℕ → ℂ
  | 0 => (t : ℂ)
  | k + 1 => ((1 - t ^ 2 : ℝ) : ℂ) * (-(t : ℂ)) ^ k

private lemma blaschke_hasSum {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) {z : ℂ} (hz : z ∈ disk) :
    HasSum (fun m => blaschkeCoeff t m * z ^ m) (((t : ℂ) + z) / (1 + (t : ℂ) * z)) ∧
    Summable (fun m => ‖blaschkeCoeff t m * z ^ m‖) := by
  have htz : ‖-(t : ℂ) * z‖ < 1 := by
    rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg ht0]
    have hz1 : ‖z‖ < 1 := hz
    nlinarith [norm_nonneg z]
  have hden : (1 : ℂ) + (t : ℂ) * z ≠ 0 := by
    intro h
    have : -(t : ℂ) * z = 1 := by linear_combination -h
    rw [this, norm_one] at htz
    exact lt_irrefl 1 htz
  have hgeom := hasSum_geometric_of_norm_lt_one htz
  have hgeom' : HasSum (fun k => ((1 - t ^ 2 : ℝ) : ℂ) * z * (-(t : ℂ) * z) ^ k)
      (((1 - t ^ 2 : ℝ) : ℂ) * z * (1 - (-(t : ℂ) * z))⁻¹) :=
    hgeom.mul_left (((1 - t ^ 2 : ℝ) : ℂ) * z)
  have hshift : HasSum (fun m => blaschkeCoeff t m * z ^ m)
      ((t : ℂ) + ((1 - t ^ 2 : ℝ) : ℂ) * z * (1 - (-(t : ℂ) * z))⁻¹) := by
    rw [← hasSum_nat_add_iff' 1]
    simp only [Finset.sum_range_one, pow_zero, mul_one, blaschkeCoeff, add_sub_cancel_left]
    have heq : (fun k : ℕ => ((1 - t ^ 2 : ℝ) : ℂ) * z * (-(t : ℂ) * z) ^ k) =
        (fun k : ℕ => ((1 - t ^ 2 : ℝ) : ℂ) * (-(t : ℂ)) ^ k * z ^ (k + 1)) := by
      ext k; rw [pow_succ', mul_pow]; ring
    rwa [← heq]
  have hval : (t : ℂ) + ((1 - t ^ 2 : ℝ) : ℂ) * z * (1 - (-(t : ℂ) * z))⁻¹ =
      ((t : ℂ) + z) / (1 + (t : ℂ) * z) := by
    have hneg : (1 : ℂ) - -(t : ℂ) * z = 1 + (t : ℂ) * z := by ring
    rw [hneg, ← div_eq_mul_inv]
    field_simp [hden]
    push_cast
    ring
  rw [hval] at hshift
  refine ⟨hshift, ?_⟩
  rw [← summable_nat_add_iff 1]
  have hgeom_n := summable_geometric_of_lt_one (norm_nonneg (-(t : ℂ) * z)) htz
  have hgeom_n' := hgeom_n.mul_left ‖((1 - t ^ 2 : ℝ) : ℂ) * z‖
  refine hgeom_n'.congr (fun k => ?_)
  simp only [blaschkeCoeff, pow_succ', norm_mul, norm_pow]
  ring

private lemma blaschke_norm_le_one {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) {z : ℂ} (hz : z ∈ disk) :
    ‖((t : ℂ) + z) / (1 + (t : ℂ) * z)‖ ≤ 1 := by
  have h := mobius_norm_le_one (a := -(t : ℂ)) (b := z)
    (by rw [norm_neg, Complex.norm_real, Real.norm_of_nonneg ht0]; exact ht1) (le_of_lt hz)
  have heq : (z - -(t : ℂ)) / (1 - star (-(t : ℂ)) * z) = ((t : ℂ) + z) / (1 + (t : ℂ) * z) := by
    simp only [sub_neg_eq_add, star_neg, Complex.star_def, Complex.conj_ofReal, neg_mul,
      sub_neg_eq_add, add_comm]
  rwa [heq] at h

private lemma blaschke_prod_admissible :
    Admissible₂ (fun mn => blaschkeCoeff (1 / 2) mn.1 * blaschkeCoeff (7 / 20) mn.2) := by
  refine ⟨fun p => (((1 / 2 : ℝ) : ℂ) + p.1) / (1 + ((1 / 2 : ℝ) : ℂ) * p.1) *
      ((((7 / 20 : ℝ) : ℂ) + p.2) / (1 + ((7 / 20 : ℝ) : ℂ) * p.2)), ?_, ?_⟩
  · intro p hp
    have hd1 : (1 : ℂ) + ((1 / 2 : ℝ) : ℂ) * p.1 ≠ 0 := by
      intro h
      have h1 : ‖((1 / 2 : ℝ) : ℂ) * p.1‖ < 1 := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
        have : ‖p.1‖ < 1 := hp.1
        linarith
      have : ((1 / 2 : ℝ) : ℂ) * p.1 = -1 := by linear_combination h
      rw [this, norm_neg, norm_one] at h1
      exact lt_irrefl 1 h1
    have hd2 : (1 : ℂ) + ((7 / 20 : ℝ) : ℂ) * p.2 ≠ 0 := by
      intro h
      have h1 : ‖((7 / 20 : ℝ) : ℂ) * p.2‖ < 1 := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
        have : ‖p.2‖ < 1 := hp.2
        linarith
      have : ((7 / 20 : ℝ) : ℂ) * p.2 = -1 := by linear_combination h
      rw [this, norm_neg, norm_one] at h1
      exact lt_irrefl 1 h1
    refine AnalyticAt.mul ?_ ?_
    · exact (analyticAt_const.add analyticAt_fst).div
        (analyticAt_const.add (analyticAt_const.mul analyticAt_fst)) hd1
    · exact (analyticAt_const.add analyticAt_snd).div
        (analyticAt_const.add (analyticAt_const.mul analyticAt_snd)) hd2
  · intro p hp
    have h1 := blaschke_hasSum (t := 1 / 2) (by norm_num) (by norm_num) hp.1
    have h2 := blaschke_hasSum (t := 7 / 20) (by norm_num) (by norm_num) hp.2
    refine ⟨?_, ?_⟩
    · rw [norm_mul]
      have hb1 := blaschke_norm_le_one (t := 1 / 2) (by norm_num) (by norm_num) hp.1
      have hb2 := blaschke_norm_le_one (t := 7 / 20) (by norm_num) (by norm_num) hp.2
      exact mul_le_one₀ hb1 (norm_nonneg _) hb2
    · have hprod_norm : Summable (fun mn : ℕ × ℕ =>
          ‖(blaschkeCoeff (1 / 2) mn.1 * p.1 ^ mn.1) * (blaschkeCoeff (7 / 20) mn.2 * p.2 ^ mn.2)‖) := by
        simpa only [norm_mul] using h1.2.mul_of_nonneg h2.2 (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
      have hprod := h1.1.mul h2.1 hprod_norm.of_norm
      have heq : (fun mn : ℕ × ℕ =>
            blaschkeCoeff (1 / 2) mn.1 * p.1 ^ mn.1 * (blaschkeCoeff (7 / 20) mn.2 * p.2 ^ mn.2)) =
          (fun mn : ℕ × ℕ =>
            blaschkeCoeff (1 / 2) mn.1 * blaschkeCoeff (7 / 20) mn.2 * p.1 ^ mn.1 * p.2 ^ mn.2) := by
        ext ⟨m, n⟩; ring
      rwa [← heq]

private lemma truncNorm2_gt : 89 / 64 < truncNorm₂ 1 (3 / 2) (5 / 2) := by
  set c : ℕ × ℕ → ℂ := fun mn => blaschkeCoeff (1 / 2) mn.1 * blaschkeCoeff (7 / 20) mn.2
  set r : ℝ := 999 / 1000
  set p : ℂ × ℂ := ((r : ℂ), (r : ℂ))
  have hp : p ∈ bidisk := by
    constructor <;> simp [disk, p, r] <;> norm_num
  have hmem : ‖trunc₂ 1 (3 / 2) (5 / 2) c p‖ ∈
      {v : ℝ | ∃ (c' : ℕ × ℕ → ℂ) (p' : ℂ × ℂ),
        Admissible₂ c' ∧ p' ∈ bidisk ∧ v = ‖trunc₂ 1 (3 / 2) (5 / 2) c' p'‖} :=
    ⟨c, p, blaschke_prod_admissible, hp, rfl⟩
  have hle : ‖trunc₂ 1 (3 / 2) (5 / 2) c p‖ ≤ truncNorm₂ 1 (3 / 2) (5 / 2) :=
    le_csSup admissible2_bddAbove hmem
  have hfloor : ⌊(5 / 2 : ℝ)⌋₊ = 2 := by
    rw [Nat.floor_eq_iff (by norm_num)]; norm_num
  have hfilt : ((Finset.range (⌊(5 / 2 : ℝ)⌋₊ + 1) ×ˢ Finset.range (⌊(5 / 2 : ℝ)⌋₊ + 1)).filter
      (fun mn : ℕ × ℕ => (1 : ℝ) * mn.1 + (3 / 2 : ℝ) * mn.2 ≤ 5 / 2)) =
      {(0, 0), (1, 0), (2, 0), (0, 1), (1, 1)} := by
    rw [hfloor]
    ext ⟨m, n⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_insert,
      Finset.mem_singleton, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨hm, hn⟩, hle⟩
      interval_cases m <;> interval_cases n <;> (try norm_num at hle) <;> norm_num
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> norm_num
  have heval : trunc₂ 1 (3 / 2) (5 / 2) c p =
      (((7 / 20 : ℝ) * ((1 / 2 : ℝ) + (3 / 4 : ℝ) * r - (3 / 8 : ℝ) * r ^ 2) +
        (351 / 400 : ℝ) * r * ((1 / 2 : ℝ) + (3 / 4 : ℝ) * r) : ℝ) : ℂ) := by
    simp only [trunc₂, hfilt, Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton,
      Prod.mk.injEq, OfNat.zero_ne_ofNat, OfNat.one_ne_ofNat, Nat.reduceEqDiff, and_false,
      false_and, or_self, not_false_eq_true, Finset.sum_singleton, c, p, blaschkeCoeff]
    push_cast
    ring
  rw [heval, Complex.norm_real, Real.norm_of_nonneg (by norm_num [r])] at hle
  have hgt : (89 / 64 : ℝ) < (7 / 20 : ℝ) * ((1 / 2 : ℝ) + (3 / 4 : ℝ) * r - (3 / 8 : ℝ) * r ^ 2) +
      (351 / 400 : ℝ) * r * ((1 / 2 : ℝ) + (3 / 4 : ℝ) * r) := by
    norm_num [r]
  linarith

end OMA.P_mo_396080

theorem OMA.solution : type_of% @OMA.S_mo_396080.main := by
  refine ⟨1, 3 / 2, 5 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
  exact lt_of_le_of_lt OMA.P_mo_396080.truncNorm_five_halves_le OMA.P_mo_396080.truncNorm2_gt
