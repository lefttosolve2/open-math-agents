import OMAStatements.S_mo_132259
import Mathlib

namespace OMA.P_mo_132259

open Filter Topology MeasureTheory
open OMA.S_mo_132259

/-! ### Partial derivative helpers on `ℝ × ℝ` -/

private lemma hasDerivAt_partialX {w : ℝ × ℝ → ℝ} (hw : ContDiff ℝ 1 w) (x y : ℝ) :
    HasDerivAt (fun t => w (t, y)) (fderiv ℝ w (x, y) (1, 0)) x := by
  have h1 : HasFDerivAt w (fderiv ℝ w (x, y)) (x, y) :=
    (hw.differentiable one_ne_zero (x, y)).hasFDerivAt
  have h2 : HasDerivAt (fun t : ℝ => (t, y)) (1, (0 : ℝ)) x :=
    (hasDerivAt_id x).prodMk (hasDerivAt_const x y)
  exact h1.comp_hasDerivAt x h2

private lemma hasDerivAt_partialY {w : ℝ × ℝ → ℝ} (hw : ContDiff ℝ 1 w) (x y : ℝ) :
    HasDerivAt (fun t => w (x, t)) (fderiv ℝ w (x, y) (0, 1)) y := by
  have h1 : HasFDerivAt w (fderiv ℝ w (x, y)) (x, y) :=
    (hw.differentiable one_ne_zero (x, y)).hasFDerivAt
  have h2 : HasDerivAt (fun t : ℝ => (x, t)) ((0 : ℝ), 1) y :=
    (hasDerivAt_const y x).prodMk (hasDerivAt_id y)
  exact h1.comp_hasDerivAt y h2

private lemma partialX_eq_fderiv {w : ℝ × ℝ → ℝ} (hw : ContDiff ℝ 1 w) (p : ℝ × ℝ) :
    partialX w p = fderiv ℝ w p (1, 0) :=
  (hasDerivAt_partialX hw p.1 p.2).deriv

private lemma partialY_eq_fderiv {w : ℝ × ℝ → ℝ} (hw : ContDiff ℝ 1 w) (p : ℝ × ℝ) :
    partialY w p = fderiv ℝ w p (0, 1) :=
  (hasDerivAt_partialY hw p.1 p.2).deriv

private lemma hasDerivAt_partialX' {w : ℝ × ℝ → ℝ} (hw : ContDiff ℝ 1 w) (x y : ℝ) :
    HasDerivAt (fun t => w (t, y)) (partialX w (x, y)) x := by
  rw [partialX_eq_fderiv hw]
  exact hasDerivAt_partialX hw x y

private lemma hasDerivAt_partialY' {w : ℝ × ℝ → ℝ} (hw : ContDiff ℝ 1 w) (x y : ℝ) :
    HasDerivAt (fun t => w (x, t)) (partialY w (x, y)) y := by
  rw [partialY_eq_fderiv hw]
  exact hasDerivAt_partialY hw x y

private lemma contDiff_partialX {w : ℝ × ℝ → ℝ} (hw : ContDiff ℝ 2 w) :
    ContDiff ℝ 1 (partialX w) := by
  have hw1 : ContDiff ℝ 1 w := hw.of_le (by norm_num)
  have heq : partialX w = fun p => fderiv ℝ w p (1, 0) := funext (partialX_eq_fderiv hw1)
  rw [heq]
  have hf : ContDiff ℝ 1 (fderiv ℝ w) := hw.fderiv_right (by norm_num)
  exact hf.clm_apply contDiff_const

private lemma contDiff_partialY {w : ℝ × ℝ → ℝ} (hw : ContDiff ℝ 2 w) :
    ContDiff ℝ 1 (partialY w) := by
  have hw1 : ContDiff ℝ 1 w := hw.of_le (by norm_num)
  have heq : partialY w = fun p => fderiv ℝ w p (0, 1) := funext (partialY_eq_fderiv hw1)
  rw [heq]
  have hf : ContDiff ℝ 1 (fderiv ℝ w) := hw.fderiv_right (by norm_num)
  exact hf.clm_apply contDiff_const

private lemma continuous_partialX {w : ℝ × ℝ → ℝ} (hw : ContDiff ℝ 1 w) :
    Continuous (partialX w) := by
  have heq : partialX w = fun p => fderiv ℝ w p (1, 0) := funext (partialX_eq_fderiv hw)
  rw [heq]
  exact (hw.continuous_fderiv one_ne_zero).clm_apply continuous_const

private lemma continuous_partialY {w : ℝ × ℝ → ℝ} (hw : ContDiff ℝ 1 w) :
    Continuous (partialY w) := by
  have heq : partialY w = fun p => fderiv ℝ w p (0, 1) := funext (partialY_eq_fderiv hw)
  rw [heq]
  exact (hw.continuous_fderiv one_ne_zero).clm_apply continuous_const

private lemma continuous_laplacian {w : ℝ × ℝ → ℝ} (hw : ContDiff ℝ 2 w) :
    Continuous (laplacian w) :=
  (continuous_partialX (contDiff_partialX hw)).add (continuous_partialY (contDiff_partialY hw))

private lemma continuous_parametric_pair {h : ℝ × ℝ → ℝ} (hh : Continuous h) (a b : ℝ) :
    Continuous (fun x => ∫ y in a..b, h (x, y)) :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun x y => h (x, y)) hh a b

/-! ### Cubic Hermite `C¹` bump function on `[1, 2]` -/

private noncomputable def bump (t : ℝ) : ℝ :=
  if t ≤ 1 then 1 else if t < 2 then 1 - 3 * (t - 1) ^ 2 + 2 * (t - 1) ^ 3 else 0

private noncomputable def bump' (t : ℝ) : ℝ :=
  if t ≤ 1 then 0 else if t < 2 then -6 * (t - 1) + 6 * (t - 1) ^ 2 else 0

private lemma bump_abs_deriv_le (t : ℝ) : |bump' t| ≤ 3 / 2 := by
  unfold bump'
  split_ifs with h1 h2
  · norm_num
  · rw [abs_le]
    push Not at h1
    constructor
    · nlinarith [sq_nonneg (t - 3 / 2)]
    · nlinarith
  · norm_num

private lemma hasDerivAt_bump (t : ℝ) : HasDerivAt bump (bump' t) t := by
  rcases lt_trichotomy t 1 with ht1 | rfl | ht1
  · have hconst : HasDerivAt (fun _ : ℝ => (1 : ℝ)) 0 t := hasDerivAt_const t 1
    have hev : bump =ᶠ[𝓝 t] fun _ => (1 : ℝ) := by
      filter_upwards [Iio_mem_nhds ht1] with s hs
      have hs' : s < 1 := hs
      simp [bump, le_of_lt hs']
    have h := hconst.congr_of_eventuallyEq hev
    simpa [bump', le_of_lt ht1] using h
  · rw [hasDerivAt_iff_tendsto_slope_zero]
    have hb1 : bump 1 = 1 := by simp [bump]
    have hbd1 : bump' 1 = 0 := by simp [bump']
    rw [hb1, hbd1]
    refine squeeze_zero_norm' (a := fun h : ℝ => 5 * |h|) ?_ ?_
    · filter_upwards [self_mem_nhdsWithin,
        nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) zero_lt_one)] with h hh hball
      have hhne : h ≠ 0 := hh
      have habs : |h| < 1 := by simpa [Metric.mem_ball, Real.dist_eq] using hball
      rw [smul_eq_mul, Real.norm_eq_abs]
      by_cases hle : h ≤ 0
      · have hval : bump (1 + h) = 1 := by simp [bump, hle]
        rw [hval, sub_self, mul_zero, abs_zero]
        positivity
      · push Not at hle
        have hlt2 : 1 + h < 2 := by linarith [(abs_lt.mp habs).2]
        have hval : bump (1 + h) = 1 - 3 * h ^ 2 + 2 * h ^ 3 := by
          unfold bump
          rw [if_neg (by linarith), if_pos hlt2]
          ring
        rw [hval]
        have hsimp : h⁻¹ * (1 - 3 * h ^ 2 + 2 * h ^ 3 - 1) = -3 * h + 2 * h ^ 2 := by
          field_simp [hhne]
          ring
        rw [hsimp]
        have h1 : |-3 * h + 2 * h ^ 2| ≤ |-3 * h| + |2 * h ^ 2| := abs_add_le _ _
        have h2 : |2 * h ^ 2| ≤ 2 * |h| := by
          rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_pow]
          nlinarith [abs_nonneg h]
        have h3 : |-3 * h| = 3 * |h| := by rw [abs_mul]; norm_num
        linarith
    · have h0 : Tendsto (fun h : ℝ => 5 * |h|) (𝓝[≠] 0) (𝓝 (5 * |(0 : ℝ)|)) :=
        (continuous_const.mul continuous_abs).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      simpa using h0
  · rcases lt_trichotomy t 2 with ht2 | rfl | ht2
    · have hp : HasDerivAt (fun s : ℝ => 1 - 3 * (s - 1) ^ 2 + 2 * (s - 1) ^ 3)
          (-6 * (t - 1) + 6 * (t - 1) ^ 2) t := by
        have hsub : HasDerivAt (fun s : ℝ => s - 1) 1 t := (hasDerivAt_id t).sub_const 1
        have h2 : HasDerivAt (fun s : ℝ => 3 * (s - 1) ^ 2) (6 * (t - 1)) t := by
          have hd := (hsub.pow 2).const_mul (3 : ℝ)
          have heq : 3 * ((2 : ℕ) * (t - 1) ^ (2 - 1) * 1) = 6 * (t - 1) := by
            simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one]; ring
          rwa [heq] at hd
        have h3 : HasDerivAt (fun s : ℝ => 2 * (s - 1) ^ 3) (6 * (t - 1) ^ 2) t := by
          have hd := (hsub.pow 3).const_mul (2 : ℝ)
          have heq : 2 * ((3 : ℕ) * (t - 1) ^ (3 - 1) * 1) = 6 * (t - 1) ^ 2 := by
            simp only [Nat.cast_ofNat, Nat.reduceSub, mul_one]; ring
          rwa [heq] at hd
        have htot := ((hasDerivAt_const t (1 : ℝ)).sub h2).add h3
        have heq : 0 - 6 * (t - 1) + 6 * (t - 1) ^ 2 = -6 * (t - 1) + 6 * (t - 1) ^ 2 := by ring
        rwa [heq] at htot
      have hev : bump =ᶠ[𝓝 t] fun s => 1 - 3 * (s - 1) ^ 2 + 2 * (s - 1) ^ 3 := by
        filter_upwards [Ioo_mem_nhds ht1 ht2] with s hs
        unfold bump
        rw [if_neg (not_le.mpr hs.1), if_pos hs.2]
      have h := hp.congr_of_eventuallyEq hev
      simpa [bump', not_le.mpr ht1, ht2] using h
    · rw [hasDerivAt_iff_tendsto_slope_zero]
      have hb2 : bump 2 = 0 := by simp [bump]
      have hbd2 : bump' 2 = 0 := by simp [bump']
      rw [hb2, hbd2]
      refine squeeze_zero_norm' (a := fun h : ℝ => 5 * |h|) ?_ ?_
      · filter_upwards [self_mem_nhdsWithin,
          nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) zero_lt_one)] with h hh hball
        have hhne : h ≠ 0 := hh
        have habs : |h| < 1 := by simpa [Metric.mem_ball, Real.dist_eq] using hball
        rw [smul_eq_mul, Real.norm_eq_abs]
        by_cases hge : 0 ≤ h
        · have hval : bump (2 + h) = 0 := by
            unfold bump
            rw [if_neg (by linarith), if_neg (by linarith)]
          rw [hval, sub_self, mul_zero, abs_zero]
          positivity
        · push Not at hge
          have hgt1 : 1 < 2 + h := by linarith [(abs_lt.mp habs).1]
          have hval : bump (2 + h) = 3 * h ^ 2 + 2 * h ^ 3 := by
            unfold bump
            rw [if_neg (by linarith), if_pos (by linarith)]
            ring
          rw [hval]
          have hsimp : h⁻¹ * (3 * h ^ 2 + 2 * h ^ 3 - 0) = 3 * h + 2 * h ^ 2 := by
            field_simp [hhne]
            ring
          rw [hsimp]
          have h1 : |3 * h + 2 * h ^ 2| ≤ |3 * h| + |2 * h ^ 2| := abs_add_le _ _
          have h2 : |2 * h ^ 2| ≤ 2 * |h| := by
            rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_pow]
            nlinarith [abs_nonneg h]
          have h3 : |3 * h| = 3 * |h| := by rw [abs_mul]; norm_num
          linarith
      · have h0 : Tendsto (fun h : ℝ => 5 * |h|) (𝓝[≠] 0) (𝓝 (5 * |(0 : ℝ)|)) :=
          (continuous_const.mul continuous_abs).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
        simpa using h0
    · have hconst : HasDerivAt (fun _ : ℝ => (0 : ℝ)) 0 t := hasDerivAt_const t 0
      have hev : bump =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
        filter_upwards [Ioi_mem_nhds ht2] with s hs
        have hs' : 2 < s := hs
        unfold bump
        rw [if_neg (by linarith), if_neg (by linarith)]
      have h := hconst.congr_of_eventuallyEq hev
      simpa [bump', show ¬ t ≤ 1 by linarith, show ¬ t < 2 by linarith] using h

private lemma continuous_bump : Continuous bump :=
  continuous_iff_continuousAt.mpr fun t => (hasDerivAt_bump t).continuousAt

private lemma continuous_bump' : Continuous bump' := by
  have heq : bump' = fun t =>
      if t ≤ 1 then 0 else -6 * (min t 2 - 1) + 6 * (min t 2 - 1) ^ 2 := by
    ext t
    unfold bump'
    split_ifs with h1 h2
    · rfl
    · rw [min_eq_left (le_of_lt h2)]
    · rw [min_eq_right (le_of_not_gt h2)]
      ring
  rw [heq]
  refine Continuous.if_le continuous_const ?_ continuous_id continuous_const ?_
  · fun_prop
  · intro t ht
    rw [ht, min_eq_left (by norm_num : (1 : ℝ) ≤ 2)]
    ring

/-! ### Logarithmic cutoff `η_R` on `ℝ × ℝ` -/

private noncomputable def eta (R : ℝ) (p : ℝ × ℝ) : ℝ :=
  if p.1 ^ 2 + p.2 ^ 2 ≤ R ^ 2 then 1
  else bump (Real.log (p.1 ^ 2 + p.2 ^ 2) / (2 * Real.log R))

private noncomputable def etaX (R : ℝ) (p : ℝ × ℝ) : ℝ :=
  if p.1 ^ 2 + p.2 ^ 2 ≤ R ^ 2 then 0
  else bump' (Real.log (p.1 ^ 2 + p.2 ^ 2) / (2 * Real.log R)) *
    (p.1 / ((p.1 ^ 2 + p.2 ^ 2) * Real.log R))

private noncomputable def etaY (R : ℝ) (p : ℝ × ℝ) : ℝ :=
  if p.1 ^ 2 + p.2 ^ 2 ≤ R ^ 2 then 0
  else bump' (Real.log (p.1 ^ 2 + p.2 ^ 2) / (2 * Real.log R)) *
    (p.2 / ((p.1 ^ 2 + p.2 ^ 2) * Real.log R))

private lemma eta_eq_bump_of_gt {R : ℝ} (hR : 1 < R) {p : ℝ × ℝ}
    (hp : R ^ 2 / 2 < p.1 ^ 2 + p.2 ^ 2) :
    eta R p = bump (Real.log (p.1 ^ 2 + p.2 ^ 2) / (2 * Real.log R)) := by
  have hlogR : 0 < Real.log R := Real.log_pos hR
  unfold eta
  split_ifs with hle
  · have hpos : 0 < p.1 ^ 2 + p.2 ^ 2 := by nlinarith
    have hlog_le : Real.log (p.1 ^ 2 + p.2 ^ 2) ≤ 2 * Real.log R := by
      have := Real.log_le_log hpos hle
      rwa [Real.log_pow, Nat.cast_ofNat] at this
    have hdiv : Real.log (p.1 ^ 2 + p.2 ^ 2) / (2 * Real.log R) ≤ 1 :=
      (div_le_one (by positivity)).mpr hlog_le
    simp [bump, hdiv]
  · rfl

private lemma etaX_eq_of_gt {R : ℝ} (hR : 1 < R) {p : ℝ × ℝ}
    (hp : R ^ 2 / 2 < p.1 ^ 2 + p.2 ^ 2) :
    etaX R p = bump' (Real.log (p.1 ^ 2 + p.2 ^ 2) / (2 * Real.log R)) *
      (p.1 / ((p.1 ^ 2 + p.2 ^ 2) * Real.log R)) := by
  have hlogR : 0 < Real.log R := Real.log_pos hR
  unfold etaX
  split_ifs with hle
  · have hpos : 0 < p.1 ^ 2 + p.2 ^ 2 := by nlinarith
    have hlog_le : Real.log (p.1 ^ 2 + p.2 ^ 2) ≤ 2 * Real.log R := by
      have := Real.log_le_log hpos hle
      rwa [Real.log_pow, Nat.cast_ofNat] at this
    have hdiv : Real.log (p.1 ^ 2 + p.2 ^ 2) / (2 * Real.log R) ≤ 1 :=
      (div_le_one (by positivity)).mpr hlog_le
    simp [bump', hdiv]
  · rfl

private lemma etaY_eq_of_gt {R : ℝ} (hR : 1 < R) {p : ℝ × ℝ}
    (hp : R ^ 2 / 2 < p.1 ^ 2 + p.2 ^ 2) :
    etaY R p = bump' (Real.log (p.1 ^ 2 + p.2 ^ 2) / (2 * Real.log R)) *
      (p.2 / ((p.1 ^ 2 + p.2 ^ 2) * Real.log R)) := by
  have hlogR : 0 < Real.log R := Real.log_pos hR
  unfold etaY
  split_ifs with hle
  · have hpos : 0 < p.1 ^ 2 + p.2 ^ 2 := by nlinarith
    have hlog_le : Real.log (p.1 ^ 2 + p.2 ^ 2) ≤ 2 * Real.log R := by
      have := Real.log_le_log hpos hle
      rwa [Real.log_pow, Nat.cast_ofNat] at this
    have hdiv : Real.log (p.1 ^ 2 + p.2 ^ 2) / (2 * Real.log R) ≤ 1 :=
      (div_le_one (by positivity)).mpr hlog_le
    simp [bump', hdiv]
  · rfl

private lemma eta_eq_zero_of_ge {R : ℝ} (hR : 1 < R) {p : ℝ × ℝ}
    (hp : R ^ 4 ≤ p.1 ^ 2 + p.2 ^ 2) : eta R p = 0 := by
  have hlogR : 0 < Real.log R := Real.log_pos hR
  have hR2_gt1 : 1 < R ^ 2 := by nlinarith
  have hR2 : R ^ 2 < R ^ 4 := by
    have : R ^ 2 * 1 < R ^ 2 * R ^ 2 := mul_lt_mul_of_pos_left hR2_gt1 (by positivity)
    linarith
  have hnotle : ¬ p.1 ^ 2 + p.2 ^ 2 ≤ R ^ 2 := by linarith
  have hR4pos : 0 < R ^ 4 := by positivity
  have hlog_ge : 4 * Real.log R ≤ Real.log (p.1 ^ 2 + p.2 ^ 2) := by
    have := Real.log_le_log hR4pos hp
    rwa [Real.log_pow, Nat.cast_ofNat] at this
  have hdiv : 2 ≤ Real.log (p.1 ^ 2 + p.2 ^ 2) / (2 * Real.log R) :=
    (le_div_iff₀ (by positivity)).mpr (by linarith)
  unfold eta bump
  rw [if_neg hnotle, if_neg (by linarith), if_neg (by linarith)]

private lemma hasDerivAt_etaX {R : ℝ} (hR : 1 < R) (x y : ℝ) :
    HasDerivAt (fun t => eta R (t, y)) (etaX R (x, y)) x := by
  have hlogR : 0 < Real.log R := Real.log_pos hR
  by_cases hsmall : x ^ 2 + y ^ 2 < R ^ 2
  · have hopen : IsOpen {t : ℝ | t ^ 2 + y ^ 2 < R ^ 2} :=
      isOpen_lt ((continuous_id.pow 2).add continuous_const) continuous_const
    have hev : (fun t => eta R (t, y)) =ᶠ[𝓝 x] fun _ => (1 : ℝ) := by
      filter_upwards [hopen.mem_nhds hsmall] with t ht
      simp [eta, le_of_lt ht]
    have h := (hasDerivAt_const x (1 : ℝ)).congr_of_eventuallyEq hev
    simpa [etaX, le_of_lt hsmall] using h
  · push Not at hsmall
    have hgt : R ^ 2 / 2 < x ^ 2 + y ^ 2 := by nlinarith [sq_pos_of_pos (by linarith : 0 < R)]
    have hopen : IsOpen {t : ℝ | R ^ 2 / 2 < t ^ 2 + y ^ 2} :=
      isOpen_lt continuous_const ((continuous_id.pow 2).add continuous_const)
    have hev : (fun t => eta R (t, y)) =ᶠ[𝓝 x]
        fun t => bump (Real.log (t ^ 2 + y ^ 2) / (2 * Real.log R)) := by
      filter_upwards [hopen.mem_nhds hgt] with t ht
      exact eta_eq_bump_of_gt hR ht
    have hpos : x ^ 2 + y ^ 2 ≠ 0 := by nlinarith [sq_pos_of_pos (by linarith : 0 < R)]
    have hsq : HasDerivAt (fun t : ℝ => t ^ 2 + y ^ 2) (2 * x) x := by
      simpa using ((hasDerivAt_pow 2 x).add_const (y ^ 2))
    have hlog : HasDerivAt (fun t : ℝ => Real.log (t ^ 2 + y ^ 2)) (2 * x / (x ^ 2 + y ^ 2)) x :=
      hsq.log hpos
    have hdiv : HasDerivAt (fun t : ℝ => Real.log (t ^ 2 + y ^ 2) / (2 * Real.log R))
        (x / ((x ^ 2 + y ^ 2) * Real.log R)) x := by
      have hd := hlog.div_const (2 * Real.log R)
      have heq : 2 * x / (x ^ 2 + y ^ 2) / (2 * Real.log R) =
          x / ((x ^ 2 + y ^ 2) * Real.log R) := by
        field_simp [hpos, hlogR.ne']
      rwa [heq] at hd
    have hcomp := (hasDerivAt_bump _).comp x hdiv
    rw [etaX_eq_of_gt hR hgt]
    exact hcomp.congr_of_eventuallyEq hev

private lemma hasDerivAt_etaY {R : ℝ} (hR : 1 < R) (x y : ℝ) :
    HasDerivAt (fun t => eta R (x, t)) (etaY R (x, y)) y := by
  have hlogR : 0 < Real.log R := Real.log_pos hR
  by_cases hsmall : x ^ 2 + y ^ 2 < R ^ 2
  · have hopen : IsOpen {t : ℝ | x ^ 2 + t ^ 2 < R ^ 2} :=
      isOpen_lt (continuous_const.add (continuous_id.pow 2)) continuous_const
    have hev : (fun t => eta R (x, t)) =ᶠ[𝓝 y] fun _ => (1 : ℝ) := by
      filter_upwards [hopen.mem_nhds hsmall] with t ht
      simp [eta, le_of_lt ht]
    have h := (hasDerivAt_const y (1 : ℝ)).congr_of_eventuallyEq hev
    simpa [etaY, le_of_lt hsmall] using h
  · push Not at hsmall
    have hgt : R ^ 2 / 2 < x ^ 2 + y ^ 2 := by nlinarith [sq_pos_of_pos (by linarith : 0 < R)]
    have hopen : IsOpen {t : ℝ | R ^ 2 / 2 < x ^ 2 + t ^ 2} :=
      isOpen_lt continuous_const (continuous_const.add (continuous_id.pow 2))
    have hev : (fun t => eta R (x, t)) =ᶠ[𝓝 y]
        fun t => bump (Real.log (x ^ 2 + t ^ 2) / (2 * Real.log R)) := by
      filter_upwards [hopen.mem_nhds hgt] with t ht
      exact eta_eq_bump_of_gt hR ht
    have hpos : x ^ 2 + y ^ 2 ≠ 0 := by nlinarith [sq_pos_of_pos (by linarith : 0 < R)]
    have hsq : HasDerivAt (fun t : ℝ => x ^ 2 + t ^ 2) (2 * y) y := by
      simpa using ((hasDerivAt_pow 2 y).const_add (x ^ 2))
    have hlog : HasDerivAt (fun t : ℝ => Real.log (x ^ 2 + t ^ 2)) (2 * y / (x ^ 2 + y ^ 2)) y :=
      hsq.log hpos
    have hdiv : HasDerivAt (fun t : ℝ => Real.log (x ^ 2 + t ^ 2) / (2 * Real.log R))
        (y / ((x ^ 2 + y ^ 2) * Real.log R)) y := by
      have hd := hlog.div_const (2 * Real.log R)
      have heq : 2 * y / (x ^ 2 + y ^ 2) / (2 * Real.log R) =
          y / ((x ^ 2 + y ^ 2) * Real.log R) := by
        field_simp [hpos, hlogR.ne']
      rwa [heq] at hd
    have hcomp := (hasDerivAt_bump _).comp y hdiv
    rw [etaY_eq_of_gt hR hgt]
    exact hcomp.congr_of_eventuallyEq hev

private lemma continuous_eta {R : ℝ} (hR : 1 < R) : Continuous (eta R) := by
  rw [continuous_iff_continuousAt]
  intro p
  by_cases hsmall : p.1 ^ 2 + p.2 ^ 2 < R ^ 2
  · have hopen : IsOpen {q : ℝ × ℝ | q.1 ^ 2 + q.2 ^ 2 < R ^ 2} :=
      isOpen_lt ((continuous_fst.pow 2).add (continuous_snd.pow 2)) continuous_const
    refine (continuousAt_const (y := (1 : ℝ))).congr ?_
    filter_upwards [hopen.mem_nhds hsmall] with q hq
    simp [eta, le_of_lt hq]
  · push Not at hsmall
    have hgt : R ^ 2 / 2 < p.1 ^ 2 + p.2 ^ 2 := by nlinarith [sq_pos_of_pos (by linarith : 0 < R)]
    have hopen : IsOpen {q : ℝ × ℝ | R ^ 2 / 2 < q.1 ^ 2 + q.2 ^ 2} :=
      isOpen_lt continuous_const ((continuous_fst.pow 2).add (continuous_snd.pow 2))
    have hcont : ContinuousAt (fun q : ℝ × ℝ =>
        bump (Real.log (q.1 ^ 2 + q.2 ^ 2) / (2 * Real.log R))) p := by
      have hpos : p.1 ^ 2 + p.2 ^ 2 ≠ 0 := by nlinarith [sq_pos_of_pos (by linarith : 0 < R)]
      refine (continuous_bump.continuousAt).comp ?_
      exact (((continuous_fst.pow 2).add (continuous_snd.pow 2)).continuousAt.log hpos).div_const _
    exact hcont.congr (by filter_upwards [hopen.mem_nhds hgt] with q hq; exact (eta_eq_bump_of_gt hR hq).symm)

private lemma continuous_etaX {R : ℝ} (hR : 1 < R) : Continuous (etaX R) := by
  have hlogR : 0 < Real.log R := Real.log_pos hR
  rw [continuous_iff_continuousAt]
  intro p
  by_cases hsmall : p.1 ^ 2 + p.2 ^ 2 < R ^ 2
  · have hopen : IsOpen {q : ℝ × ℝ | q.1 ^ 2 + q.2 ^ 2 < R ^ 2} :=
      isOpen_lt ((continuous_fst.pow 2).add (continuous_snd.pow 2)) continuous_const
    refine (continuousAt_const (y := (0 : ℝ))).congr ?_
    filter_upwards [hopen.mem_nhds hsmall] with q hq
    simp [etaX, le_of_lt hq]
  · push Not at hsmall
    have hgt : R ^ 2 / 2 < p.1 ^ 2 + p.2 ^ 2 := by nlinarith [sq_pos_of_pos (by linarith : 0 < R)]
    have hopen : IsOpen {q : ℝ × ℝ | R ^ 2 / 2 < q.1 ^ 2 + q.2 ^ 2} :=
      isOpen_lt continuous_const ((continuous_fst.pow 2).add (continuous_snd.pow 2))
    have hpos : p.1 ^ 2 + p.2 ^ 2 ≠ 0 := by nlinarith [sq_pos_of_pos (by linarith : 0 < R)]
    have hcont : ContinuousAt (fun q : ℝ × ℝ =>
        bump' (Real.log (q.1 ^ 2 + q.2 ^ 2) / (2 * Real.log R)) *
          (q.1 / ((q.1 ^ 2 + q.2 ^ 2) * Real.log R))) p := by
      refine ContinuousAt.mul ?_ ?_
      · refine (continuous_bump'.continuousAt).comp ?_
        exact (((continuous_fst.pow 2).add (continuous_snd.pow 2)).continuousAt.log hpos).div_const _
      · exact continuous_fst.continuousAt.div
          ((((continuous_fst.pow 2).add (continuous_snd.pow 2)).continuousAt).mul continuousAt_const)
          (mul_ne_zero hpos hlogR.ne')
    exact hcont.congr (by filter_upwards [hopen.mem_nhds hgt] with q hq; exact (etaX_eq_of_gt hR hq).symm)

private lemma continuous_etaY {R : ℝ} (hR : 1 < R) : Continuous (etaY R) := by
  have hlogR : 0 < Real.log R := Real.log_pos hR
  rw [continuous_iff_continuousAt]
  intro p
  by_cases hsmall : p.1 ^ 2 + p.2 ^ 2 < R ^ 2
  · have hopen : IsOpen {q : ℝ × ℝ | q.1 ^ 2 + q.2 ^ 2 < R ^ 2} :=
      isOpen_lt ((continuous_fst.pow 2).add (continuous_snd.pow 2)) continuous_const
    refine (continuousAt_const (y := (0 : ℝ))).congr ?_
    filter_upwards [hopen.mem_nhds hsmall] with q hq
    simp [etaY, le_of_lt hq]
  · push Not at hsmall
    have hgt : R ^ 2 / 2 < p.1 ^ 2 + p.2 ^ 2 := by nlinarith [sq_pos_of_pos (by linarith : 0 < R)]
    have hopen : IsOpen {q : ℝ × ℝ | R ^ 2 / 2 < q.1 ^ 2 + q.2 ^ 2} :=
      isOpen_lt continuous_const ((continuous_fst.pow 2).add (continuous_snd.pow 2))
    have hpos : p.1 ^ 2 + p.2 ^ 2 ≠ 0 := by nlinarith [sq_pos_of_pos (by linarith : 0 < R)]
    have hcont : ContinuousAt (fun q : ℝ × ℝ =>
        bump' (Real.log (q.1 ^ 2 + q.2 ^ 2) / (2 * Real.log R)) *
          (q.2 / ((q.1 ^ 2 + q.2 ^ 2) * Real.log R))) p := by
      refine ContinuousAt.mul ?_ ?_
      · refine (continuous_bump'.continuousAt).comp ?_
        exact (((continuous_fst.pow 2).add (continuous_snd.pow 2)).continuousAt.log hpos).div_const _
      · exact continuous_snd.continuousAt.div
          ((((continuous_fst.pow 2).add (continuous_snd.pow 2)).continuousAt).mul continuousAt_const)
          (mul_ne_zero hpos hlogR.ne')
    exact hcont.congr (by filter_upwards [hopen.mem_nhds hgt] with q hq; exact (etaY_eq_of_gt hR hq).symm)

/-! ### Pointwise & integral energy bound for `∇ η_R` -/

private lemma grad_eta_sq_le {R : ℝ} (hR : 1 < R) (p : ℝ × ℝ) :
    etaX R p ^ 2 + etaY R p ^ 2 ≤
      (9 / (2 * (Real.log R) ^ 2)) * (1 / (p.1 ^ 2 + R ^ 2 + p.2 ^ 2)) := by
  have hlogR : 0 < Real.log R := Real.log_pos hR
  have hden_pos : 0 < p.1 ^ 2 + R ^ 2 + p.2 ^ 2 := by positivity
  unfold etaX etaY
  split_ifs with hle
  · simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
    positivity
  · push Not at hle
    have hr2_pos : 0 < p.1 ^ 2 + p.2 ^ 2 := by nlinarith [sq_pos_of_pos (by linarith : 0 < R)]
    set b' := bump' (Real.log (p.1 ^ 2 + p.2 ^ 2) / (2 * Real.log R))
    have hb'_sq : b' ^ 2 ≤ 9 / 4 := by
      have h1 : |b'| ≤ 3 / 2 := bump_abs_deriv_le _
      rcases abs_le.mp h1 with ⟨hl, hr⟩
      nlinarith
    have halg : (b' * (p.1 / ((p.1 ^ 2 + p.2 ^ 2) * Real.log R))) ^ 2 +
        (b' * (p.2 / ((p.1 ^ 2 + p.2 ^ 2) * Real.log R))) ^ 2 =
        b' ^ 2 / ((p.1 ^ 2 + p.2 ^ 2) * (Real.log R) ^ 2) := by
      field_simp [hr2_pos.ne', hlogR.ne']
    rw [halg]
    have hinv : 1 / (p.1 ^ 2 + p.2 ^ 2) ≤ 2 / (p.1 ^ 2 + R ^ 2 + p.2 ^ 2) := by
      rw [div_le_div_iff₀ hr2_pos hden_pos]
      linarith
    calc b' ^ 2 / ((p.1 ^ 2 + p.2 ^ 2) * (Real.log R) ^ 2)
        = (b' ^ 2 / (Real.log R) ^ 2) * (1 / (p.1 ^ 2 + p.2 ^ 2)) := by
            field_simp [hr2_pos.ne', hlogR.ne']
      _ ≤ ((9 / 4) / (Real.log R) ^ 2) * (2 / (p.1 ^ 2 + R ^ 2 + p.2 ^ 2)) := by
          gcongr
      _ = (9 / (2 * (Real.log R) ^ 2)) * (1 / (p.1 ^ 2 + R ^ 2 + p.2 ^ 2)) := by ring

private lemma integral_inv_add_sq_le {a L : ℝ} (ha : 0 < a) (_hL : 0 ≤ L) :
    ∫ y in (-L)..L, (1 / (a ^ 2 + y ^ 2)) ≤ Real.pi / a := by
  have hderiv : ∀ y ∈ Set.uIcc (-L) L,
      HasDerivAt (fun t => a⁻¹ * Real.arctan (t / a)) (1 / (a ^ 2 + y ^ 2)) y := by
    intro y _
    have h1 : HasDerivAt (fun t : ℝ => t / a) (1 / a) y := (hasDerivAt_id y).div_const a
    have h2 : HasDerivAt (fun t : ℝ => Real.arctan (t / a))
        ((1 + (y / a) ^ 2)⁻¹ * (1 / a)) y := by
      simpa [Function.comp_def] using (Real.hasDerivAt_arctan (y / a)).comp y h1
    have h3 := h2.const_mul (a⁻¹)
    have hden : a ^ 2 + y ^ 2 ≠ 0 := by positivity
    have heq : a⁻¹ * ((1 + (y / a) ^ 2)⁻¹ * (1 / a)) = 1 / (a ^ 2 + y ^ 2) := by
      field_simp [ha.ne', hden]
    rwa [heq] at h3
  have hint : IntervalIntegrable (fun y => 1 / (a ^ 2 + y ^ 2)) volume (-L) L := by
    refine Continuous.intervalIntegrable ?_ (-L) L
    exact continuous_const.div (continuous_const.add (continuous_id.pow 2))
      (fun y => by positivity)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have h1 : Real.arctan (L / a) ≤ Real.pi / 2 := (Real.arctan_lt_pi_div_two _).le
  have h2 : -(Real.pi / 2) ≤ Real.arctan (-L / a) := (Real.neg_pi_div_two_lt_arctan _).le
  have hdiff : Real.arctan (L / a) - Real.arctan (-L / a) ≤ Real.pi := by linarith
  calc a⁻¹ * Real.arctan (L / a) - a⁻¹ * Real.arctan (-L / a)
      = a⁻¹ * (Real.arctan (L / a) - Real.arctan (-L / a)) := by ring
    _ ≤ a⁻¹ * Real.pi := mul_le_mul_of_nonneg_left hdiff (inv_nonneg.mpr ha.le)
    _ = Real.pi / a := by ring

private lemma integral_inv_sqrt_sq_add_le {R L : ℝ} (hR : 0 < R) (hL : 0 ≤ L) :
    ∫ x in (-L)..L, (1 / Real.sqrt (x ^ 2 + R ^ 2)) ≤
      2 * Real.sqrt 2 * Real.log ((L + R) / R) := by
  have hpw : ∀ x : ℝ, 1 / Real.sqrt (x ^ 2 + R ^ 2) ≤ Real.sqrt 2 / (|x| + R) := by
    intro x
    have hspos : 0 < Real.sqrt (x ^ 2 + R ^ 2) := Real.sqrt_pos.mpr (by positivity)
    have hden : 0 < |x| + R := by positivity
    rw [div_le_div_iff₀ hspos hden, one_mul]
    have hsq : (|x| + R) ^ 2 ≤ (Real.sqrt 2 * Real.sqrt (x ^ 2 + R ^ 2)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
        Real.sq_sqrt (by positivity : (0 : ℝ) ≤ x ^ 2 + R ^ 2)]
      nlinarith [sq_abs x, sq_nonneg (|x| - R)]
    have hnn : 0 ≤ Real.sqrt 2 * Real.sqrt (x ^ 2 + R ^ 2) := by positivity
    nlinarith [sq_nonneg ((|x| + R) - Real.sqrt 2 * Real.sqrt (x ^ 2 + R ^ 2))]
  have hc1 : Continuous (fun x : ℝ => 1 / Real.sqrt (x ^ 2 + R ^ 2)) :=
    continuous_const.div ((continuous_id.pow 2).add continuous_const).sqrt
      (fun x => (Real.sqrt_pos.mpr (by positivity)).ne')
  have hc2 : Continuous (fun x : ℝ => Real.sqrt 2 / (|x| + R)) :=
    continuous_const.div (continuous_abs.add continuous_const) (fun x => by positivity)
  have hle1 : ∫ x in (-L)..L, (1 / Real.sqrt (x ^ 2 + R ^ 2)) ≤
      ∫ x in (-L)..L, (Real.sqrt 2 / (|x| + R)) :=
    intervalIntegral.integral_mono_on (by linarith) (hc1.intervalIntegrable _ _)
      (hc2.intervalIntegrable _ _) (fun x _ => hpw x)
  have hsplit : ∫ x in (-L)..L, (Real.sqrt 2 / (|x| + R)) =
      (∫ x in (-L)..(0 : ℝ), Real.sqrt 2 / (|x| + R)) +
      (∫ x in (0 : ℝ)..L, Real.sqrt 2 / (|x| + R)) :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hc2.intervalIntegrable _ _) (hc2.intervalIntegrable _ _)).symm
  have hpos_int : ∫ x in (0 : ℝ)..L, (Real.sqrt 2 / (|x| + R)) =
      Real.sqrt 2 * Real.log ((L + R) / R) := by
    have hcongr : ∫ x in (0 : ℝ)..L, (Real.sqrt 2 / (|x| + R)) =
        ∫ x in (0 : ℝ)..L, (Real.sqrt 2 / (x + R)) := by
      refine intervalIntegral.integral_congr fun x hx => ?_
      rw [Set.uIcc_of_le hL] at hx
      rw [abs_of_nonneg hx.1]
    rw [hcongr]
    have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) L,
        HasDerivAt (fun t => Real.sqrt 2 * Real.log (t + R)) (Real.sqrt 2 / (x + R)) x := by
      intro x hx
      rw [Set.uIcc_of_le hL] at hx
      have hne : x + R ≠ 0 := by linarith [hx.1]
      have h1 : HasDerivAt (fun t : ℝ => t + R) 1 x := (hasDerivAt_id x).add_const R
      have h2 := (h1.log hne).const_mul (Real.sqrt 2)
      have heq : Real.sqrt 2 * (1 / (x + R)) = Real.sqrt 2 / (x + R) := by ring
      rwa [heq] at h2
    have hint : IntervalIntegrable (fun x => Real.sqrt 2 / (x + R)) volume 0 L := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le hL]
      exact continuousOn_const.div (continuousOn_id.add continuousOn_const)
        (fun x hx => by linarith [hx.1])
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint, zero_add, ← mul_sub,
      ← Real.log_div (by linarith) hR.ne']
  have hneg_int : ∫ x in (-L)..(0 : ℝ), (Real.sqrt 2 / (|x| + R)) =
      ∫ x in (0 : ℝ)..L, (Real.sqrt 2 / (|x| + R)) := by
    have hcomp := intervalIntegral.integral_comp_neg (f := fun x => Real.sqrt 2 / (|x| + R))
      (a := -L) (b := 0)
    simp only [neg_zero, neg_neg, abs_neg] at hcomp
    exact hcomp
  calc ∫ x in (-L)..L, (1 / Real.sqrt (x ^ 2 + R ^ 2))
      ≤ ∫ x in (-L)..L, (Real.sqrt 2 / (|x| + R)) := hle1
    _ = 2 * Real.sqrt 2 * Real.log ((L + R) / R) := by
        rw [hsplit, hneg_int, hpos_int]; ring

private lemma energy_bound {R : ℝ} (hR : 2 ≤ R) :
    let L := R ^ 2 + 1
    ∫ x in (-L)..L, ∫ y in (-L)..L, (etaX R (x, y) ^ 2 + etaY R (x, y) ^ 2) ≤
      18 * Real.pi * Real.sqrt 2 / Real.log R := by
  intro L
  have hR1 : 1 < R := by linarith
  have hRpos : 0 < R := by linarith
  have hL : 0 ≤ L := by positivity
  have hlogR : 0 < Real.log R := Real.log_pos hR1
  have hGcont : Continuous (fun p : ℝ × ℝ => etaX R p ^ 2 + etaY R p ^ 2) :=
    ((continuous_etaX hR1).pow 2).add ((continuous_etaY hR1).pow 2)
  set C0 : ℝ := 9 / (2 * (Real.log R) ^ 2)
  have hC0 : 0 ≤ C0 := by positivity
  have hinner : ∀ x : ℝ,
      ∫ y in (-L)..L, (etaX R (x, y) ^ 2 + etaY R (x, y) ^ 2) ≤
        C0 * Real.pi * (1 / Real.sqrt (x ^ 2 + R ^ 2)) := by
    intro x
    have hcG : Continuous (fun y : ℝ => etaX R (x, y) ^ 2 + etaY R (x, y) ^ 2) :=
      hGcont.comp (continuous_const.prodMk continuous_id)
    have hcB : Continuous (fun y : ℝ => C0 * (1 / (x ^ 2 + R ^ 2 + y ^ 2))) :=
      continuous_const.mul (continuous_const.div
        (continuous_const.add (continuous_id.pow 2)) (fun y => by positivity))
    have h1 : ∫ y in (-L)..L, (etaX R (x, y) ^ 2 + etaY R (x, y) ^ 2) ≤
        ∫ y in (-L)..L, (C0 * (1 / (x ^ 2 + R ^ 2 + y ^ 2))) :=
      intervalIntegral.integral_mono_on (by linarith) (hcG.intervalIntegrable _ _)
        (hcB.intervalIntegrable _ _) (fun y _ => grad_eta_sq_le hR1 (x, y))
    have ha : 0 < Real.sqrt (x ^ 2 + R ^ 2) := Real.sqrt_pos.mpr (by positivity)
    have hsq : (Real.sqrt (x ^ 2 + R ^ 2)) ^ 2 = x ^ 2 + R ^ 2 :=
      Real.sq_sqrt (by positivity)
    have h2 : ∫ y in (-L)..L, (1 / (x ^ 2 + R ^ 2 + y ^ 2)) ≤
        Real.pi / Real.sqrt (x ^ 2 + R ^ 2) := by
      simpa [hsq] using integral_inv_add_sq_le ha hL
    rw [intervalIntegral.integral_const_mul] at h1
    calc ∫ y in (-L)..L, (etaX R (x, y) ^ 2 + etaY R (x, y) ^ 2)
        ≤ C0 * ∫ y in (-L)..L, (1 / (x ^ 2 + R ^ 2 + y ^ 2)) := h1
      _ ≤ C0 * (Real.pi / Real.sqrt (x ^ 2 + R ^ 2)) := mul_le_mul_of_nonneg_left h2 hC0
      _ = C0 * Real.pi * (1 / Real.sqrt (x ^ 2 + R ^ 2)) := by ring
  have houter_cont : Continuous (fun x : ℝ =>
      ∫ y in (-L)..L, (etaX R (x, y) ^ 2 + etaY R (x, y) ^ 2)) :=
    continuous_parametric_pair hGcont (-L) L
  have hrhs_cont : Continuous (fun x : ℝ =>
      C0 * Real.pi * (1 / Real.sqrt (x ^ 2 + R ^ 2))) :=
    continuous_const.mul (continuous_const.div
      ((continuous_id.pow 2).add continuous_const).sqrt
      (fun x => (Real.sqrt_pos.mpr (by positivity)).ne'))
  have houter : ∫ x in (-L)..L, ∫ y in (-L)..L, (etaX R (x, y) ^ 2 + etaY R (x, y) ^ 2) ≤
      ∫ x in (-L)..L, (C0 * Real.pi * (1 / Real.sqrt (x ^ 2 + R ^ 2))) :=
    intervalIntegral.integral_mono_on (by linarith) (houter_cont.intervalIntegrable _ _)
      (hrhs_cont.intervalIntegrable _ _) (fun x _ => hinner x)
  rw [intervalIntegral.integral_const_mul] at houter
  have hlog_bound : Real.log ((L + R) / R) ≤ 2 * Real.log R := by
    have hratio : (L + R) / R ≤ R ^ 2 := by
      rw [div_le_iff₀ hRpos]
      dsimp only [L]
      nlinarith
    have h1 := Real.log_le_log (by positivity : 0 < (L + R) / R) hratio
    rwa [Real.log_pow, Nat.cast_ofNat] at h1
  calc ∫ x in (-L)..L, ∫ y in (-L)..L, (etaX R (x, y) ^ 2 + etaY R (x, y) ^ 2)
      ≤ C0 * Real.pi * ∫ x in (-L)..L, (1 / Real.sqrt (x ^ 2 + R ^ 2)) := houter
    _ ≤ C0 * Real.pi * (2 * Real.sqrt 2 * Real.log ((L + R) / R)) := by
        gcongr
        exact integral_inv_sqrt_sq_add_le hRpos hL
    _ ≤ C0 * Real.pi * (2 * Real.sqrt 2 * (2 * Real.log R)) := by
        gcongr
    _ = 18 * Real.pi * Real.sqrt 2 / Real.log R := by
        dsimp only [C0]
        field_simp [hlogR.ne']
        ring

/-! ### 2D Divergence Theorem on `[-L, L]²` via iterated `intervalIntegral` -/

private lemma iterated_integral_swap {h : ℝ × ℝ → ℝ} (hh : Continuous h) {L : ℝ} (hL : 0 ≤ L) :
    (∫ x in (-L)..L, ∫ y in (-L)..L, h (x, y)) =
      ∫ y in (-L)..L, ∫ x in (-L)..L, h (x, y) := by
  have hle : -L ≤ L := by linarith
  simp only [intervalIntegral.integral_of_le hle]
  have hint : Integrable (Function.uncurry (fun x y => h (x, y)))
      ((volume.restrict (Set.Ioc (-L) L)).prod (volume.restrict (Set.Ioc (-L) L))) := by
    rw [Measure.prod_restrict]
    have hc : IntegrableOn h (Set.Icc (-L) L ×ˢ Set.Icc (-L) L) (volume.prod volume) :=
      hh.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
    exact hc.mono_set (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)
  exact MeasureTheory.integral_integral_swap hint

private lemma div_integral_eq_zero {W1 W2 W1x W2y : ℝ × ℝ → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hW1x_cont : Continuous W1x) (hW2y_cont : Continuous W2y)
    (hW1_deriv : ∀ x y, HasDerivAt (fun t => W1 (t, y)) (W1x (x, y)) x)
    (hW2_deriv : ∀ x y, HasDerivAt (fun t => W2 (x, t)) (W2y (x, y)) y)
    (hW1_bdry : ∀ y, W1 (L, y) = 0 ∧ W1 (-L, y) = 0)
    (hW2_bdry : ∀ x, W2 (x, L) = 0 ∧ W2 (x, -L) = 0) :
    ∫ x in (-L)..L, ∫ y in (-L)..L, (W1x (x, y) + W2y (x, y)) = 0 := by
  have hadd : ∀ x : ℝ,
      (∫ y in (-L)..L, (W1x (x, y) + W2y (x, y))) =
        (∫ y in (-L)..L, W1x (x, y)) + (∫ y in (-L)..L, W2y (x, y)) := by
    intro x
    have hi1 : IntervalIntegrable (fun y => W1x (x, y)) volume (-L) L :=
      (hW1x_cont.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
    have hi2 : IntervalIntegrable (fun y => W2y (x, y)) volume (-L) L :=
      (hW2y_cont.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
    exact intervalIntegral.integral_add hi1 hi2
  simp_rw [hadd]
  have ho1 : IntervalIntegrable (fun x => ∫ y in (-L)..L, W1x (x, y)) volume (-L) L :=
    (continuous_parametric_pair hW1x_cont (-L) L).intervalIntegrable _ _
  have ho2 : IntervalIntegrable (fun x => ∫ y in (-L)..L, W2y (x, y)) volume (-L) L :=
    (continuous_parametric_pair hW2y_cont (-L) L).intervalIntegrable _ _
  rw [intervalIntegral.integral_add ho1 ho2]
  have h1 : ∫ x in (-L)..L, ∫ y in (-L)..L, W1x (x, y) = 0 := by
    rw [iterated_integral_swap hW1x_cont hL]
    have hinner : ∀ y : ℝ, ∫ x in (-L)..L, W1x (x, y) = 0 := by
      intro y
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun x _ => hW1_deriv x y)
        ((hW1x_cont.comp (continuous_id.prodMk continuous_const)).intervalIntegrable _ _)]
      rw [(hW1_bdry y).1, (hW1_bdry y).2, sub_self]
    simp [hinner]
  have h2 : ∫ x in (-L)..L, ∫ y in (-L)..L, W2y (x, y) = 0 := by
    have hinner : ∀ x : ℝ, ∫ y in (-L)..L, W2y (x, y) = 0 := by
      intro x
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun y _ => hW2_deriv x y)
        ((hW2y_cont.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _)]
      rw [(hW2_bdry x).1, (hW2_bdry x).2, sub_self]
    simp [hinner]
  rw [h1, h2, add_zero]

end OMA.P_mo_132259

theorem OMA.solution : type_of% @OMA.S_mo_132259.main := by
  intro f g u v hf_nonneg hf_ne hu_diff hu_pos hu_eq hv_diff hv_pos hv_eq hbdd
  open MeasureTheory OMA.S_mo_132259 OMA.P_mo_132259 in
  rcases hbdd.subset_closedBall (0 : ℝ) with ⟨M0, hM0⟩
  set M : ℝ := max M0 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hv_le : ∀ p : ℝ × ℝ, v p ≤ M := by
    intro p
    have hmem : v p ∈ Metric.closedBall (0 : ℝ) M0 := hM0 ⟨p, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_of_pos (hv_pos p)] at hmem
    exact hmem.trans (le_max_left _ _)
  have hu1 : ContDiff ℝ 1 u := hu_diff.of_le (by norm_num)
  have hv1 : ContDiff ℝ 1 v := hv_diff.of_le (by norm_num)
  have hu_cont : Continuous u := hu_diff.continuous
  have hv_cont : Continuous v := hv_diff.continuous
  have hux1 : ContDiff ℝ 1 (partialX u) := contDiff_partialX hu_diff
  have huy1 : ContDiff ℝ 1 (partialY u) := contDiff_partialY hu_diff
  have hvx1 : ContDiff ℝ 1 (partialX v) := contDiff_partialX hv_diff
  have hvy1 : ContDiff ℝ 1 (partialY v) := contDiff_partialY hv_diff
  have hux_cont : Continuous (partialX u) := hux1.continuous
  have huy_cont : Continuous (partialY u) := huy1.continuous
  have hvx_cont : Continuous (partialX v) := hvx1.continuous
  have hvy_cont : Continuous (partialY v) := hvy1.continuous
  have huxx_cont : Continuous (partialX (partialX u)) := continuous_partialX hux1
  have huyy_cont : Continuous (partialY (partialY u)) := continuous_partialY huy1
  have hvxx_cont : Continuous (partialX (partialX v)) := continuous_partialX hvx1
  have hvyy_cont : Continuous (partialY (partialY v)) := continuous_partialY hvy1
  have hf_eq : ∀ p, f p = laplacian v p / v p - laplacian u p / u p := by
    intro p
    rw [hv_eq p, hu_eq p]
    field_simp [(hv_pos p).ne', (hu_pos p).ne']
    ring
  have hf_cont : Continuous f := by
    have heq : f = fun p => laplacian v p / v p - laplacian u p / u p := funext hf_eq
    rw [heq]
    exact ((continuous_laplacian hv_diff).div hv_cont (fun p => (hv_pos p).ne')).sub
      ((continuous_laplacian hu_diff).div hu_cont (fun p => (hu_pos p).ne'))
  rcases hf_ne with ⟨p₀, hp₀_ne⟩
  have hfv_pos : 0 < f p₀ * v p₀ ^ 2 := by
    have hfp : 0 < f p₀ := lt_of_le_of_ne (hf_nonneg p₀) (Ne.symm hp₀_ne)
    have hvp : 0 < v p₀ ^ 2 := sq_pos_of_pos (hv_pos p₀)
    exact mul_pos hfp hvp
  set c : ℝ := (f p₀ * v p₀ ^ 2) / 2
  have hc_pos : 0 < c := by positivity
  have hfv_cont : Continuous (fun p => f p * v p ^ 2) := hf_cont.mul (hv_cont.pow 2)
  have hopen : IsOpen {p : ℝ × ℝ | c < f p * v p ^ 2} :=
    isOpen_lt continuous_const hfv_cont
  have hp₀_mem : p₀ ∈ {p : ℝ × ℝ | c < f p * v p ^ 2} := by
    change c < f p₀ * v p₀ ^ 2
    dsimp only [c]; linarith
  rcases Metric.isOpen_iff.mp hopen p₀ hp₀_mem with ⟨δ, hδ_pos, hball⟩
  set r : ℝ := δ / 2
  have hr_pos : 0 < r := by positivity
  have hbox_pos : ∀ x ∈ Set.Icc (p₀.1 - r) (p₀.1 + r), ∀ y ∈ Set.Icc (p₀.2 - r) (p₀.2 + r),
      c ≤ f (x, y) * v (x, y) ^ 2 := by
    intro x hx y hy
    have hmem : (x, y) ∈ Metric.ball p₀ δ := by
      have hrx : r < δ := by dsimp only [r]; linarith
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
      simp only [Real.dist_eq, abs_lt]
      refine ⟨⟨by linarith [hx.1, hrx], by linarith [hx.2, hrx]⟩,
        ⟨by linarith [hy.1, hrx], by linarith [hy.2, hrx]⟩⟩
    exact le_of_lt (hball hmem)
  set R1 : ℝ := max 2 (|p₀.1| + |p₀.2| + 2 * r + 1)
  set K : ℝ := M ^ 2 * (18 * Real.pi * Real.sqrt 2)
  set R : ℝ := max R1 (Real.exp (K / (c * (2 * r) ^ 2) + 1))
  have hR2 : 2 ≤ R := (le_max_left 2 _).trans (le_max_left _ _)
  have hR1 : 1 < R := by linarith
  have hlogR_pos : 0 < Real.log R := Real.log_pos hR1
  set L : ℝ := R ^ 2 + 1
  have hL_pos : 0 ≤ L := by positivity
  let ψ : ℝ × ℝ → ℝ := fun p => v p / u p
  let ψx : ℝ × ℝ → ℝ := fun p => (u p * partialX v p - v p * partialX u p) / u p ^ 2
  let ψy : ℝ × ℝ → ℝ := fun p => (u p * partialY v p - v p * partialY u p) / u p ^ 2
  let Q1 : ℝ × ℝ → ℝ := fun p => u p * partialX v p - v p * partialX u p
  let Q2 : ℝ × ℝ → ℝ := fun p => u p * partialY v p - v p * partialY u p
  let Q1x : ℝ × ℝ → ℝ := fun p =>
    u p * partialX (partialX v) p - v p * partialX (partialX u) p
  let Q2y : ℝ × ℝ → ℝ := fun p =>
    u p * partialY (partialY v) p - v p * partialY (partialY u) p
  let W1 : ℝ × ℝ → ℝ := fun p => ψ p * eta R p ^ 2 * Q1 p
  let W2 : ℝ × ℝ → ℝ := fun p => ψ p * eta R p ^ 2 * Q2 p
  let W1x : ℝ × ℝ → ℝ := fun p =>
    (ψx p * eta R p ^ 2 + ψ p * (2 * eta R p * etaX R p)) * Q1 p +
      ψ p * eta R p ^ 2 * Q1x p
  let W2y : ℝ × ℝ → ℝ := fun p =>
    (ψy p * eta R p ^ 2 + ψ p * (2 * eta R p * etaY R p)) * Q2 p +
      ψ p * eta R p ^ 2 * Q2y p
  have hψ_cont : Continuous ψ := hv_cont.div hu_cont (fun p => (hu_pos p).ne')
  have hψx_cont : Continuous ψx :=
    ((hu_cont.mul hvx_cont).sub (hv_cont.mul hux_cont)).div (hu_cont.pow 2)
      (fun p => pow_ne_zero 2 (hu_pos p).ne')
  have hψy_cont : Continuous ψy :=
    ((hu_cont.mul hvy_cont).sub (hv_cont.mul huy_cont)).div (hu_cont.pow 2)
      (fun p => pow_ne_zero 2 (hu_pos p).ne')
  have hQ1_cont : Continuous Q1 := (hu_cont.mul hvx_cont).sub (hv_cont.mul hux_cont)
  have hQ2_cont : Continuous Q2 := (hu_cont.mul hvy_cont).sub (hv_cont.mul huy_cont)
  have hQ1x_cont : Continuous Q1x := (hu_cont.mul hvxx_cont).sub (hv_cont.mul huxx_cont)
  have hQ2y_cont : Continuous Q2y := (hu_cont.mul hvyy_cont).sub (hv_cont.mul huyy_cont)
  have heta_cont : Continuous (eta R) := continuous_eta hR1
  have hetaX_cont : Continuous (etaX R) := continuous_etaX hR1
  have hetaY_cont : Continuous (etaY R) := continuous_etaY hR1
  have hW1x_cont : Continuous W1x :=
    (((hψx_cont.mul (heta_cont.pow 2)).add
      (hψ_cont.mul ((continuous_const.mul heta_cont).mul hetaX_cont))).mul hQ1_cont).add
      ((hψ_cont.mul (heta_cont.pow 2)).mul hQ1x_cont)
  have hW2y_cont : Continuous W2y :=
    (((hψy_cont.mul (heta_cont.pow 2)).add
      (hψ_cont.mul ((continuous_const.mul heta_cont).mul hetaY_cont))).mul hQ2_cont).add
      ((hψ_cont.mul (heta_cont.pow 2)).mul hQ2y_cont)
  have hW1_deriv : ∀ x y, HasDerivAt (fun t => W1 (t, y)) (W1x (x, y)) x := by
    intro x y
    have hψd : HasDerivAt (fun t => ψ (t, y)) (ψx (x, y)) x := by
      have hd := (hasDerivAt_partialX' hv1 x y).div (hasDerivAt_partialX' hu1 x y)
        (hu_pos (x, y)).ne'
      have heq : (partialX v (x, y) * u (x, y) - v (x, y) * partialX u (x, y)) / u (x, y) ^ 2 =
          ψx (x, y) := by
        dsimp only [ψx]; ring
      rwa [heq] at hd
    have heta2d : HasDerivAt (fun t => eta R (t, y) ^ 2)
        (2 * eta R (x, y) * etaX R (x, y)) x := by
      have hd := (hasDerivAt_etaX hR1 x y).pow 2
      have heq : (2 : ℕ) * eta R (x, y) ^ (2 - 1) * etaX R (x, y) =
          2 * eta R (x, y) * etaX R (x, y) := by
        simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
      rwa [heq] at hd
    have hQ1d : HasDerivAt (fun t => Q1 (t, y)) (Q1x (x, y)) x := by
      have hd := ((hasDerivAt_partialX' hu1 x y).mul (hasDerivAt_partialX' hvx1 x y)).sub
        ((hasDerivAt_partialX' hv1 x y).mul (hasDerivAt_partialX' hux1 x y))
      have heq : partialX u (x, y) * partialX v (x, y) +
            u (x, y) * partialX (partialX v) (x, y) -
          (partialX v (x, y) * partialX u (x, y) +
            v (x, y) * partialX (partialX u) (x, y)) = Q1x (x, y) := by
        dsimp only [Q1x]; ring
      rwa [heq] at hd
    exact (hψd.mul heta2d).mul hQ1d
  have hW2_deriv : ∀ x y, HasDerivAt (fun t => W2 (x, t)) (W2y (x, y)) y := by
    intro x y
    have hψd : HasDerivAt (fun t => ψ (x, t)) (ψy (x, y)) y := by
      have hd := (hasDerivAt_partialY' hv1 x y).div (hasDerivAt_partialY' hu1 x y)
        (hu_pos (x, y)).ne'
      have heq : (partialY v (x, y) * u (x, y) - v (x, y) * partialY u (x, y)) / u (x, y) ^ 2 =
          ψy (x, y) := by
        dsimp only [ψy]; ring
      rwa [heq] at hd
    have heta2d : HasDerivAt (fun t => eta R (x, t) ^ 2)
        (2 * eta R (x, y) * etaY R (x, y)) y := by
      have hd := (hasDerivAt_etaY hR1 x y).pow 2
      have heq : (2 : ℕ) * eta R (x, y) ^ (2 - 1) * etaY R (x, y) =
          2 * eta R (x, y) * etaY R (x, y) := by
        simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]
      rwa [heq] at hd
    have hQ2d : HasDerivAt (fun t => Q2 (x, t)) (Q2y (x, y)) y := by
      have hd := ((hasDerivAt_partialY' hu1 x y).mul (hasDerivAt_partialY' hvy1 x y)).sub
        ((hasDerivAt_partialY' hv1 x y).mul (hasDerivAt_partialY' huy1 x y))
      have heq : partialY u (x, y) * partialY v (x, y) +
            u (x, y) * partialY (partialY v) (x, y) -
          (partialY v (x, y) * partialY u (x, y) +
            v (x, y) * partialY (partialY u) (x, y)) = Q2y (x, y) := by
        dsimp only [Q2y]; ring
      rwa [heq] at hd
    exact (hψd.mul heta2d).mul hQ2d
  have hW1_bdry : ∀ y, W1 (L, y) = 0 ∧ W1 (-L, y) = 0 := by
    intro y
    have hL2 : R ^ 4 ≤ L ^ 2 := by dsimp only [L]; nlinarith [sq_nonneg (R ^ 2)]
    have h1 : eta R (L, y) = 0 := eta_eq_zero_of_ge hR1 (by nlinarith [sq_nonneg y])
    have h2 : eta R (-L, y) = 0 := eta_eq_zero_of_ge hR1 (by nlinarith [sq_nonneg y])
    simp [W1, h1, h2]
  have hW2_bdry : ∀ x, W2 (x, L) = 0 ∧ W2 (x, -L) = 0 := by
    intro x
    have hL2 : R ^ 4 ≤ L ^ 2 := by dsimp only [L]; nlinarith [sq_nonneg (R ^ 2)]
    have h1 : eta R (x, L) = 0 := eta_eq_zero_of_ge hR1 (by nlinarith [sq_nonneg x])
    have h2 : eta R (x, -L) = 0 := eta_eq_zero_of_ge hR1 (by nlinarith [sq_nonneg x])
    simp [W2, h1, h2]
  have hpw : ∀ p : ℝ × ℝ,
      f p * v p ^ 2 * eta R p ^ 2 ≤
        (W1x p + W2y p) + M ^ 2 * (etaX R p ^ 2 + etaY R p ^ 2) := by
    intro p
    have hdivQ : Q1x p + Q2y p = f p * u p * v p := by
      have h1 : Q1x p + Q2y p = u p * laplacian v p - v p * laplacian u p := by
        dsimp only [Q1x, Q2y, laplacian]; ring
      rw [h1, hv_eq p, hu_eq p]
      ring
    have hu_ne : u p ≠ 0 := (hu_pos p).ne'
    have hident : W1x p + W2y p =
        (eta R p * u p * ψx p + v p * etaX R p) ^ 2 +
        (eta R p * u p * ψy p + v p * etaY R p) ^ 2 -
        v p ^ 2 * (etaX R p ^ 2 + etaY R p ^ 2) +
        f p * v p ^ 2 * eta R p ^ 2 := by
      have hQ1_eq : Q1 p = u p ^ 2 * ψx p := by dsimp only [Q1, ψx]; field_simp [hu_ne]
      have hQ2_eq : Q2 p = u p ^ 2 * ψy p := by dsimp only [Q2, ψy]; field_simp [hu_ne]
      have hWsum : W1x p + W2y p =
          (ψx p * eta R p ^ 2 + ψ p * (2 * eta R p * etaX R p)) * Q1 p +
          (ψy p * eta R p ^ 2 + ψ p * (2 * eta R p * etaY R p)) * Q2 p +
          ψ p * eta R p ^ 2 * (Q1x p + Q2y p) := by
        dsimp only [W1x, W2y]; ring
      rw [hWsum, hQ1_eq, hQ2_eq, hdivQ]
      dsimp only [ψ]
      field_simp [hu_ne]
      ring
    have hv2_le : v p ^ 2 ≤ M ^ 2 := by
      have h1 := hv_le p
      have h2 := (hv_pos p).le
      nlinarith
    have hsq1 : 0 ≤ (eta R p * u p * ψx p + v p * etaX R p) ^ 2 := sq_nonneg _
    have hsq2 : 0 ≤ (eta R p * u p * ψy p + v p * etaY R p) ^ 2 := sq_nonneg _
    have hgrad_nn : 0 ≤ etaX R p ^ 2 + etaY R p ^ 2 := by positivity
    nlinarith
  have hlhs_cont : Continuous (fun p : ℝ × ℝ => f p * v p ^ 2 * eta R p ^ 2) :=
    hfv_cont.mul (heta_cont.pow 2)
  have hG_cont : Continuous (fun p : ℝ × ℝ => etaX R p ^ 2 + etaY R p ^ 2) :=
    (hetaX_cont.pow 2).add (hetaY_cont.pow 2)
  have hdiv_cont : Continuous (fun p : ℝ × ℝ => W1x p + W2y p) := hW1x_cont.add hW2y_cont
  have hrhs_cont : Continuous (fun p : ℝ × ℝ =>
      (W1x p + W2y p) + M ^ 2 * (etaX R p ^ 2 + etaY R p ^ 2)) :=
    hdiv_cont.add (continuous_const.mul hG_cont)
  have hint_le :
      (∫ x in (-L)..L, ∫ y in (-L)..L, f (x, y) * v (x, y) ^ 2 * eta R (x, y) ^ 2) ≤
      (∫ x in (-L)..L, ∫ y in (-L)..L,
        ((W1x (x, y) + W2y (x, y)) + M ^ 2 * (etaX R (x, y) ^ 2 + etaY R (x, y) ^ 2))) := by
    refine intervalIntegral.integral_mono_on (by linarith)
      ((continuous_parametric_pair hlhs_cont (-L) L).intervalIntegrable _ _)
      ((continuous_parametric_pair hrhs_cont (-L) L).intervalIntegrable _ _)
      fun x _ => ?_
    exact intervalIntegral.integral_mono_on (by linarith)
      ((hlhs_cont.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _)
      ((hrhs_cont.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _)
      fun y _ => hpw (x, y)
  have hrhs_eq :
      (∫ x in (-L)..L, ∫ y in (-L)..L,
        ((W1x (x, y) + W2y (x, y)) + M ^ 2 * (etaX R (x, y) ^ 2 + etaY R (x, y) ^ 2))) =
      M ^ 2 * ∫ x in (-L)..L, ∫ y in (-L)..L, (etaX R (x, y) ^ 2 + etaY R (x, y) ^ 2) := by
    have hinner : ∀ x : ℝ,
        (∫ y in (-L)..L,
          ((W1x (x, y) + W2y (x, y)) + M ^ 2 * (etaX R (x, y) ^ 2 + etaY R (x, y) ^ 2))) =
        (∫ y in (-L)..L, (W1x (x, y) + W2y (x, y))) +
        M ^ 2 * (∫ y in (-L)..L, (etaX R (x, y) ^ 2 + etaY R (x, y) ^ 2)) := by
      intro x
      have hi1 : IntervalIntegrable (fun y => W1x (x, y) + W2y (x, y)) volume (-L) L :=
        (hdiv_cont.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
      have hi2 : IntervalIntegrable (fun y => M ^ 2 * (etaX R (x, y) ^ 2 + etaY R (x, y) ^ 2))
          volume (-L) L :=
        ((continuous_const.mul hG_cont).comp
          (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
      rw [intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_const_mul]
    simp_rw [hinner]
    have ho1 : IntervalIntegrable (fun x => ∫ y in (-L)..L, (W1x (x, y) + W2y (x, y)))
        volume (-L) L :=
      (continuous_parametric_pair hdiv_cont (-L) L).intervalIntegrable _ _
    have ho2 : IntervalIntegrable (fun x =>
        M ^ 2 * ∫ y in (-L)..L, (etaX R (x, y) ^ 2 + etaY R (x, y) ^ 2)) volume (-L) L :=
      (continuous_const.mul (continuous_parametric_pair hG_cont (-L) L)).intervalIntegrable _ _
    rw [intervalIntegral.integral_add ho1 ho2,
      div_integral_eq_zero hL_pos hW1x_cont hW2y_cont hW1_deriv hW2_deriv hW1_bdry hW2_bdry,
      zero_add, intervalIntegral.integral_const_mul]
  have hupper : (∫ x in (-L)..L, ∫ y in (-L)..L, f (x, y) * v (x, y) ^ 2 * eta R (x, y) ^ 2) ≤
      K / Real.log R := by
    rw [hrhs_eq] at hint_le
    calc (∫ x in (-L)..L, ∫ y in (-L)..L, f (x, y) * v (x, y) ^ 2 * eta R (x, y) ^ 2)
        ≤ M ^ 2 * ∫ x in (-L)..L, ∫ y in (-L)..L, (etaX R (x, y) ^ 2 + etaY R (x, y) ^ 2) :=
          hint_le
      _ ≤ M ^ 2 * (18 * Real.pi * Real.sqrt 2 / Real.log R) :=
          mul_le_mul_of_nonneg_left (energy_bound hR2) (sq_nonneg M)
      _ = K / Real.log R := by dsimp only [K]; ring
  have hupper_lt : K / Real.log R < c * (2 * r) ^ 2 := by
    have hlog_ge : K / (c * (2 * r) ^ 2) + 1 ≤ Real.log R := by
      have hexp_le : Real.exp (K / (c * (2 * r) ^ 2) + 1) ≤ R := le_max_right _ _
      have := Real.log_le_log (Real.exp_pos _) hexp_le
      rwa [Real.log_exp] at this
    have hdenom_pos : 0 < c * (2 * r) ^ 2 := by positivity
    rw [div_lt_iff₀ hlogR_pos]
    have h1 : K / (c * (2 * r) ^ 2) < Real.log R := by linarith
    have h2 := (div_lt_iff₀ hdenom_pos).mp h1
    linarith
  have hbox_sub_L : -L ≤ p₀.1 - r ∧ p₀.1 + r ≤ L ∧ -L ≤ p₀.2 - r ∧ p₀.2 + r ≤ L := by
    have hR1_le : |p₀.1| + |p₀.2| + 2 * r + 1 ≤ R :=
      (le_max_right 2 _).trans (le_max_left _ _)
    have hR_le_L : R ≤ L := by dsimp only [L]; nlinarith
    have h1 := neg_abs_le p₀.1
    have h2 := le_abs_self p₀.1
    have h3 := neg_abs_le p₀.2
    have h4 := le_abs_self p₀.2
    refine ⟨by linarith, by linarith, by linarith, by linarith⟩
  have hbox_eta : ∀ x ∈ Set.Icc (p₀.1 - r) (p₀.1 + r), ∀ y ∈ Set.Icc (p₀.2 - r) (p₀.2 + r),
      eta R (x, y) = 1 := by
    intro x hx y hy
    have hR1_le : |p₀.1| + |p₀.2| + 2 * r + 1 ≤ R :=
      (le_max_right 2 _).trans (le_max_left _ _)
    have hx_abs : |x| ≤ |p₀.1| + r := by
      rw [abs_le]
      constructor <;> linarith [hx.1, hx.2, neg_abs_le p₀.1, le_abs_self p₀.1]
    have hy_abs : |y| ≤ |p₀.2| + r := by
      rw [abs_le]
      constructor <;> linarith [hy.1, hy.2, neg_abs_le p₀.2, le_abs_self p₀.2]
    have hsq_le : x ^ 2 + y ^ 2 ≤ R ^ 2 := by
      have hsum_le : |x| + |y| ≤ R := by linarith
      nlinarith [sq_abs x, sq_abs y, abs_nonneg x, abs_nonneg y]
    simp [eta, hsq_le]
  have hlower : c * (2 * r) ^ 2 ≤
      ∫ x in (-L)..L, ∫ y in (-L)..L, f (x, y) * v (x, y) ^ 2 * eta R (x, y) ^ 2 := by
    have hnn : ∀ p : ℝ × ℝ, 0 ≤ f p * v p ^ 2 * eta R p ^ 2 := fun p =>
      mul_nonneg (mul_nonneg (hf_nonneg p) (sq_nonneg _)) (sq_nonneg _)
    have hinner_ge : ∀ x ∈ Set.Icc (p₀.1 - r) (p₀.1 + r),
        c * (2 * r) ≤ ∫ y in (-L)..L, f (x, y) * v (x, y) ^ 2 * eta R (x, y) ^ 2 := by
      intro x hx
      have hc_y : Continuous (fun y : ℝ => f (x, y) * v (x, y) ^ 2 * eta R (x, y) ^ 2) :=
        hlhs_cont.comp (continuous_const.prodMk continuous_id)
      have hsub1 : ∫ y in (p₀.2 - r)..(p₀.2 + r), f (x, y) * v (x, y) ^ 2 * eta R (x, y) ^ 2 ≤
          ∫ y in (-L)..L, f (x, y) * v (x, y) ^ 2 * eta R (x, y) ^ 2 := by
        have h1 := intervalIntegral.integral_add_adjacent_intervals
          (hc_y.intervalIntegrable (μ := volume) (-L) (p₀.2 - r))
          (hc_y.intervalIntegrable (μ := volume) (p₀.2 - r) (p₀.2 + r))
        have h2 := intervalIntegral.integral_add_adjacent_intervals
          (hc_y.intervalIntegrable (μ := volume) (-L) (p₀.2 + r))
          (hc_y.intervalIntegrable (μ := volume) (p₀.2 + r) L)
        have hnn1 : 0 ≤ ∫ y in (-L)..(p₀.2 - r), f (x, y) * v (x, y) ^ 2 * eta R (x, y) ^ 2 :=
          intervalIntegral.integral_nonneg hbox_sub_L.2.2.1 (fun y _ => hnn (x, y))
        have hnn2 : 0 ≤ ∫ y in (p₀.2 + r)..L, f (x, y) * v (x, y) ^ 2 * eta R (x, y) ^ 2 :=
          intervalIntegral.integral_nonneg hbox_sub_L.2.2.2 (fun y _ => hnn (x, y))
        linarith
      have hsub2 : c * (2 * r) ≤
          ∫ y in (p₀.2 - r)..(p₀.2 + r), f (x, y) * v (x, y) ^ 2 * eta R (x, y) ^ 2 := by
        have hconst_int : ∫ _y in (p₀.2 - r)..(p₀.2 + r), c = c * (2 * r) := by
          rw [intervalIntegral.integral_const, smul_eq_mul]
          ring
        rw [← hconst_int]
        refine intervalIntegral.integral_mono_on (by linarith)
          intervalIntegrable_const (hc_y.intervalIntegrable _ _) fun y hy => ?_
        rw [hbox_eta x hx y hy, one_pow, mul_one]
        exact hbox_pos x hx y hy
      exact hsub2.trans hsub1
    have houter_cont : Continuous (fun x : ℝ =>
        ∫ y in (-L)..L, f (x, y) * v (x, y) ^ 2 * eta R (x, y) ^ 2) :=
      continuous_parametric_pair hlhs_cont (-L) L
    have houter_nn : ∀ x : ℝ,
        0 ≤ ∫ y in (-L)..L, f (x, y) * v (x, y) ^ 2 * eta R (x, y) ^ 2 := fun x =>
      intervalIntegral.integral_nonneg (by linarith) (fun y _ => hnn (x, y))
    have hsub1 : ∫ x in (p₀.1 - r)..(p₀.1 + r),
          (∫ y in (-L)..L, f (x, y) * v (x, y) ^ 2 * eta R (x, y) ^ 2) ≤
        ∫ x in (-L)..L, (∫ y in (-L)..L, f (x, y) * v (x, y) ^ 2 * eta R (x, y) ^ 2) := by
      have h1 := intervalIntegral.integral_add_adjacent_intervals
        (houter_cont.intervalIntegrable (μ := volume) (-L) (p₀.1 - r))
        (houter_cont.intervalIntegrable (μ := volume) (p₀.1 - r) (p₀.1 + r))
      have h2 := intervalIntegral.integral_add_adjacent_intervals
        (houter_cont.intervalIntegrable (μ := volume) (-L) (p₀.1 + r))
        (houter_cont.intervalIntegrable (μ := volume) (p₀.1 + r) L)
      have hnn1 : 0 ≤ ∫ x in (-L)..(p₀.1 - r),
          (∫ y in (-L)..L, f (x, y) * v (x, y) ^ 2 * eta R (x, y) ^ 2) :=
        intervalIntegral.integral_nonneg hbox_sub_L.1 (fun x _ => houter_nn x)
      have hnn2 : 0 ≤ ∫ x in (p₀.1 + r)..L,
          (∫ y in (-L)..L, f (x, y) * v (x, y) ^ 2 * eta R (x, y) ^ 2) :=
        intervalIntegral.integral_nonneg hbox_sub_L.2.1 (fun x _ => houter_nn x)
      linarith
    have hsub2 : c * (2 * r) ^ 2 ≤ ∫ x in (p₀.1 - r)..(p₀.1 + r),
        (∫ y in (-L)..L, f (x, y) * v (x, y) ^ 2 * eta R (x, y) ^ 2) := by
      have hconst_int : ∫ _x in (p₀.1 - r)..(p₀.1 + r), (c * (2 * r)) = c * (2 * r) ^ 2 := by
        rw [intervalIntegral.integral_const, smul_eq_mul]
        ring
      rw [← hconst_int]
      exact intervalIntegral.integral_mono_on (by linarith)
        intervalIntegrable_const (houter_cont.intervalIntegrable _ _) hinner_ge
    exact hsub2.trans hsub1
  linarith
