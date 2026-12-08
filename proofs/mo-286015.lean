import OMAStatements.S_mo_286015
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

noncomputable section

namespace MO286015Proof

open MeasureTheory Set Filter Topology OMA.S_mo_286015

/-! ### Section 1: Explicit `C²` even radial cutoff `chi` supported in `(-1/4, 1/4)` -/

/-- Auxiliary polynomial `q(s) = (1 - 512 s³)³` vanishing to second order of derivative at
`s = 0` (value `1`) and at `s = 1/8` (value `0`). -/
def polyQ (s : ℝ) : ℝ := (1 - 512 * s ^ 3) ^ 3

def polyQ1 (s : ℝ) : ℝ := -4608 * s ^ 2 * (1 - 512 * s ^ 3) ^ 2

def polyQ2 (s : ℝ) : ℝ :=
  -9216 * s * (1 - 512 * s ^ 3) ^ 2 + 14155776 * s ^ 4 * (1 - 512 * s ^ 3)

lemma hasDerivAt_polyQ (s : ℝ) : HasDerivAt polyQ (polyQ1 s) s := by
  have h1 : HasDerivAt (fun t : ℝ => 1 - 512 * t ^ 3) (-1536 * s ^ 2) s := by
    have hp := (hasDerivAt_pow 3 s).const_mul (512 : ℝ)
    exact ((hasDerivAt_const s (1 : ℝ)).sub hp).congr_deriv (by ring)
  exact (h1.pow 3).congr_deriv (by unfold polyQ1; ring)

lemma hasDerivAt_polyQ1 (s : ℝ) : HasDerivAt polyQ1 (polyQ2 s) s := by
  have ha : HasDerivAt (fun t : ℝ => -4608 * t ^ 2) (-9216 * s) s :=
    ((hasDerivAt_pow 2 s).const_mul (-4608 : ℝ)).congr_deriv (by ring)
  have hb0 : HasDerivAt (fun t : ℝ => 1 - 512 * t ^ 3) (-1536 * s ^ 2) s :=
    ((hasDerivAt_const s (1 : ℝ)).sub ((hasDerivAt_pow 3 s).const_mul (512 : ℝ))).congr_deriv
      (by ring)
  have hb : HasDerivAt (fun t : ℝ => (1 - 512 * t ^ 3) ^ 2)
      (2 * (1 - 512 * s ^ 3) * (-1536 * s ^ 2)) s :=
    (hb0.pow 2).congr_deriv (by ring)
  exact (ha.mul hb).congr_deriv (by unfold polyQ2; ring)

/-- One-sided `C²` transition equal to `1` for `t ≤ 1/8`, `polyQ (t - 1/8)` on `[1/8, 1/4]`,
and `0` for `t ≥ 1/4`. -/
def halfChi (t : ℝ) : ℝ :=
  if t ≤ 1 / 8 then 1
  else if t ≤ 1 / 4 then polyQ (t - 1 / 8)
  else 0

def halfChi1 (t : ℝ) : ℝ :=
  if t ≤ 1 / 8 then 0
  else if t ≤ 1 / 4 then polyQ1 (t - 1 / 8)
  else 0

def halfChi2 (t : ℝ) : ℝ :=
  if t ≤ 1 / 8 then 0
  else if t ≤ 1 / 4 then polyQ2 (t - 1 / 8)
  else 0

lemma halfChi_of_le {t : ℝ} (h : t ≤ 1 / 8) : halfChi t = 1 := if_pos h
lemma halfChi_of_mid {t : ℝ} (h1 : 1 / 8 < t) (h2 : t ≤ 1 / 4) :
    halfChi t = polyQ (t - 1 / 8) := by
  unfold halfChi; rw [if_neg (not_le.mpr h1), if_pos h2]
lemma halfChi_of_ge {t : ℝ} (h : 1 / 4 ≤ t) : halfChi t = 0 := by
  unfold halfChi
  rcases eq_or_lt_of_le h with rfl | hgt
  · rw [if_neg (by norm_num), if_pos le_rfl]; unfold polyQ; norm_num
  · rw [if_neg (by linarith), if_neg (not_le.mpr hgt)]

lemma halfChi1_of_le {t : ℝ} (h : t ≤ 1 / 8) : halfChi1 t = 0 := if_pos h
lemma halfChi1_of_mid {t : ℝ} (h1 : 1 / 8 < t) (h2 : t ≤ 1 / 4) :
    halfChi1 t = polyQ1 (t - 1 / 8) := by
  unfold halfChi1; rw [if_neg (not_le.mpr h1), if_pos h2]
lemma halfChi1_of_ge {t : ℝ} (h : 1 / 4 ≤ t) : halfChi1 t = 0 := by
  unfold halfChi1
  rcases eq_or_lt_of_le h with rfl | hgt
  · rw [if_neg (by norm_num), if_pos le_rfl]; unfold polyQ1; norm_num
  · rw [if_neg (by linarith), if_neg (not_le.mpr hgt)]

lemma halfChi2_of_le {t : ℝ} (h : t ≤ 1 / 8) : halfChi2 t = 0 := if_pos h
lemma halfChi2_of_mid {t : ℝ} (h1 : 1 / 8 < t) (h2 : t ≤ 1 / 4) :
    halfChi2 t = polyQ2 (t - 1 / 8) := by
  unfold halfChi2; rw [if_neg (not_le.mpr h1), if_pos h2]
lemma halfChi2_of_ge {t : ℝ} (h : 1 / 4 ≤ t) : halfChi2 t = 0 := by
  unfold halfChi2
  rcases eq_or_lt_of_le h with rfl | hgt
  · rw [if_neg (by norm_num), if_pos le_rfl]; unfold polyQ2; norm_num
  · rw [if_neg (by linarith), if_neg (not_le.mpr hgt)]

lemma continuous_halfChi2 : Continuous halfChi2 := by
  have h1 : Continuous fun t : ℝ => if t ≤ 1 / 4 then polyQ2 (t - 1 / 8) else (0 : ℝ) := by
    refine Continuous.if_le (by unfold polyQ2; fun_prop) continuous_const
      continuous_id continuous_const fun t ht => ?_
    subst ht; unfold polyQ2; norm_num
  refine Continuous.if_le continuous_const h1 continuous_id continuous_const fun t ht => ?_
  subst ht
  rw [if_pos (by norm_num : (1 / 8 : ℝ) ≤ 1 / 4), sub_self]
  unfold polyQ2; norm_num

lemma hasDerivAt_halfChi (t : ℝ) : HasDerivAt halfChi (halfChi1 t) t := by
  rcases lt_trichotomy t (1 / 8) with hlt | rfl | hgt
  · have hev : halfChi =ᶠ[𝓝 t] fun _ => (1 : ℝ) :=
      Filter.eventually_of_mem (Iio_mem_nhds hlt) fun s (hs : s < 1 / 8) => by
        exact halfChi_of_le hs.le
    have h0 : halfChi1 t = 0 := by exact halfChi1_of_le hlt.le
    rw [h0]
    exact (hasDerivAt_const t (1 : ℝ)).congr_of_eventuallyEq hev
  · have h0 : halfChi1 (1 / 8) = 0 := halfChi1_of_le le_rfl
    rw [h0, hasDerivAt_iff_isLittleO_nhds_zero]
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    have hδ : 0 < min (1 / 8 : ℝ) (c / 4608) := by positivity
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ] with h hh
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hh
    have hh1 : |h| < 1 / 8 := lt_of_lt_of_le hh (min_le_left _ _)
    have hh2 : |h| < c / 4608 := lt_of_lt_of_le hh (min_le_right _ _)
    have hval0 : halfChi (1 / 8) = 1 := halfChi_of_le le_rfl
    rw [hval0]
    simp only [smul_zero, sub_zero, Real.norm_eq_abs]
    by_cases hle : h ≤ 0
    · have : halfChi (1 / 8 + h) = 1 := halfChi_of_le (by linarith)
      rw [this, sub_self, abs_zero]; positivity
    · push Not at hle
      have hlt4 : 1 / 8 + h < 1 / 4 := by linarith [(abs_lt.mp hh1).2]
      have hnl : ¬ (1 / 8 + h ≤ 1 / 8) := by linarith
      have hv : halfChi (1 / 8 + h) = polyQ h := by
        rw [halfChi_of_mid (by linarith) hlt4.le]; congr 1; ring
      rw [hv]
      have h01 : 0 ≤ 1 - 512 * h ^ 3 ∧ 1 - 512 * h ^ 3 ≤ 1 := by
        have hcube : h ^ 3 ≤ (1 / 8 : ℝ) ^ 3 :=
          pow_le_pow_left₀ hle.le (abs_lt.mp hh1).2.le 3
        constructor <;> nlinarith [pow_nonneg hle.le 3]
      have hsub : |polyQ h - 1| ≤ 1536 * h ^ 3 := by
        have hfac : polyQ h - 1 =
            -512 * h ^ 3 * ((1 - 512 * h ^ 3) ^ 2 + (1 - 512 * h ^ 3) + 1) := by
          unfold polyQ; ring
        have hsum : 0 ≤ (1 - 512 * h ^ 3) ^ 2 + (1 - 512 * h ^ 3) + 1 ∧
            (1 - 512 * h ^ 3) ^ 2 + (1 - 512 * h ^ 3) + 1 ≤ 3 := by
          constructor <;> nlinarith [h01.1, h01.2]
        rw [hfac, abs_mul, abs_of_nonneg hsum.1]
        have : |-512 * h ^ 3| = 512 * h ^ 3 := by
          rw [abs_mul, show |(-512 : ℝ)| = 512 by norm_num, abs_of_nonneg (pow_nonneg hle.le 3)]
        rw [this]; nlinarith [pow_nonneg hle.le 3]
      rw [abs_of_pos hle] at hh1 hh2 ⊢
      have hc_gt : h * 4608 < c := (lt_div_iff₀ (by norm_num : (0 : ℝ) < 4608)).mp hh2
      have hh_sq : h ^ 2 ≤ h := by nlinarith
      nlinarith
  · rcases lt_trichotomy t (1 / 4) with hlt4 | rfl | hgt4
    · have hev : halfChi =ᶠ[𝓝 t] fun s => polyQ (s - 1 / 8) :=
        Filter.eventually_of_mem (Ioo_mem_nhds hgt hlt4) fun s hs => by
          exact halfChi_of_mid hs.1 hs.2.le
      have hv : halfChi1 t = polyQ1 (t - 1 / 8) := by
        exact halfChi1_of_mid hgt hlt4.le
      rw [hv]
      have hd := ((hasDerivAt_polyQ (t - 1 / 8)).comp t
        ((hasDerivAt_id' t).sub_const (1 / 8 : ℝ))).congr_deriv (by ring)
      exact hd.congr_of_eventuallyEq hev
    · have h0 : halfChi1 (1 / 4) = 0 := halfChi1_of_ge le_rfl
      rw [h0, hasDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
      intro c hc
      have hδ : 0 < min (1 / 8 : ℝ) (c / 2000) := by positivity
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ] with h hh
      rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hh
      have hh1 : |h| < 1 / 8 := lt_of_lt_of_le hh (min_le_left _ _)
      have hh2 : |h| < c / 2000 := lt_of_lt_of_le hh (min_le_right _ _)
      have hv0 : halfChi (1 / 4) = 0 := halfChi_of_ge le_rfl
      rw [hv0]
      simp only [sub_zero, smul_zero, Real.norm_eq_abs]
      by_cases hge : 0 ≤ h
      · have hv : halfChi (1 / 4 + h) = 0 := by
          exact halfChi_of_ge (by linarith)
        rw [hv, abs_zero]; positivity
      · push Not at hge
        have hgt8 : 1 / 8 < 1 / 4 + h := by linarith [(abs_lt.mp hh1).1]
        have hlt4 : 1 / 4 + h < 1 / 4 := by linarith
        have hv : halfChi (1 / 4 + h) = polyQ (1 / 8 + h) := by
          have : 1 / 4 + h - 1 / 8 = 1 / 8 + h := by ring
          rw [halfChi_of_mid hgt8 hlt4.le, this]
        rw [hv]
        set a : ℝ := -h
        have hap : 0 < a := by dsimp only [a]; linarith
        have ha8 : a < 1 / 8 := by
          have : |h| = a := by dsimp only [a]; exact abs_of_neg hge
          linarith
        have hfac : 1 - 512 * (1 / 8 + h) ^ 3 =
            a * (512 * (3 / 64 - 3 / 8 * a + a ^ 2)) := by
          dsimp only [a]; ring
        have hmid : 0 ≤ 512 * (3 / 64 - 3 / 8 * a + a ^ 2) ∧
            512 * (3 / 64 - 3 / 8 * a + a ^ 2) ≤ 24 := by
          constructor <;> nlinarith
        have hbd1 : |1 - 512 * (1 / 8 + h) ^ 3| ≤ 24 * a := by
          rw [hfac, abs_mul, abs_of_pos hap, abs_of_nonneg hmid.1]; nlinarith
        have hbd2 : |1 - 512 * (1 / 8 + h) ^ 3| ≤ 3 := by linarith
        have hbd3 : |polyQ (1 / 8 + h)| ≤ 2000 * a ^ 2 := by
          unfold polyQ
          rw [abs_pow]
          set q := |1 - 512 * (1 / 8 + h) ^ 3|
          have hq0 : 0 ≤ q := abs_nonneg _
          have hq2b : q * q ≤ 72 * a := by nlinarith
          have hq3 : q ^ 3 = (q * q) * q := by ring
          rw [hq3]
          nlinarith [mul_le_mul hq2b hbd1 hq0 (by positivity : 0 ≤ 72 * a)]
        have habs : |h| = a := by dsimp only [a]; exact abs_of_neg hge
        rw [habs] at hh2 ⊢
        have : a * 2000 < c := (lt_div_iff₀ (by norm_num : (0 : ℝ) < 2000)).mp hh2
        nlinarith
    · have hev : halfChi =ᶠ[𝓝 t] fun _ => (0 : ℝ) :=
        Filter.eventually_of_mem (Ioi_mem_nhds hgt4) fun s (hs : 1 / 4 < s) => by
          exact halfChi_of_ge hs.le
      have h0 : halfChi1 t = 0 := by
        exact halfChi1_of_ge hgt4.le
      rw [h0]
      exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hev

lemma hasDerivAt_halfChi1 (t : ℝ) : HasDerivAt halfChi1 (halfChi2 t) t := by
  rcases lt_trichotomy t (1 / 8) with hlt | rfl | hgt
  · have hev : halfChi1 =ᶠ[𝓝 t] fun _ => (0 : ℝ) :=
      Filter.eventually_of_mem (Iio_mem_nhds hlt) fun s (hs : s < 1 / 8) => by
        exact halfChi1_of_le hs.le
    have h0 : halfChi2 t = 0 := by exact halfChi2_of_le hlt.le
    rw [h0]
    exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hev
  · have h0 : halfChi2 (1 / 8) = 0 := halfChi2_of_le le_rfl
    rw [h0, hasDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
    intro c hc
    have hδ : 0 < min (1 / 8 : ℝ) (c / 5000) := by positivity
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ] with h hh
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hh
    have hh1 : |h| < 1 / 8 := lt_of_lt_of_le hh (min_le_left _ _)
    have hh2 : |h| < c / 5000 := lt_of_lt_of_le hh (min_le_right _ _)
    have hv0 : halfChi1 (1 / 8) = 0 := halfChi1_of_le le_rfl
    rw [hv0]
    simp only [sub_zero, smul_zero, Real.norm_eq_abs]
    by_cases hle : h ≤ 0
    · have : halfChi1 (1 / 8 + h) = 0 := halfChi1_of_le (by linarith)
      rw [this, abs_zero]; positivity
    · push Not at hle
      have hlt4 : 1 / 8 + h < 1 / 4 := by linarith [(abs_lt.mp hh1).2]
      have hv : halfChi1 (1 / 8 + h) = polyQ1 h := by
        rw [halfChi1_of_mid (by linarith) hlt4.le]; congr 1; ring
      rw [hv]; unfold polyQ1
      have h01 : 0 ≤ 1 - 512 * h ^ 3 ∧ 1 - 512 * h ^ 3 ≤ 1 := by
        have hcube : h ^ 3 ≤ (1 / 8 : ℝ) ^ 3 :=
          pow_le_pow_left₀ hle.le (abs_lt.mp hh1).2.le 3
        constructor <;> nlinarith [pow_nonneg hle.le 3]
      have hsq : (1 - 512 * h ^ 3) ^ 2 ≤ 1 := by nlinarith
      rw [abs_mul, abs_mul, show |(-4608 : ℝ)| = 4608 by norm_num,
        abs_of_nonneg (sq_nonneg h), abs_of_nonneg (sq_nonneg _), abs_of_pos hle]
      rw [abs_of_pos hle] at hh2
      have : h * 5000 < c := (lt_div_iff₀ (by norm_num : (0 : ℝ) < 5000)).mp hh2
      nlinarith
  · rcases lt_trichotomy t (1 / 4) with hlt4 | rfl | hgt4
    · have hev : halfChi1 =ᶠ[𝓝 t] fun s => polyQ1 (s - 1 / 8) :=
        Filter.eventually_of_mem (Ioo_mem_nhds hgt hlt4) fun s hs => by
          exact halfChi1_of_mid hs.1 hs.2.le
      have hv : halfChi2 t = polyQ2 (t - 1 / 8) := by
        exact halfChi2_of_mid hgt hlt4.le
      rw [hv]
      have hsub : HasDerivAt (fun s : ℝ => s - 1 / 8) 1 t :=
        (hasDerivAt_id' t).sub_const (1 / 8 : ℝ)
      have hcomp : HasDerivAt (polyQ1 ∘ fun s : ℝ => s - 1 / 8) (polyQ2 (t - 1 / 8)) t :=
        ((hasDerivAt_polyQ1 (t - 1 / 8)).comp t hsub).congr_deriv (by ring)
      exact hcomp.congr_of_eventuallyEq hev
    · have h0 : halfChi2 (1 / 4) = 0 := halfChi2_of_ge le_rfl
      rw [h0, hasDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
      intro c hc
      have hδ : 0 < min (1 / 8 : ℝ) (c / 50000) := by positivity
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ] with h hh
      rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hh
      have hh1 : |h| < 1 / 8 := lt_of_lt_of_le hh (min_le_left _ _)
      have hh2 : |h| < c / 50000 := lt_of_lt_of_le hh (min_le_right _ _)
      have hv0 : halfChi1 (1 / 4) = 0 := halfChi1_of_ge le_rfl
      rw [hv0]
      simp only [sub_zero, smul_zero, Real.norm_eq_abs]
      by_cases hge : 0 ≤ h
      · have hv : halfChi1 (1 / 4 + h) = 0 := by
          exact halfChi1_of_ge (by linarith)
        rw [hv, abs_zero]; positivity
      · push Not at hge
        set a : ℝ := -h
        have hap : 0 < a := by dsimp only [a]; linarith
        have ha8 : a < 1 / 8 := by
          have : |h| = a := by dsimp only [a]; exact abs_of_neg hge
          linarith
        have hgt8 : 1 / 8 < 1 / 4 + h := by linarith
        have hlt4 : 1 / 4 + h < 1 / 4 := by linarith
        have hv : halfChi1 (1 / 4 + h) = polyQ1 (1 / 8 + h) := by
          have : 1 / 4 + h - 1 / 8 = 1 / 8 + h := by ring
          rw [halfChi1_of_mid hgt8 hlt4.le, this]
        rw [hv]; unfold polyQ1
        have hfac : 1 - 512 * (1 / 8 + h) ^ 3 =
            a * (512 * (3 / 64 - 3 / 8 * a + a ^ 2)) := by
          dsimp only [a]; ring
        have hmid : 0 ≤ 512 * (3 / 64 - 3 / 8 * a + a ^ 2) ∧
            512 * (3 / 64 - 3 / 8 * a + a ^ 2) ≤ 24 := by
          constructor <;> nlinarith
        have hbd1 : |1 - 512 * (1 / 8 + h) ^ 3| ≤ 24 * a := by
          rw [hfac, abs_mul, abs_of_pos hap, abs_of_nonneg hmid.1]; nlinarith
        have hs_sq : (1 / 8 + h) ^ 2 ≤ 1 / 64 := by dsimp only [a] at ha8; nlinarith
        rw [abs_mul, abs_mul, show |(-4608 : ℝ)| = 4608 by norm_num,
          abs_of_nonneg (sq_nonneg (1 / 8 + h)), abs_pow]
        have habs : |h| = a := by dsimp only [a]; exact abs_of_neg hge
        rw [habs] at hh2 ⊢
        have : a * 50000 < c := (lt_div_iff₀ (by norm_num : (0 : ℝ) < 50000)).mp hh2
        have hsq_bd : |1 - 512 * (1 / 8 + h) ^ 3| ^ 2 ≤ 576 * a ^ 2 := by
          nlinarith [abs_nonneg (1 - 512 * (1 / 8 + h) ^ 3)]
        nlinarith
    · have hev : halfChi1 =ᶠ[𝓝 t] fun _ => (0 : ℝ) :=
        Filter.eventually_of_mem (Ioi_mem_nhds hgt4) fun s (hs : 1 / 4 < s) => by
          exact halfChi1_of_ge hs.le
      have h0 : halfChi2 t = 0 := by
        exact halfChi2_of_ge hgt4.le
      rw [h0]
      exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hev

/-- Smooth (`C²`) even cutoff `chi : ℝ → ℝ` equal to `1` on `[-1/8, 1/8]` and `0` outside
`(-1/4, 1/4)`. -/
def chi (u : ℝ) : ℝ := halfChi u * halfChi (-u)

def chi1 (u : ℝ) : ℝ := halfChi1 u * halfChi (-u) - halfChi u * halfChi1 (-u)

def chi2 (u : ℝ) : ℝ :=
  halfChi2 u * halfChi (-u) - 2 * halfChi1 u * halfChi1 (-u) + halfChi u * halfChi2 (-u)

lemma chi_eq_halfChi_abs (u : ℝ) : chi u = halfChi |u| := by
  unfold chi
  by_cases hu : 0 ≤ u
  · rw [abs_of_nonneg hu]
    have : halfChi (-u) = 1 := by exact halfChi_of_le (by linarith)
    rw [this, mul_one]
  · push Not at hu
    rw [abs_of_neg hu]
    have : halfChi u = 1 := by exact halfChi_of_le (by linarith)
    rw [this, one_mul]

lemma chi_even (u : ℝ) : chi (-u) = chi u := by
  rw [chi_eq_halfChi_abs, chi_eq_halfChi_abs, abs_neg]

lemma chi_eq_one {u : ℝ} (hu : |u| ≤ 1 / 8) : chi u = 1 := by
  rw [chi_eq_halfChi_abs]; exact halfChi_of_le hu

lemma chi_eq_zero {u : ℝ} (hu : 1 / 4 ≤ |u|) : chi u = 0 := by
  rw [chi_eq_halfChi_abs]
  exact halfChi_of_ge hu

lemma chi1_eq_zero {u : ℝ} (hu : 1 / 4 ≤ |u|) : chi1 u = 0 := by
  unfold chi1
  rcases le_total 0 u with h0 | h0
  · rw [abs_of_nonneg h0] at hu
    have h1 : halfChi u = 0 := by
      exact halfChi_of_ge hu
    have h2 : halfChi1 u = 0 := by
      exact halfChi1_of_ge hu
    simp [h1, h2]
  · rw [abs_of_nonpos h0] at hu
    have h1 : halfChi (-u) = 0 := by
      exact halfChi_of_ge hu
    have h2 : halfChi1 (-u) = 0 := by
      exact halfChi1_of_ge hu
    simp [h1, h2]

lemma chi_bounds (u : ℝ) : 0 ≤ chi u ∧ chi u ≤ 1 := by
  rw [chi_eq_halfChi_abs]
  unfold halfChi
  split_ifs with h1 h2
  · exact ⟨zero_le_one, le_rfl⟩
  · push Not at h1
    set s := |u| - 1 / 8
    have hs0 : 0 < s := by dsimp only [s]; linarith
    have hs1 : s ≤ 1 / 8 := by dsimp only [s]; linarith
    have hc : 0 ≤ 1 - 512 * s ^ 3 ∧ 1 - 512 * s ^ 3 ≤ 1 := by
      have : s ^ 3 ≤ (1 / 8 : ℝ) ^ 3 := pow_le_pow_left₀ hs0.le hs1 3
      constructor <;> nlinarith [pow_nonneg hs0.le 3]
    unfold polyQ
    exact ⟨pow_nonneg hc.1 3, pow_le_one₀ hc.1 hc.2⟩
  · exact ⟨le_rfl, zero_le_one⟩

lemma hasDerivAt_chi (u : ℝ) : HasDerivAt chi (chi1 u) u := by
  have h1 := hasDerivAt_halfChi u
  have h2 : HasDerivAt (fun t : ℝ => halfChi (-t)) (-halfChi1 (-u)) u :=
    ((hasDerivAt_halfChi (-u)).comp u (hasDerivAt_neg' u)).congr_deriv (by ring)
  exact (h1.mul h2).congr_deriv (by unfold chi1; ring)

lemma hasDerivAt_chi1 (u : ℝ) : HasDerivAt chi1 (chi2 u) u := by
  have ha := hasDerivAt_halfChi u
  have ha1 := hasDerivAt_halfChi1 u
  have hb : HasDerivAt (fun t : ℝ => halfChi (-t)) (-halfChi1 (-u)) u :=
    ((hasDerivAt_halfChi (-u)).comp u (hasDerivAt_neg' u)).congr_deriv (by ring)
  have hb1 : HasDerivAt (fun t : ℝ => halfChi1 (-t)) (-halfChi2 (-u)) u :=
    ((hasDerivAt_halfChi1 (-u)).comp u (hasDerivAt_neg' u)).congr_deriv (by ring)
  exact ((ha1.mul hb).sub (ha.mul hb1)).congr_deriv (by unfold chi2; ring)

lemma continuous_chi : Continuous chi :=
  continuous_iff_continuousAt.mpr fun x => (hasDerivAt_chi x).continuousAt

lemma continuous_chi1 : Continuous chi1 :=
  continuous_iff_continuousAt.mpr fun x => (hasDerivAt_chi1 x).continuousAt

lemma continuous_chi2 : Continuous chi2 := by
  have hc0 : Continuous halfChi :=
    continuous_iff_continuousAt.mpr fun x => (hasDerivAt_halfChi x).continuousAt
  have hc1 : Continuous halfChi1 :=
    continuous_iff_continuousAt.mpr fun x => (hasDerivAt_halfChi1 x).continuousAt
  have hc2 : Continuous halfChi2 := continuous_halfChi2
  unfold chi2
  fun_prop

lemma abs_chi1_le (u : ℝ) : |chi1 u| ≤ 100 := by
  have hb0 : ∀ t : ℝ, |halfChi t| ≤ 1 := fun t => by
    unfold halfChi; split_ifs with h1 h2
    · norm_num
    · push Not at h1
      set s := t - 1 / 8
      have hc : 0 ≤ 1 - 512 * s ^ 3 ∧ 1 - 512 * s ^ 3 ≤ 1 := by
        have hs0 : 0 ≤ s := by dsimp only [s]; linarith
        have hs1 : s ≤ 1 / 8 := by dsimp only [s]; linarith
        have : s ^ 3 ≤ (1 / 8 : ℝ) ^ 3 := pow_le_pow_left₀ hs0 hs1 3
        constructor <;> nlinarith [pow_nonneg hs0 3]
      unfold polyQ; rw [abs_of_nonneg (pow_nonneg hc.1 3)]; exact pow_le_one₀ hc.1 hc.2
    · norm_num
  have hb1 : ∀ t : ℝ, |halfChi1 t| ≤ 50 := fun t => by
    unfold halfChi1; split_ifs with h1 h2
    · norm_num
    · push Not at h1
      set s := t - 1 / 8
      have hs0 : 0 ≤ s := by dsimp only [s]; linarith
      have hs1 : s ≤ 1 / 8 := by dsimp only [s]; linarith
      have hc : 0 ≤ 1 - 512 * s ^ 3 ∧ 1 - 512 * s ^ 3 ≤ 1 := by
        have : s ^ 3 ≤ (1 / 8 : ℝ) ^ 3 := pow_le_pow_left₀ hs0 hs1 3
        constructor <;> nlinarith [pow_nonneg hs0 3]
      -- Note: 4608 * s^2 * (1 - 512 s^3)^2 <= 4608 * (1/64) * 1 = 72; tighten slightly:
      -- max_{w in [0,1]} w^{2/3}(1-w)^2 = (1/4)^{2/3}(3/4)^2 < 0.23, 72 * 0.23 < 17 < 50.
      have hmax : s ^ 2 * (1 - 512 * s ^ 3) ^ 2 ≤ 1 / 128 := by
        by_cases hsm : s ≤ 3 / 32
        · have hsq : (1 - 512 * s ^ 3) ^ 2 ≤ 1 := by nlinarith
          have hss : s ^ 2 ≤ 9 / 1024 := by nlinarith
          have : 1 - 512 * s ^ 3 ≤ 1 := hc.2
          by_cases hsm2 : s ≤ 1 / 12
          · nlinarith [sq_nonneg (1 - 512 * s ^ 3)]
          · push Not at hsm2
            have hcb : (1 / 12 : ℝ) ^ 3 ≤ s ^ 3 := pow_le_pow_left₀ (by norm_num) hsm2.le 3
            have h1m : 1 - 512 * s ^ 3 ≤ 1 - 512 * (1 / 12 : ℝ) ^ 3 := by linarith
            have h1sq : (1 - 512 * s ^ 3) ^ 2 ≤ (1 - 512 * (1 / 12 : ℝ) ^ 3) ^ 2 :=
              pow_le_pow_left₀ hc.1 h1m 2
            nlinarith [sq_nonneg s]
        · push Not at hsm
          have hcb : (3 / 32 : ℝ) ^ 3 ≤ s ^ 3 := pow_le_pow_left₀ (by norm_num) hsm.le 3
          have h1m : 1 - 512 * s ^ 3 ≤ 1 - 512 * (3 / 32 : ℝ) ^ 3 := by linarith
          have h1sq : (1 - 512 * s ^ 3) ^ 2 ≤ (1 - 512 * (3 / 32 : ℝ) ^ 3) ^ 2 :=
            pow_le_pow_left₀ hc.1 h1m 2
          have hss : s ^ 2 ≤ 1 / 64 := by nlinarith
          nlinarith [sq_nonneg s]
      unfold polyQ1
      rw [abs_mul, abs_mul, show |(-4608 : ℝ)| = 4608 by norm_num,
        abs_of_nonneg (sq_nonneg s), abs_of_nonneg (sq_nonneg _)]
      linarith
    · norm_num
  unfold chi1
  have htri := abs_sub (halfChi1 u * halfChi (-u)) (halfChi u * halfChi1 (-u))
  rw [abs_mul, abs_mul] at htri
  have p1 : |halfChi1 u| * |halfChi (-u)| ≤ 50 := by
    nlinarith [hb1 u, hb0 (-u), abs_nonneg (halfChi1 u)]
  have p2 : |halfChi u| * |halfChi1 (-u)| ≤ 50 := by
    nlinarith [hb0 u, hb1 (-u), abs_nonneg (halfChi1 (-u))]
  linarith

lemma abs_chi2_le (u : ℝ) : |chi2 u| ≤ 10000 := by
  have hb0 : ∀ t : ℝ, |halfChi t| ≤ 1 := fun t => by
    unfold halfChi; split_ifs with h1 h2
    · norm_num
    · push Not at h1
      set s := t - 1 / 8
      have hc : 0 ≤ 1 - 512 * s ^ 3 ∧ 1 - 512 * s ^ 3 ≤ 1 := by
        have hs0 : 0 ≤ s := by dsimp only [s]; linarith
        have hs1 : s ≤ 1 / 8 := by dsimp only [s]; linarith
        have : s ^ 3 ≤ (1 / 8 : ℝ) ^ 3 := pow_le_pow_left₀ hs0 hs1 3
        constructor <;> nlinarith [pow_nonneg hs0 3]
      unfold polyQ; rw [abs_of_nonneg (pow_nonneg hc.1 3)]; exact pow_le_one₀ hc.1 hc.2
    · norm_num
  have hb1 : ∀ t : ℝ, |halfChi1 t| ≤ 72 := fun t => by
    unfold halfChi1; split_ifs with h1 h2
    · norm_num
    · push Not at h1
      set s := t - 1 / 8
      have hs0 : 0 ≤ s := by dsimp only [s]; linarith
      have hs1 : s ≤ 1 / 8 := by dsimp only [s]; linarith
      have hc : 0 ≤ 1 - 512 * s ^ 3 ∧ 1 - 512 * s ^ 3 ≤ 1 := by
        have : s ^ 3 ≤ (1 / 8 : ℝ) ^ 3 := pow_le_pow_left₀ hs0 hs1 3
        constructor <;> nlinarith [pow_nonneg hs0 3]
      unfold polyQ1
      rw [abs_mul, abs_mul, show |(-4608 : ℝ)| = 4608 by norm_num,
        abs_of_nonneg (sq_nonneg s), abs_of_nonneg (sq_nonneg _)]
      have h1 : s ^ 2 ≤ 1 / 64 := by nlinarith
      have h2 : (1 - 512 * s ^ 3) ^ 2 ≤ 1 := by nlinarith
      nlinarith [sq_nonneg s]
    · norm_num
  have hb2 : ∀ t : ℝ, |halfChi2 t| ≤ 4700 := fun t => by
    unfold halfChi2; split_ifs with h1 h2
    · norm_num
    · push Not at h1
      set s := t - 1 / 8
      have hs0 : 0 ≤ s := by dsimp only [s]; linarith
      have hs1 : s ≤ 1 / 8 := by dsimp only [s]; linarith
      have hc : 0 ≤ 1 - 512 * s ^ 3 ∧ 1 - 512 * s ^ 3 ≤ 1 := by
        have : s ^ 3 ≤ (1 / 8 : ℝ) ^ 3 := pow_le_pow_left₀ hs0 hs1 3
        constructor <;> nlinarith [pow_nonneg hs0 3]
      have hs4 : s ^ 4 ≤ (1 / 8 : ℝ) ^ 4 := pow_le_pow_left₀ hs0 hs1 4
      have hsq : (1 - 512 * s ^ 3) ^ 2 ≤ 1 := by nlinarith
      unfold polyQ2
      have h1 : 0 ≤ 9216 * s * (1 - 512 * s ^ 3) ^ 2 ∧
          9216 * s * (1 - 512 * s ^ 3) ^ 2 ≤ 1152 := by
        constructor <;> nlinarith [mul_nonneg hs0 (sq_nonneg (1 - 512 * s ^ 3))]
      have h2 : 0 ≤ 14155776 * s ^ 4 * (1 - 512 * s ^ 3) ∧
          14155776 * s ^ 4 * (1 - 512 * s ^ 3) ≤ 3456 := by
        constructor <;> nlinarith [pow_nonneg hs0 4]
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    · norm_num
  unfold chi2
  have h1 : |halfChi2 u * halfChi (-u)| ≤ 4700 := by
    rw [abs_mul]; nlinarith [hb2 u, hb0 (-u), abs_nonneg (halfChi2 u)]
  have h2 : |halfChi u * halfChi2 (-u)| ≤ 4700 := by
    rw [abs_mul]; nlinarith [hb0 u, hb2 (-u), abs_nonneg (halfChi2 (-u))]
  have h3 : |2 * halfChi1 u * halfChi1 (-u)| ≤ 500 := by
    -- Either u <= 0 (so halfChi1 u = 0) or u > 0 (so halfChi1 (-u) = 0).
    rcases le_total u 0 with hu | hu
    · have : halfChi1 u = 0 := by exact halfChi1_of_le (by linarith)
      simp [this]
    · have : halfChi1 (-u) = 0 := by exact halfChi1_of_le (by linarith)
      simp [this]
  have ht1 := abs_add_le (halfChi2 u * halfChi (-u) - 2 * halfChi1 u * halfChi1 (-u))
    (halfChi u * halfChi2 (-u))
  have ht2 := abs_sub (halfChi2 u * halfChi (-u)) (2 * halfChi1 u * halfChi1 (-u))
  linarith

/-! ### Section 2: Vortex kernel `vortexK` and master oscillatory-integral estimates -/

/-- Planar unit-modulus vortex kernel `K(u, v) = (u + i v) / √(u² + v²)` (with `K(0, 0) = 0`). -/
def vortexK (u v : ℝ) : ℂ :=
  if u = 0 ∧ v = 0 then 0
  else ((u : ℂ) + Complex.I * (v : ℂ)) / (Real.sqrt (u ^ 2 + v ^ 2) : ℂ)

lemma vortexK_eq_of_ne {u v : ℝ} (h : ¬ (u = 0 ∧ v = 0)) :
    vortexK u v = ((u : ℂ) + Complex.I * (v : ℂ)) / (Real.sqrt (u ^ 2 + v ^ 2) : ℂ) :=
  if_neg h

lemma norm_vortexK_of_ne {u v : ℝ} (h : ¬ (u = 0 ∧ v = 0)) : ‖vortexK u v‖ = 1 := by
  rw [vortexK_eq_of_ne h, norm_div]
  have hpos : 0 < u ^ 2 + v ^ 2 := by
    by_cases hu : u = 0
    · have hv : v ≠ 0 := fun hv => h ⟨hu, hv⟩
      positivity
    · positivity
  have hnum : ‖(u : ℂ) + Complex.I * (v : ℂ)‖ = Real.sqrt (u ^ 2 + v ^ 2) := by
    have heq : (u : ℂ) + Complex.I * (v : ℂ) = ⟨u, v⟩ := by
      apply Complex.ext <;> simp
    rw [heq, Complex.norm_def, Complex.normSq_mk]
    congr 1; ring
  have hden : ‖(Real.sqrt (u ^ 2 + v ^ 2) : ℂ)‖ = Real.sqrt (u ^ 2 + v ^ 2) := by
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  rw [hnum, hden, div_self (Real.sqrt_pos.mpr hpos).ne']

lemma norm_vortexK_le_one (u v : ℝ) : ‖vortexK u v‖ ≤ 1 := by
  by_cases h : u = 0 ∧ v = 0
  · simp [vortexK, h]
  · rw [norm_vortexK_of_ne h]

lemma vortexK_neg (u v : ℝ) : vortexK (-u) (-v) = -vortexK u v := by
  by_cases h : u = 0 ∧ v = 0
  · rcases h with ⟨rfl, rfl⟩; simp [vortexK]
  · have h' : ¬ (-u = 0 ∧ -v = 0) := fun ⟨a, b⟩ => h ⟨neg_eq_zero.mp a, neg_eq_zero.mp b⟩
    rw [vortexK_eq_of_ne h, vortexK_eq_of_ne h']
    simp only [neg_sq, Complex.ofReal_neg]
    ring

lemma vortexK_swap (u v : ℝ) : vortexK u v = Complex.I * starRingEnd ℂ (vortexK v u) := by
  by_cases h : u = 0 ∧ v = 0
  · rcases h with ⟨rfl, rfl⟩; simp [vortexK]
  · have h' : ¬ (v = 0 ∧ u = 0) := fun ⟨a, b⟩ => h ⟨b, a⟩
    rw [vortexK_eq_of_ne h, vortexK_eq_of_ne h', map_div₀]
    have hsq : v ^ 2 + u ^ 2 = u ^ 2 + v ^ 2 := add_comm _ _
    rw [hsq]
    simp only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
    have : Complex.I * ((v : ℂ) + -Complex.I * (u : ℂ)) = (u : ℂ) + Complex.I * (v : ℂ) := by
      calc Complex.I * ((v : ℂ) + -Complex.I * (u : ℂ))
          = -(Complex.I ^ 2) * (u : ℂ) + Complex.I * (v : ℂ) := by ring
        _ = (u : ℂ) + Complex.I * (v : ℂ) := by rw [Complex.I_sq]; ring
    rw [← mul_div_assoc, this]

/-- First and second `v`-derivatives of `v ↦ vortexK u v` for fixed `u ≠ 0`. -/
def vortexK1 (u v : ℝ) : ℂ :=
  ((-(u * v) : ℝ) + Complex.I * ((u ^ 2 : ℝ) : ℂ)) /
    ((Real.sqrt (u ^ 2 + v ^ 2) ^ 3 : ℝ) : ℂ)

def vortexK2 (u v : ℝ) : ℂ :=
  (((u * (2 * v ^ 2 - u ^ 2) : ℝ) : ℂ) + Complex.I * ((-3 * u ^ 2 * v : ℝ) : ℂ)) /
    ((Real.sqrt (u ^ 2 + v ^ 2) ^ 5 : ℝ) : ℂ)

lemma hasDerivAt_vortexK {u : ℝ} (hu : u ≠ 0) (v : ℝ) :
    HasDerivAt (fun t => vortexK u t) (vortexK1 u v) v := by
  have hr2 : 0 < u ^ 2 + v ^ 2 := by positivity
  set r := Real.sqrt (u ^ 2 + v ^ 2)
  have hrp : 0 < r := Real.sqrt_pos.mpr hr2
  have hsq : r ^ 2 = u ^ 2 + v ^ 2 := Real.sq_sqrt hr2.le
  have hdr : HasDerivAt (fun t : ℝ => Real.sqrt (u ^ 2 + t ^ 2)) (v / r) v := by
    have hp : HasDerivAt (fun t : ℝ => u ^ 2 + t ^ 2) (2 * v) v :=
      ((hasDerivAt_const v (u ^ 2)).add (hasDerivAt_pow 2 v)).congr_deriv (by ring)
    exact (hp.sqrt hr2.ne').congr_deriv (by dsimp only [r]; have := hrp.ne'; field_simp)
  have hrc : HasDerivAt (fun t : ℝ => (Real.sqrt (u ^ 2 + t ^ 2) : ℂ)) ((v / r : ℝ) : ℂ) v :=
    Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt v hdr
  have hnc : HasDerivAt (fun t : ℝ => (u : ℂ) + Complex.I * (t : ℂ)) Complex.I v := by
    have ht : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 v :=
      Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt v (hasDerivAt_id' v)
    exact (((hasDerivAt_const v (u : ℂ)).add (ht.const_mul Complex.I))).congr_deriv (by ring)
  have hrc_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hrp.ne'
  have hq := hnc.div hrc hrc_ne
  have hfn : (fun t : ℝ => vortexK u t) =
      fun t : ℝ => ((u : ℂ) + Complex.I * (t : ℂ)) / (Real.sqrt (u ^ 2 + t ^ 2) : ℂ) := by
    ext t; exact vortexK_eq_of_ne fun h => hu h.1
  rw [hfn]
  refine hq.congr_deriv ?_
  unfold vortexK1
  have hr_eq : Real.sqrt (u ^ 2 + v ^ 2) = r := rfl
  rw [hr_eq]
  have hsq_c : (r : ℂ) ^ 2 = (u : ℂ) ^ 2 + (v : ℂ) ^ 2 := by exact_mod_cast hsq
  push_cast
  field_simp [hrc_ne]
  rw [hsq_c]; ring

lemma hasDerivAt_vortexK1 {u : ℝ} (hu : u ≠ 0) (v : ℝ) :
    HasDerivAt (fun t => vortexK1 u t) (vortexK2 u v) v := by
  have hr2 : 0 < u ^ 2 + v ^ 2 := by positivity
  set r := Real.sqrt (u ^ 2 + v ^ 2)
  have hrp : 0 < r := Real.sqrt_pos.mpr hr2
  have hsq : r ^ 2 = u ^ 2 + v ^ 2 := Real.sq_sqrt hr2.le
  have hdr : HasDerivAt (fun t : ℝ => Real.sqrt (u ^ 2 + t ^ 2)) (v / r) v := by
    have hp : HasDerivAt (fun t : ℝ => u ^ 2 + t ^ 2) (2 * v) v :=
      ((hasDerivAt_const v (u ^ 2)).add (hasDerivAt_pow 2 v)).congr_deriv (by ring)
    exact (hp.sqrt hr2.ne').congr_deriv (by dsimp only [r]; have := hrp.ne'; field_simp)
  have hdr3 : HasDerivAt (fun t : ℝ => Real.sqrt (u ^ 2 + t ^ 2) ^ 3) (3 * r * v) v :=
    (hdr.pow 3).congr_deriv (by dsimp only [r]; have := hrp.ne'; field_simp; ring)
  have hdenc : HasDerivAt (fun t : ℝ => ((Real.sqrt (u ^ 2 + t ^ 2) ^ 3 : ℝ) : ℂ))
      ((3 * r * v : ℝ) : ℂ) v :=
    Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt v hdr3
  have hnumr : HasDerivAt (fun t : ℝ => -(u * t)) (-u) v :=
    (((hasDerivAt_id' v).const_mul u).neg).congr_deriv (by ring)
  have hnumc : HasDerivAt
      (fun t : ℝ => ((-(u * t) : ℝ) : ℂ) + Complex.I * ((u ^ 2 : ℝ) : ℂ))
      ((-u : ℝ) : ℂ) v :=
    ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt v hnumr).add
      (hasDerivAt_const v (Complex.I * ((u ^ 2 : ℝ) : ℂ)))).congr_deriv (by simp)
  have hrc_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hrp.ne'
  have hd3_ne : ((r ^ 3 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (pow_pos hrp 3).ne'
  refine (hnumc.div hdenc hd3_ne).congr_deriv ?_
  unfold vortexK2
  have hr_eq : Real.sqrt (u ^ 2 + v ^ 2) = r := rfl
  rw [hr_eq]
  have hsq_c : (r : ℂ) ^ 2 = (u : ℂ) ^ 2 + (v : ℂ) ^ 2 := by exact_mod_cast hsq
  push_cast
  field_simp [hrc_ne]
  rw [hsq_c]; ring

lemma norm_vortexK1 {u : ℝ} (hu : u ≠ 0) (v : ℝ) :
    ‖vortexK1 u v‖ = |u| / (u ^ 2 + v ^ 2) := by
  have hr2 : 0 < u ^ 2 + v ^ 2 := by positivity
  set r := Real.sqrt (u ^ 2 + v ^ 2)
  have hrp : 0 < r := Real.sqrt_pos.mpr hr2
  have hsq : r ^ 2 = u ^ 2 + v ^ 2 := Real.sq_sqrt hr2.le
  unfold vortexK1
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (pow_nonneg hrp.le 3)]
  have heq : ((-(u * v) : ℝ) : ℂ) + Complex.I * ((u ^ 2 : ℝ) : ℂ) = ⟨-(u * v), u ^ 2⟩ := by
    apply Complex.ext <;> simp [sq]
  rw [heq, Complex.norm_def, Complex.normSq_mk]
  have hfac : -(u * v) * -(u * v) + u ^ 2 * u ^ 2 = u ^ 2 * (u ^ 2 + v ^ 2) := by ring
  rw [hfac, Real.sqrt_mul (sq_nonneg u), Real.sqrt_sq_eq_abs]
  change |u| * r / r ^ 3 = |u| / (u ^ 2 + v ^ 2)
  rw [← hsq]
  have := hrp.ne'
  field_simp

lemma norm_vortexK2_le {u : ℝ} (hu : u ≠ 0) (v : ℝ) :
    ‖vortexK2 u v‖ ≤ 4 * |u| / Real.sqrt (u ^ 2 + v ^ 2) ^ 3 := by
  have hr2 : 0 < u ^ 2 + v ^ 2 := by positivity
  set r := Real.sqrt (u ^ 2 + v ^ 2)
  have hrp : 0 < r := Real.sqrt_pos.mpr hr2
  have hsq : r ^ 2 = u ^ 2 + v ^ 2 := Real.sq_sqrt hr2.le
  unfold vortexK2
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (pow_nonneg hrp.le 5)]
  have heq : (((u * (2 * v ^ 2 - u ^ 2) : ℝ) : ℂ) +
      Complex.I * ((-3 * u ^ 2 * v : ℝ) : ℂ)) =
      ⟨u * (2 * v ^ 2 - u ^ 2), -3 * u ^ 2 * v⟩ := by
    apply Complex.ext <;> simp [sq]
  rw [heq, Complex.norm_def, Complex.normSq_mk]
  have hnum_le : Real.sqrt (u * (2 * v ^ 2 - u ^ 2) * (u * (2 * v ^ 2 - u ^ 2)) +
      -3 * u ^ 2 * v * (-3 * u ^ 2 * v)) ≤ 4 * |u| * r ^ 2 := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ 4 * |u| * r ^ 2)]
    refine Real.sqrt_le_sqrt ?_
    have : (4 * |u| * r ^ 2) ^ 2 = 16 * u ^ 2 * (u ^ 2 + v ^ 2) ^ 2 := by
      calc (4 * |u| * r ^ 2) ^ 2 = 16 * |u| ^ 2 * (r ^ 2) ^ 2 := by ring
        _ = 16 * u ^ 2 * (u ^ 2 + v ^ 2) ^ 2 := by rw [sq_abs, hsq]
    rw [this]
    have hdiff : 16 * u ^ 2 * (u ^ 2 + v ^ 2) ^ 2 -
        (u * (2 * v ^ 2 - u ^ 2) * (u * (2 * v ^ 2 - u ^ 2)) +
          -3 * u ^ 2 * v * (-3 * u ^ 2 * v)) =
        u ^ 2 * (15 * u ^ 4 + 27 * u ^ 2 * v ^ 2 + 12 * v ^ 4) := by ring
    have hpos : 0 ≤ u ^ 2 * (15 * u ^ 4 + 27 * u ^ 2 * v ^ 2 + 12 * v ^ 4) := by positivity
    linarith
  change Real.sqrt _ / r ^ 5 ≤ 4 * |u| / r ^ 3
  refine (div_le_div_of_nonneg_right hnum_le (pow_nonneg hrp.le 5)).trans (le_of_eq ?_)
  have := hrp.ne'; field_simp

lemma integral_norm_vortexK1_le {u : ℝ} (hu : u ≠ 0) :
    ∫ v in (-1 / 4 : ℝ)..(1 / 4), ‖vortexK1 u v‖ ≤ Real.pi := by
  have hup : 0 < |u| := abs_pos.mpr hu
  have hfn : (fun v : ℝ => ‖vortexK1 u v‖) = fun v => |u| / (u ^ 2 + v ^ 2) := by
    ext v; exact norm_vortexK1 hu v
  rw [hfn]
  have hd : ∀ v ∈ uIcc (-1 / 4 : ℝ) (1 / 4),
      HasDerivAt (fun t : ℝ => Real.arctan (t / |u|)) (|u| / (u ^ 2 + v ^ 2)) v := fun v _ => by
    have h1 := (Real.hasDerivAt_arctan (v / |u|)).comp v ((hasDerivAt_id' v).div_const |u|)
    refine h1.congr_deriv ?_
    have hune : |u| ≠ 0 := hup.ne'
    have h1p : 1 + (v / |u|) ^ 2 = (u ^ 2 + v ^ 2) / u ^ 2 := by
      have hsa : |u| ^ 2 = u ^ 2 := sq_abs u
      field_simp [hune]; rw [hsa]; ring
    rw [h1p]
    have hr2 : u ^ 2 + v ^ 2 ≠ 0 := by positivity
    have hsa : |u| ^ 2 = u ^ 2 := sq_abs u
    field_simp [hune, hr2]
    rw [hsa]
  have hcont : Continuous fun v : ℝ => |u| / (u ^ 2 + v ^ 2) :=
    continuous_const.div (by fun_prop) fun v => by positivity
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont.intervalIntegrable _ _)]
  have h1 := (Real.arctan_lt_pi_div_two ((1 / 4 : ℝ) / |u|)).le
  have h2 := (Real.neg_pi_div_two_lt_arctan ((-1 / 4 : ℝ) / |u|)).le
  linarith

lemma integral_norm_vortexK2_le {u : ℝ} (hu : u ≠ 0) :
    ∫ v in (-1 / 4 : ℝ)..(1 / 4), ‖vortexK2 u v‖ ≤ 8 / |u| := by
  have hup : 0 < |u| := abs_pos.mpr hu
  have hc1 : Continuous fun v : ℝ => ‖vortexK2 u v‖ := by
    unfold vortexK2
    refine Continuous.norm (Continuous.div (by fun_prop) (by fun_prop) fun v => ?_)
    exact Complex.ofReal_ne_zero.mpr (pow_pos (Real.sqrt_pos.mpr (by positivity)) 5).ne'
  have hc2 : Continuous fun v : ℝ => 4 * |u| / Real.sqrt (u ^ 2 + v ^ 2) ^ 3 :=
    continuous_const.div (by fun_prop) fun v =>
      (pow_pos (Real.sqrt_pos.mpr (by positivity)) 3).ne'
  have hmono : ∫ v in (-1 / 4 : ℝ)..(1 / 4), ‖vortexK2 u v‖ ≤
      ∫ v in (-1 / 4 : ℝ)..(1 / 4), 4 * |u| / Real.sqrt (u ^ 2 + v ^ 2) ^ 3 :=
    intervalIntegral.integral_mono_on (by norm_num) (hc1.intervalIntegrable _ _)
      (hc2.intervalIntegrable _ _) fun v _ => norm_vortexK2_le hu v
  let G : ℝ → ℝ := fun t => 4 * t / (|u| * Real.sqrt (u ^ 2 + t ^ 2))
  have hd : ∀ v ∈ uIcc (-1 / 4 : ℝ) (1 / 4),
      HasDerivAt G (4 * |u| / Real.sqrt (u ^ 2 + v ^ 2) ^ 3) v := fun v _ => by
    have hr2 : 0 < u ^ 2 + v ^ 2 := by positivity
    set r := Real.sqrt (u ^ 2 + v ^ 2)
    have hrp : 0 < r := Real.sqrt_pos.mpr hr2
    have hsq : r ^ 2 = u ^ 2 + v ^ 2 := Real.sq_sqrt hr2.le
    have hpoly : HasDerivAt (fun t : ℝ => u ^ 2 + t ^ 2) (2 * v) v :=
      ((hasDerivAt_const v (u ^ 2)).add (hasDerivAt_pow 2 v)).congr_deriv (by ring)
    have hdr : HasDerivAt (fun t : ℝ => Real.sqrt (u ^ 2 + t ^ 2)) (v / r) v :=
      (hpoly.sqrt hr2.ne').congr_deriv (by change 2 * v / (2 * r) = v / r; ring)
    have hq := ((hasDerivAt_id' v).const_mul (4 : ℝ)).div (hdr.const_mul |u|) (by positivity)
    refine hq.congr_deriv ?_
    change (4 * 1 * (|u| * r) - 4 * v * (|u| * (v / r))) / (|u| * r) ^ 2 = 4 * |u| / r ^ 3
    have hune : |u| ≠ 0 := hup.ne'
    have hrne : r ≠ 0 := hrp.ne'
    have hsa : |u| ^ 2 = u ^ 2 := sq_abs u
    field_simp [hune, hrne]
    rw [hsq, ← hsa]; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc2.intervalIntegrable _ _)] at hmono
  have hG_bd : ∀ t : ℝ, |G t| ≤ 4 / |u| := fun t => by
    have hrp : 0 < Real.sqrt (u ^ 2 + t ^ 2) := Real.sqrt_pos.mpr (by positivity)
    have htle : |t| ≤ Real.sqrt (u ^ 2 + t ^ 2) := by
      rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg u])
    dsimp only [G]
    rw [abs_div, abs_mul, abs_mul, show |(4 : ℝ)| = 4 by norm_num,
      abs_of_pos hup, abs_of_pos hrp]
    rw [div_le_div_iff₀ (mul_pos hup hrp) hup]
    nlinarith
  have h1 := (abs_le.mp (hG_bd (1 / 4))).2
  have h2 := (abs_le.mp (hG_bd (-1 / 4))).1
  have hsum : 4 / |u| - -(4 / |u|) = 8 / |u| := by ring
  linarith

/-- Oscillatory phase `e^{2π i k v}` and its elementary antiderivative for `k ≠ 0`. -/
def oscExp (k : ℤ) (v : ℝ) : ℂ :=
  Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (v : ℂ))

lemma norm_oscExp (k : ℤ) (v : ℝ) : ‖oscExp k v‖ = 1 := by
  unfold oscExp
  have : 2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (v : ℂ) =
      ((2 * Real.pi * (k : ℝ) * v : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [this, Complex.norm_exp_ofReal_mul_I]

lemma hasDerivAt_oscExp (k : ℤ) (v : ℝ) :
    HasDerivAt (oscExp k) ((2 * (Real.pi : ℂ) * Complex.I * (k : ℂ)) * oscExp k v) v := by
  let c : ℂ := 2 * (Real.pi : ℂ) * Complex.I * (k : ℂ)
  have hlin : HasDerivAt (fun t : ℝ => c * (t : ℂ)) c v :=
    ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt v (hasDerivAt_id' v)).const_mul c).congr_deriv
      (by simp)
  exact ((Complex.hasDerivAt_exp (c * (v : ℂ))).comp v hlin).congr_deriv
    (by unfold oscExp; dsimp only [c]; ring)

lemma oscFreq_ne_zero {k : ℤ} (hk : k ≠ 0) :
    2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) ≠ 0 := by
  refine mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) ?_) Complex.I_ne_zero) ?_
  · exact Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  · exact Int.cast_ne_zero.mpr hk

lemma norm_oscFreq (k : ℤ) :
    ‖2 * (Real.pi : ℂ) * Complex.I * (k : ℂ)‖ = 2 * Real.pi * |(k : ℝ)| := by
  rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
    Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one, Complex.norm_intCast]

/-- Integration by parts for a `C¹` complex weight vanishing at `±1/4` against `oscExp k`. -/
lemma ibp_oscExp {g g' : ℝ → ℂ} {k : ℤ} (hk : k ≠ 0)
    (hd : ∀ v : ℝ, HasDerivAt g (g' v) v) (hcont' : Continuous g')
    (hm : g (-1 / 4) = 0) (hp : g (1 / 4) = 0) :
    ∫ v in (-1 / 4 : ℝ)..(1 / 4), g v * oscExp k v =
      -(2 * (Real.pi : ℂ) * Complex.I * (k : ℂ))⁻¹ *
        ∫ v in (-1 / 4 : ℝ)..(1 / 4), g' v * oscExp k v := by
  let c : ℂ := 2 * (Real.pi : ℂ) * Complex.I * (k : ℂ)
  have hc_ne : c ≠ 0 := oscFreq_ne_zero hk
  let H : ℝ → ℂ := fun v => g v * (c⁻¹ * oscExp k v)
  have hcg : Continuous g := continuous_iff_continuousAt.mpr fun v => (hd v).continuousAt
  have hce : Continuous (oscExp k) := by unfold oscExp; fun_prop
  have hdH : ∀ v ∈ uIcc (-1 / 4 : ℝ) (1 / 4),
      HasDerivAt H (g v * oscExp k v + c⁻¹ * (g' v * oscExp k v)) v := fun v _ => by
    have hde : HasDerivAt (fun t => c⁻¹ * oscExp k t) (oscExp k v) v :=
      ((hasDerivAt_oscExp k v).const_mul c⁻¹).congr_deriv (by
        dsimp only [c] at hc_ne ⊢; rw [← mul_assoc, inv_mul_cancel₀ hc_ne, one_mul])
    exact ((hd v).mul hde).congr_deriv (by ring)
  have hi1 : IntervalIntegrable (fun v => g v * oscExp k v) volume (-1 / 4) (1 / 4) :=
    (hcg.mul hce).intervalIntegrable _ _
  have hi2 : IntervalIntegrable (fun v => c⁻¹ * (g' v * oscExp k v)) volume (-1 / 4) (1 / 4) :=
    (continuous_const.mul (hcont'.mul hce)).intervalIntegrable _ _
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hdH (hi1.add hi2)
  have hHm : H (-1 / 4) = 0 := by dsimp only [H]; rw [hm, zero_mul]
  have hHp : H (1 / 4) = 0 := by dsimp only [H]; rw [hp, zero_mul]
  rw [hHp, hHm, sub_zero, intervalIntegral.integral_add hi1 hi2,
    intervalIntegral.integral_const_mul] at hftc
  calc ∫ v in (-1 / 4 : ℝ)..(1 / 4), g v * oscExp k v
      = -(c⁻¹ * ∫ v in (-1 / 4 : ℝ)..(1 / 4), g' v * oscExp k v) := eq_neg_of_add_eq_zero_left hftc
    _ = -c⁻¹ * ∫ v in (-1 / 4 : ℝ)..(1 / 4), g' v * oscExp k v := by ring

/-- First-order decay `|k|⁻¹` of the oscillatory vortex integral, uniform in `u ≠ 0`. -/
lemma osc_vortex_first_bound {ψ ψ' : ℝ → ℂ} {M0 M1 : ℝ} (hM0 : 0 ≤ M0) (hM1 : 0 ≤ M1)
    (hd : ∀ v : ℝ, HasDerivAt ψ (ψ' v) v) (hc' : Continuous ψ')
    (hm : ψ (-1 / 4) = 0) (hp : ψ (1 / 4) = 0)
    (hb0 : ∀ v : ℝ, ‖ψ v‖ ≤ M0) (hb1 : ∀ v : ℝ, ‖ψ' v‖ ≤ M1)
    {u : ℝ} (hu : u ≠ 0) {k : ℤ} (hk : k ≠ 0) :
    ‖∫ v in (-1 / 4 : ℝ)..(1 / 4), ψ v * vortexK u v * oscExp k v‖ ≤
      (M1 + 4 * M0) / |(k : ℝ)| := by
  let g : ℝ → ℂ := fun v => ψ v * vortexK u v
  let g' : ℝ → ℂ := fun v => ψ' v * vortexK u v + ψ v * vortexK1 u v
  have hdg : ∀ v : ℝ, HasDerivAt g (g' v) v := fun v => (hd v).mul (hasDerivAt_vortexK hu v)
  have hcv : Continuous (fun v => vortexK u v) :=
    continuous_iff_continuousAt.mpr fun v => (hasDerivAt_vortexK hu v).continuousAt
  have hcv1 : Continuous (fun v => vortexK1 u v) :=
    continuous_iff_continuousAt.mpr fun v => (hasDerivAt_vortexK1 hu v).continuousAt
  have hcψ : Continuous ψ := continuous_iff_continuousAt.mpr fun v => (hd v).continuousAt
  have hcg' : Continuous g' := (hc'.mul hcv).add (hcψ.mul hcv1)
  have hibp := ibp_oscExp hk hdg hcg'
    (by dsimp only [g]; rw [hm, zero_mul]) (by dsimp only [g]; rw [hp, zero_mul])
  change ‖∫ v in (-1 / 4 : ℝ)..(1 / 4), g v * oscExp k v‖ ≤ _
  rw [hibp, norm_mul, norm_neg, norm_inv, norm_oscFreq]
  have hkp : 0 < |(k : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hk)
  have h2pi_gt : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
  have hinv_le : (2 * Real.pi * |(k : ℝ)|)⁻¹ ≤ |(k : ℝ)|⁻¹ :=
    inv_anti₀ hkp (by nlinarith)
  have hint_le : ‖∫ v in (-1 / 4 : ℝ)..(1 / 4), g' v * oscExp k v‖ ≤ M1 + 4 * M0 := by
    have h1 := intervalIntegral.norm_integral_le_integral_norm (μ := volume)
      (f := fun v => g' v * oscExp k v) (by norm_num : (-1 / 4 : ℝ) ≤ 1 / 4)
    have hcn : Continuous fun v => ‖g' v * oscExp k v‖ :=
      (hcg'.mul (by unfold oscExp; fun_prop)).norm
    have hcrhs : Continuous fun v => M1 + M0 * ‖vortexK1 u v‖ :=
      continuous_const.add (continuous_const.mul hcv1.norm)
    have h2 : ∫ v in (-1 / 4 : ℝ)..(1 / 4), ‖g' v * oscExp k v‖ ≤
        ∫ v in (-1 / 4 : ℝ)..(1 / 4), (M1 + M0 * ‖vortexK1 u v‖) :=
      intervalIntegral.integral_mono_on (by norm_num) (hcn.intervalIntegrable _ _)
        (hcrhs.intervalIntegrable _ _) fun v _ => by
          rw [norm_mul, norm_oscExp, mul_one]
          refine (norm_add_le _ _).trans ?_
          rw [norm_mul, norm_mul]
          have ha : ‖ψ' v‖ * ‖vortexK u v‖ ≤ M1 :=
            (mul_le_of_le_one_right (norm_nonneg _) (norm_vortexK_le_one u v)).trans (hb1 v)
          have hb : ‖ψ v‖ * ‖vortexK1 u v‖ ≤ M0 * ‖vortexK1 u v‖ :=
            mul_le_mul_of_nonneg_right (hb0 v) (norm_nonneg _)
          linarith
    have hiM1 : IntervalIntegrable (fun _ : ℝ => M1) volume (-1 / 4) (1 / 4) :=
      intervalIntegrable_const
    have hiM0 : IntervalIntegrable (fun v : ℝ => M0 * ‖vortexK1 u v‖) volume (-1 / 4) (1 / 4) :=
      (continuous_const.mul hcv1.norm).intervalIntegrable _ _
    rw [intervalIntegral.integral_add hiM1 hiM0,
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
      smul_eq_mul] at h2
    have hkv := integral_norm_vortexK1_le hu
    have hpi4 : Real.pi ≤ 4 := Real.pi_le_four
    have hm1 : M0 * ∫ v in (-1 / 4 : ℝ)..(1 / 4), ‖vortexK1 u v‖ ≤ 4 * M0 := by
      nlinarith [mul_le_mul_of_nonneg_left (hkv.trans hpi4) hM0]
    linarith
  calc (2 * Real.pi * |(k : ℝ)|)⁻¹ * ‖∫ v in (-1 / 4 : ℝ)..(1 / 4), g' v * oscExp k v‖
      ≤ |(k : ℝ)|⁻¹ * (M1 + 4 * M0) :=
        mul_le_mul hinv_le hint_le (norm_nonneg _) (inv_nonneg.mpr hkp.le)
    _ = (M1 + 4 * M0) / |(k : ℝ)| := by rw [div_eq_inv_mul]

/-- Second-order decay `(|u| k²)⁻¹` of the oscillatory vortex integral for `0 < |u| ≤ 1`. -/
lemma osc_vortex_second_bound {ψ ψ' ψ'' : ℝ → ℂ} {M0 M1 M2 : ℝ}
    (hM0 : 0 ≤ M0) (hM1 : 0 ≤ M1) (hM2 : 0 ≤ M2)
    (hd : ∀ v : ℝ, HasDerivAt ψ (ψ' v) v)
    (hd' : ∀ v : ℝ, HasDerivAt ψ' (ψ'' v) v) (hc'' : Continuous ψ'')
    (hm : ψ (-1 / 4) = 0) (hp : ψ (1 / 4) = 0)
    (hm' : ψ' (-1 / 4) = 0) (hp' : ψ' (1 / 4) = 0)
    (hb0 : ∀ v : ℝ, ‖ψ v‖ ≤ M0) (hb1 : ∀ v : ℝ, ‖ψ' v‖ ≤ M1) (hb2 : ∀ v : ℝ, ‖ψ'' v‖ ≤ M2)
    {u : ℝ} (hu : u ≠ 0) (hu1 : |u| ≤ 1) {k : ℤ} (hk : k ≠ 0) :
    ‖∫ v in (-1 / 4 : ℝ)..(1 / 4), ψ v * vortexK u v * oscExp k v‖ ≤
      (M2 + 8 * M1 + 8 * M0) / (|u| * (k : ℝ) ^ 2) := by
  let g : ℝ → ℂ := fun v => ψ v * vortexK u v
  let g' : ℝ → ℂ := fun v => ψ' v * vortexK u v + ψ v * vortexK1 u v
  let g'' : ℝ → ℂ := fun v =>
    ψ'' v * vortexK u v + 2 * (ψ' v * vortexK1 u v) + ψ v * vortexK2 u v
  have hdg : ∀ v : ℝ, HasDerivAt g (g' v) v := fun v => (hd v).mul (hasDerivAt_vortexK hu v)
  have hdg' : ∀ v : ℝ, HasDerivAt g' (g'' v) v := fun v =>
    (((hd' v).mul (hasDerivAt_vortexK hu v)).add
      ((hd v).mul (hasDerivAt_vortexK1 hu v))).congr_deriv (by dsimp only [g'']; ring)
  have hcψ : Continuous ψ := continuous_iff_continuousAt.mpr fun v => (hd v).continuousAt
  have hcψ' : Continuous ψ' := continuous_iff_continuousAt.mpr fun v => (hd' v).continuousAt
  have hcv : Continuous (fun v => vortexK u v) :=
    continuous_iff_continuousAt.mpr fun v => (hasDerivAt_vortexK hu v).continuousAt
  have hcv1 : Continuous (fun v => vortexK1 u v) :=
    continuous_iff_continuousAt.mpr fun v => (hasDerivAt_vortexK1 hu v).continuousAt
  have hcv2 : Continuous (fun v => vortexK2 u v) := by
    unfold vortexK2
    refine Continuous.div (by fun_prop) (by fun_prop) fun v => ?_
    exact Complex.ofReal_ne_zero.mpr (pow_pos (Real.sqrt_pos.mpr (by positivity)) 5).ne'
  have hcg' : Continuous g' := (hcψ'.mul hcv).add (hcψ.mul hcv1)
  have hcg'' : Continuous g'' :=
    ((hc''.mul hcv).add (continuous_const.mul (hcψ'.mul hcv1))).add (hcψ.mul hcv2)
  have hibp1 := ibp_oscExp hk hdg hcg'
    (by dsimp only [g]; rw [hm, zero_mul]) (by dsimp only [g]; rw [hp, zero_mul])
  have hibp2 := ibp_oscExp hk hdg' hcg''
    (by dsimp only [g']; rw [hm, hm', zero_mul, zero_mul, add_zero])
    (by dsimp only [g']; rw [hp, hp', zero_mul, zero_mul, add_zero])
  change ‖∫ v in (-1 / 4 : ℝ)..(1 / 4), g v * oscExp k v‖ ≤ _
  rw [hibp1, hibp2, norm_mul, norm_mul, norm_neg, norm_inv, norm_oscFreq]
  have hup : 0 < |u| := abs_pos.mpr hu
  have hkp : 0 < |(k : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hk)
  have hpi1 : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
  have hinv_le : (2 * Real.pi * |(k : ℝ)|)⁻¹ ≤ |(k : ℝ)|⁻¹ := inv_anti₀ hkp (by nlinarith)
  have hint_le : ‖∫ v in (-1 / 4 : ℝ)..(1 / 4), g'' v * oscExp k v‖ ≤
      (M2 + 8 * M1 + 8 * M0) / |u| := by
    have h1 := intervalIntegral.norm_integral_le_integral_norm (μ := volume)
      (f := fun v => g'' v * oscExp k v) (by norm_num : (-1 / 4 : ℝ) ≤ 1 / 4)
    have hcn : Continuous fun v => ‖g'' v * oscExp k v‖ :=
      (hcg''.mul (by unfold oscExp; fun_prop)).norm
    have hcrhs : Continuous fun v => M2 + (2 * M1) * ‖vortexK1 u v‖ + M0 * ‖vortexK2 u v‖ :=
      (continuous_const.add (continuous_const.mul hcv1.norm)).add (continuous_const.mul hcv2.norm)
    have h2 : ∫ v in (-1 / 4 : ℝ)..(1 / 4), ‖g'' v * oscExp k v‖ ≤
        ∫ v in (-1 / 4 : ℝ)..(1 / 4),
          (M2 + (2 * M1) * ‖vortexK1 u v‖ + M0 * ‖vortexK2 u v‖) :=
      intervalIntegral.integral_mono_on (by norm_num) (hcn.intervalIntegrable _ _)
        (hcrhs.intervalIntegrable _ _) fun v _ => by
          rw [norm_mul, norm_oscExp, mul_one]
          have ht1 := norm_add_le (ψ'' v * vortexK u v + 2 * (ψ' v * vortexK1 u v))
            (ψ v * vortexK2 u v)
          have ht2 := norm_add_le (ψ'' v * vortexK u v) (2 * (ψ' v * vortexK1 u v))
          have ha : ‖ψ'' v * vortexK u v‖ ≤ M2 := by
            rw [norm_mul]
            exact (mul_le_of_le_one_right (norm_nonneg _) (norm_vortexK_le_one u v)).trans (hb2 v)
          have hb : ‖2 * (ψ' v * vortexK1 u v)‖ ≤ 2 * M1 * ‖vortexK1 u v‖ := by
            rw [norm_mul, norm_mul, Complex.norm_ofNat, mul_assoc]
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right (hb1 v) (norm_nonneg _)) (by norm_num)
          have hc : ‖ψ v * vortexK2 u v‖ ≤ M0 * ‖vortexK2 u v‖ := by
            rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hb0 v) (norm_nonneg _)
          linarith
    have hiA : IntervalIntegrable (fun _ : ℝ => M2) volume (-1 / 4) (1 / 4) :=
      intervalIntegrable_const
    have hiB : IntervalIntegrable (fun v : ℝ => (2 * M1) * ‖vortexK1 u v‖) volume (-1 / 4) (1 / 4) :=
      (continuous_const.mul hcv1.norm).intervalIntegrable _ _
    have hiC : IntervalIntegrable (fun v : ℝ => M0 * ‖vortexK2 u v‖) volume (-1 / 4) (1 / 4) :=
      (continuous_const.mul hcv2.norm).intervalIntegrable _ _
    rw [intervalIntegral.integral_add (hiA.add hiB) hiC,
      intervalIntegral.integral_add hiA hiB, intervalIntegral.integral_const,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      smul_eq_mul] at h2
    have hkv1 : (2 * M1) * ∫ v in (-1 / 4 : ℝ)..(1 / 4), ‖vortexK1 u v‖ ≤ 8 * M1 :=
      (mul_le_mul_of_nonneg_left ((integral_norm_vortexK1_le hu).trans Real.pi_le_four)
        (by positivity)).trans (by linarith)
    have hkv2 : M0 * ∫ v in (-1 / 4 : ℝ)..(1 / 4), ‖vortexK2 u v‖ ≤ 8 * M0 / |u| := by
      have := mul_le_mul_of_nonneg_left (integral_norm_vortexK2_le hu) hM0
      refine this.trans (le_of_eq ?_); ring
    have hraw : ‖∫ v in (-1 / 4 : ℝ)..(1 / 4), g'' v * oscExp k v‖ ≤
        M2 + 8 * M1 + 8 * M0 / |u| := by linarith
    refine hraw.trans ?_
    rw [add_div, add_div]
    have hle1 : M2 ≤ M2 / |u| := (le_div_iff₀ hup).mpr (mul_le_of_le_one_right hM2 hu1)
    have hle2 : 8 * M1 ≤ 8 * M1 / |u| :=
      (le_div_iff₀ hup).mpr (mul_le_of_le_one_right (by positivity) hu1)
    linarith
  have hprod : (2 * Real.pi * |(k : ℝ)|)⁻¹ *
      ((2 * Real.pi * |(k : ℝ)|)⁻¹ * ‖∫ v in (-1 / 4 : ℝ)..(1 / 4), g'' v * oscExp k v‖) ≤
      |(k : ℝ)|⁻¹ * (|(k : ℝ)|⁻¹ * ((M2 + 8 * M1 + 8 * M0) / |u|)) :=
    mul_le_mul hinv_le
      (mul_le_mul hinv_le hint_le (norm_nonneg _) (inv_nonneg.mpr hkp.le))
      (by positivity) (inv_nonneg.mpr hkp.le)
  refine hprod.trans (le_of_eq ?_)
  have hsq : |(k : ℝ)| ^ 2 = (k : ℝ) ^ 2 := sq_abs _
  rw [← hsq]; have := hkp.ne'; have := hup.ne'; field_simp

/-- Continuity in `u ∈ ℝ` of `u ↦ ∫_{-1/4}^{1/4} ψ(v) K(u, v) e^{2π i k v} dv` (by DCT). -/
lemma continuous_osc_vortex {ψ : ℝ → ℂ} {M0 : ℝ} (hcψ : Continuous ψ)
    (hb0 : ∀ v : ℝ, ‖ψ v‖ ≤ M0) (k : ℤ) :
    Continuous fun u : ℝ => ∫ v in (-1 / 4 : ℝ)..(1 / 4), ψ v * vortexK u v * oscExp k v := by
  have hce : Continuous (oscExp k) := by unfold oscExp; fun_prop
  have hmeas_vortex : ∀ u : ℝ, AEStronglyMeasurable (fun v : ℝ => vortexK u v) volume := fun u => by
    have hco : ContinuousOn (fun v : ℝ => vortexK u v) ({0}ᶜ) := by
      intro v (hv : v ≠ 0)
      have hc : ContinuousAt
          (fun t : ℝ => ((u : ℂ) + Complex.I * (t : ℂ)) / (Real.sqrt (u ^ 2 + t ^ 2) : ℂ)) v :=
        ContinuousAt.div (by fun_prop) (by fun_prop)
          (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity)).ne')
      exact (hc.congr (Filter.eventually_of_mem (isClosed_singleton.isOpen_compl.mem_nhds hv)
        fun t (ht : t ≠ 0) => (vortexK_eq_of_ne fun h => ht h.2).symm)).continuousWithinAt
    have hm : Measurable fun v : ℝ => vortexK u v := by
      unfold vortexK
      refine Measurable.ite ?_ measurable_const (by fun_prop)
      by_cases hu0 : u = 0
      · simp [hu0]
      · simp [hu0]
    exact hm.aestronglyMeasurable
  refine intervalIntegral.continuous_of_dominated_interval
    (bound := fun _ => max M0 0) ?_ ?_ intervalIntegrable_const ?_
  · intro u
    exact ((hcψ.aestronglyMeasurable.mul (hmeas_vortex u)).mul hce.aestronglyMeasurable).restrict
  · intro u
    exact Eventually.of_forall fun v _ => by
      rw [norm_mul, norm_mul, norm_oscExp, mul_one]
      exact (mul_le_of_le_one_right (norm_nonneg _) (norm_vortexK_le_one u v)).trans
        ((hb0 v).trans (le_max_left _ _))
  · have h0_ae : ∀ᵐ v : ℝ ∂volume, v ≠ 0 := by
      rw [ae_iff]; simp
    filter_upwards [h0_ae] with v hv _
    have hcu : Continuous fun u : ℝ => vortexK u v := by
      have hfn : (fun u : ℝ => vortexK u v) =
          fun u : ℝ => ((u : ℂ) + Complex.I * (v : ℂ)) / (Real.sqrt (u ^ 2 + v ^ 2) : ℂ) := by
        ext u; exact vortexK_eq_of_ne fun h => hv h.2
      rw [hfn]
      exact Continuous.div (by fun_prop) (by fun_prop) fun u =>
        Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity)).ne'
    exact (continuous_const.mul hcu).mul continuous_const

/-! ### Section 3: Base symbol `baseF`, counterexample `counterF`, and `C₀ ⊆ VMO(ℝ)` -/

/-- Smoothly cut off vortex `F₀(x, ω) = χ(x - 1/2) χ(ω - 1/2) K(x - 1/2, ω - 1/2)` compactly
supported in `(1/4, 3/4)² ⊂ (0, 1)²`. -/
def baseF (x ω : ℝ) : ℂ :=
  ((chi (x - 1 / 2) : ℝ) : ℂ) * ((chi (ω - 1 / 2) : ℝ) : ℂ) *
    vortexK (x - 1 / 2) (ω - 1 / 2)

lemma norm_baseF_le_one (x ω : ℝ) : ‖baseF x ω‖ ≤ 1 := by
  unfold baseF
  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg (chi_bounds _).1, Real.norm_of_nonneg (chi_bounds _).1]
  have h1 : chi (x - 1 / 2) * chi (ω - 1 / 2) ≤ 1 :=
    mul_le_one₀ (chi_bounds _).2 (chi_bounds _).1 (chi_bounds _).2
  exact mul_le_one₀ h1 (norm_nonneg _) (norm_vortexK_le_one _ _)

lemma baseF_eq_zero_of_x {x : ℝ} (hx : 1 / 4 ≤ |x - 1 / 2|) (ω : ℝ) : baseF x ω = 0 := by
  unfold baseF; rw [chi_eq_zero hx]; simp

lemma baseF_eq_zero_of_ω (x : ℝ) {ω : ℝ} (hω : 1 / 4 ≤ |ω - 1 / 2|) : baseF x ω = 0 := by
  unfold baseF; rw [chi_eq_zero hω]; simp

lemma continuous_baseF_ω {x : ℝ} (hx : x ≠ 1 / 2) : Continuous (fun ω => baseF x ω) := by
  have hu : x - 1 / 2 ≠ 0 := sub_ne_zero.mpr hx
  have hfn : (fun ω : ℝ => vortexK (x - 1 / 2) (ω - 1 / 2)) =
      fun ω => (((x - 1 / 2 : ℝ) : ℂ) + Complex.I * ((ω - 1 / 2 : ℝ) : ℂ)) /
        (Real.sqrt ((x - 1 / 2) ^ 2 + (ω - 1 / 2) ^ 2) : ℂ) := by
    ext ω; exact vortexK_eq_of_ne fun h => hu h.1
  unfold baseF
  refine (continuous_const.mul (Complex.continuous_ofReal.comp
    (continuous_chi.comp (continuous_id'.sub continuous_const)))).mul ?_
  rw [hfn]
  exact Continuous.div (by fun_prop) (by fun_prop) fun ω =>
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity)).ne'

/-- Slice formula `g_k(x) = ∫_0^1 F₀(x, ω) e^{2π i k ω} dω`. -/
def sliceF (k : ℤ) (x : ℝ) : ℂ :=
  ∫ ω in (0 : ℝ)..1, baseF x ω * oscExp k ω

lemma sliceF_eq_centered (k : ℤ) (x : ℝ) :
    sliceF k x = ((chi (x - 1 / 2) : ℝ) : ℂ) * oscExp k (1 / 2) *
      ∫ v in (-1 / 4 : ℝ)..(1 / 4),
        ((chi v : ℝ) : ℂ) * vortexK (x - 1 / 2) v * oscExp k v := by
  unfold sliceF
  have hshift : ∫ ω in (0 : ℝ)..1, baseF x ω * oscExp k ω =
      ∫ v in (-1 / 2 : ℝ)..(1 / 2), baseF x (v + 1 / 2) * oscExp k (v + 1 / 2) := by
    have := intervalIntegral.integral_comp_add_right
      (fun ω : ℝ => baseF x ω * oscExp k ω) (1 / 2 : ℝ) (a := (-1 / 2 : ℝ)) (b := (1 / 2 : ℝ))
    have ha : (-1 / 2 : ℝ) + 1 / 2 = 0 := by norm_num
    have hb : (1 / 2 : ℝ) + 1 / 2 = 1 := by norm_num
    rw [ha, hb] at this
    exact this.symm
  rw [hshift]
  have htrim : ∫ v in (-1 / 2 : ℝ)..(1 / 2), baseF x (v + 1 / 2) * oscExp k (v + 1 / 2) =
      ∫ v in (-1 / 4 : ℝ)..(1 / 4), baseF x (v + 1 / 2) * oscExp k (v + 1 / 2) := by
    rw [intervalIntegral.integral_of_le (by norm_num),
      intervalIntegral.integral_of_le (by norm_num)]
    refine setIntegral_eq_of_subset_of_ae_sdiff_eq_zero measurableSet_Ioc.nullMeasurableSet
      (fun v hv => ⟨by linarith [hv.1], by linarith [hv.2]⟩)
      (Eventually.of_forall fun v ⟨_, hnot⟩ => ?_)
    have hge : 1 / 4 ≤ |v| := by
      rw [mem_Ioc, not_and_or, not_lt, not_le] at hnot
      rw [le_abs]
      rcases hnot with h1 | h2
      · right; linarith
      · left; linarith
    rw [baseF_eq_zero_of_ω x (by simpa using hge), zero_mul]
  rw [htrim]
  have hexp : ∀ v : ℝ, oscExp k (v + 1 / 2) = oscExp k (1 / 2) * oscExp k v := fun v => by
    unfold oscExp; rw [← Complex.exp_add]; congr 1; push_cast; ring
  have hrew : (fun v : ℝ => baseF x (v + 1 / 2) * oscExp k (v + 1 / 2)) =
      fun v => (((chi (x - 1 / 2) : ℝ) : ℂ) * oscExp k (1 / 2)) *
        (((chi v : ℝ) : ℂ) * vortexK (x - 1 / 2) v * oscExp k v) := by
    ext v; unfold baseF; rw [hexp v, add_sub_cancel_right]; ring
  rw [hrew, intervalIntegral.integral_const_mul]

lemma continuous_sliceF (k : ℤ) : Continuous (sliceF k) := by
  have hfn : sliceF k = fun x => ((chi (x - 1 / 2) : ℝ) : ℂ) * oscExp k (1 / 2) *
      ∫ v in (-1 / 4 : ℝ)..(1 / 4),
        ((chi v : ℝ) : ℂ) * vortexK (x - 1 / 2) v * oscExp k v :=
    funext (sliceF_eq_centered k)
  rw [hfn]
  have hc1 : Continuous fun x : ℝ => ((chi (x - 1 / 2) : ℝ) : ℂ) * oscExp k (1 / 2) :=
    (Complex.continuous_ofReal.comp
      (continuous_chi.comp (continuous_id'.sub continuous_const))).mul continuous_const
  have hψc : Continuous fun v : ℝ => ((chi v : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp continuous_chi
  have hψb : ∀ v : ℝ, ‖((chi v : ℝ) : ℂ)‖ ≤ 1 := fun v => by
    rw [Complex.norm_real, Real.norm_of_nonneg (chi_bounds v).1]; exact (chi_bounds v).2
  have hc2 := (continuous_osc_vortex hψc hψb k).comp
    (continuous_id.sub (continuous_const : Continuous fun _ : ℝ => (1 / 2 : ℝ)))
  exact hc1.mul hc2

lemma sliceF_eq_zero_of_dist (k : ℤ) {x : ℝ} (hx : 1 / 4 ≤ |x - 1 / 2|) : sliceF k x = 0 := by
  rw [sliceF_eq_centered, chi_eq_zero hx]; simp

lemma norm_sliceF_le_one (k : ℤ) (x : ℝ) : ‖sliceF k x‖ ≤ 1 := by
  rw [sliceF_eq_centered, norm_mul, norm_mul, norm_oscExp, mul_one,
    Complex.norm_real, Real.norm_of_nonneg (chi_bounds _).1]
  have hint : ‖∫ v in (-1 / 4 : ℝ)..(1 / 4),
      ((chi v : ℝ) : ℂ) * vortexK (x - 1 / 2) v * oscExp k v‖ ≤ 1 := by
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := (1 : ℝ))
      fun v _ => ?_).trans (by norm_num)
    rw [norm_mul, norm_mul, norm_oscExp, mul_one,
      Complex.norm_real, Real.norm_of_nonneg (chi_bounds v).1]
    exact mul_le_one₀ (chi_bounds v).2 (norm_nonneg _) (norm_vortexK_le_one _ _)
  exact mul_le_one₀ (chi_bounds _).2 (norm_nonneg _) hint

lemma norm_sliceF_first_bound {k : ℤ} (hk : k ≠ 0) (x : ℝ) :
    ‖sliceF k x‖ ≤ 104 / |(k : ℝ)| := by
  have hd : ∀ v : ℝ, HasDerivAt (fun t : ℝ => ((chi t : ℝ) : ℂ)) ((chi1 v : ℝ) : ℂ) v :=
    fun v => Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt v (hasDerivAt_chi v)
  have hmain : ∀ u : ℝ, u ≠ 0 →
      ‖∫ v in (-1 / 4 : ℝ)..(1 / 4), ((chi v : ℝ) : ℂ) * vortexK u v * oscExp k v‖ ≤
        104 / |(k : ℝ)| := fun u hu => by
    have h := osc_vortex_first_bound (M0 := 1) (M1 := 100) (by norm_num) (by norm_num) hd
      (Complex.continuous_ofReal.comp continuous_chi1)
      (by rw [chi_eq_zero (by norm_num)]; simp)
      (by rw [chi_eq_zero (by norm_num)]; simp)
      (fun v => by
      rw [Complex.norm_real, Real.norm_of_nonneg (chi_bounds v).1]; exact (chi_bounds v).2)
      (fun v => by rw [Complex.norm_real, Real.norm_eq_abs]; exact abs_chi1_le v)
      hu hk
    exact h.trans (le_of_eq (by norm_num))
  have hall : ∀ u : ℝ,
      ‖∫ v in (-1 / 4 : ℝ)..(1 / 4), ((chi v : ℝ) : ℂ) * vortexK u v * oscExp k v‖ ≤
        104 / |(k : ℝ)| := fun u => by
    by_cases hu : u = 0
    · subst hu
      have hc := (continuous_osc_vortex (M0 := 1)
        (Complex.continuous_ofReal.comp continuous_chi)
        (fun v => by
          rw [Function.comp_apply, Complex.norm_real, Real.norm_of_nonneg (chi_bounds v).1]
          exact (chi_bounds v).2)
        k).norm
      have htend : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝 (0 : ℝ)) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      exact le_of_tendsto (hc.continuousAt.tendsto.comp htend)
        (Eventually.of_forall fun n => hmain _ (ne_of_gt (by positivity)))
    · exact hmain u hu
  rw [sliceF_eq_centered, norm_mul, norm_mul, norm_oscExp, mul_one,
    Complex.norm_real, Real.norm_of_nonneg (chi_bounds _).1]
  exact (mul_le_of_le_one_left (norm_nonneg _) (chi_bounds _).2).trans (hall (x - 1 / 2))

lemma norm_sliceF_second_bound {k : ℤ} (hk : k ≠ 0) {x : ℝ} (hx : x ≠ 1 / 2) :
    ‖sliceF k x‖ ≤ 10808 / (|x - 1 / 2| * (k : ℝ) ^ 2) := by
  by_cases hsupp : 1 / 4 ≤ |x - 1 / 2|
  · rw [sliceF_eq_zero_of_dist k hsupp, norm_zero]
    have hup : 0 < |x - 1 / 2| := abs_pos.mpr (sub_ne_zero.mpr hx)
    have hkp : 0 < (k : ℝ) ^ 2 := sq_pos_of_ne_zero (Int.cast_ne_zero.mpr hk)
    positivity
  · push Not at hsupp
    have hu : x - 1 / 2 ≠ 0 := sub_ne_zero.mpr hx
    have hu1 : |x - 1 / 2| ≤ 1 := by linarith
    have hd : ∀ v : ℝ, HasDerivAt (fun t : ℝ => ((chi t : ℝ) : ℂ)) ((chi1 v : ℝ) : ℂ) v :=
      fun v => Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt v (hasDerivAt_chi v)
    have hd' : ∀ v : ℝ, HasDerivAt (fun t : ℝ => ((chi1 t : ℝ) : ℂ)) ((chi2 v : ℝ) : ℂ) v :=
      fun v => Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt v (hasDerivAt_chi1 v)
    have h := osc_vortex_second_bound (M0 := 1) (M1 := 100) (M2 := 10000)
      (by norm_num) (by norm_num) (by norm_num) hd hd'
      (Complex.continuous_ofReal.comp continuous_chi2)
      (by rw [chi_eq_zero (by norm_num)]; simp)
      (by rw [chi_eq_zero (by norm_num)]; simp)
      (by rw [chi1_eq_zero (by norm_num)]; simp)
      (by rw [chi1_eq_zero (by norm_num)]; simp)
      (fun v => by
      rw [Complex.norm_real, Real.norm_of_nonneg (chi_bounds v).1]; exact (chi_bounds v).2)
      (fun v => by rw [Complex.norm_real, Real.norm_eq_abs]; exact abs_chi1_le v)
      (fun v => by rw [Complex.norm_real, Real.norm_eq_abs]; exact abs_chi2_le v)
      hu hu1 hk
    rw [sliceF_eq_centered, norm_mul, norm_mul, norm_oscExp, mul_one,
      Complex.norm_real, Real.norm_of_nonneg (chi_bounds _).1]
    exact ((mul_le_of_le_one_left (norm_nonneg _) (chi_bounds _).2).trans h).trans
      (le_of_eq (by norm_num))

/-- The counterexample function `f(t) = sliceF ⌊t⌋ (t - ⌊t⌋) = (Z⁻¹ F₀)(t)`. -/
def counterF (t : ℝ) : ℂ :=
  sliceF ⌊t⌋ (t - (⌊t⌋ : ℝ))

lemma counterF_add_int {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) (k : ℤ) :
    counterF (x + (k : ℝ)) = sliceF k x := by
  unfold counterF
  have hfl : ⌊x + (k : ℝ)⌋ = k := by
    rw [Int.floor_add_intCast, (Int.floor_eq_iff.mpr ⟨by simpa using hx.1, by simpa using hx.2⟩ : ⌊x⌋ = 0),
      zero_add]
  rw [hfl, add_sub_cancel_right]

lemma norm_counterF_le_one (t : ℝ) : ‖counterF t‖ ≤ 1 :=
  norm_sliceF_le_one _ _

lemma continuous_counterF : Continuous counterF := by
  rw [continuous_iff_continuousAt]
  intro t
  by_cases hint : t = (⌊t⌋ : ℝ)
  · set k : ℤ := ⌊t⌋
    have hev : counterF =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
      filter_upwards [Ioo_mem_nhds (show (k : ℝ) - 1 / 4 < t by linarith)
        (show t < (k : ℝ) + 1 / 4 by linarith)] with s hs
      unfold counterF
      by_cases hge : (k : ℝ) ≤ s
      · have hfl : ⌊s⌋ = k := Int.floor_eq_iff.mpr ⟨hge, by linarith [hs.2]⟩
        rw [hfl, sliceF_eq_zero_of_dist k (le_abs.mpr (Or.inr (by linarith [hs.2])))]
        simp
      · push Not at hge
        have hfl : ⌊s⌋ = k - 1 :=
          Int.floor_eq_iff.mpr ⟨by push_cast; linarith [hs.1], by push_cast; linarith⟩
        rw [hfl, sliceF_eq_zero_of_dist (k - 1) (by
          push_cast; rw [le_abs]; left; linarith [hs.1])]
        simp
    have hev' : counterF =ᶠ[𝓝 t] fun _ => (0 : ℂ) := hev.mono fun s hs => by simpa using hs
    exact continuousAt_const.congr hev'.symm
  · set k : ℤ := ⌊t⌋
    have hgt : (k : ℝ) < t := lt_of_le_of_ne (Int.floor_le t) (Ne.symm hint)
    have hlt : t < (k : ℝ) + 1 := Int.lt_floor_add_one t
    have hev : counterF =ᶠ[𝓝 t] fun s => sliceF k (s - (k : ℝ)) :=
      Filter.eventually_of_mem (Ioo_mem_nhds hgt hlt) fun s hs => by
        unfold counterF
        have hfl : ⌊s⌋ = k := Int.floor_eq_iff.mpr ⟨hs.1.le, hs.2⟩
        rw [hfl]
    exact (((continuous_sliceF k).comp (continuous_id'.sub continuous_const)).continuousAt).congr
      hev.symm

lemma tendsto_counterF_cocompact :
    Tendsto counterF (cocompact ℝ) (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  rw [cocompact_eq_atBot_atTop, Filter.eventually_sup, Filter.eventually_atBot, Filter.eventually_atTop]
  let R : ℝ := 104 / ε + 2
  refine ⟨⟨-R, fun t ht => ?_⟩, ⟨R, fun t ht => ?_⟩⟩
  · have hfl_lt : (⌊t⌋ : ℝ) ≤ -R := (Int.floor_le t).trans ht
    have hk_ne : ⌊t⌋ ≠ 0 := by
      intro h0; simp [h0] at hfl_lt; dsimp only [R] at hfl_lt
      have : 0 < 104 / ε := by positivity
      linarith
    have hka : 104 / ε < |(⌊t⌋ : ℝ)| := by
      have : 104 / ε < -(⌊t⌋ : ℝ) := by dsimp only [R] at hfl_lt; linarith
      exact lt_of_lt_of_le this (neg_le_abs _)
    rw [dist_zero_right]; unfold counterF
    refine lt_of_le_of_lt (norm_sliceF_first_bound hk_ne _) ?_
    rw [div_lt_iff₀ (abs_pos.mpr (Int.cast_ne_zero.mpr hk_ne))]
    have := (div_lt_iff₀ hε).mp hka
    rwa [mul_comm]
  · have hfl_gt : R - 1 < (⌊t⌋ : ℝ) := by linarith [Int.lt_floor_add_one t]
    have hpos : 104 / ε < (⌊t⌋ : ℝ) := by dsimp only [R] at hfl_gt; linarith
    have hk_pos : 0 < (⌊t⌋ : ℝ) := lt_trans (by positivity) hpos
    have hk_ne : ⌊t⌋ ≠ 0 := by intro h0; simp [h0] at hk_pos
    rw [dist_zero_right]; unfold counterF
    refine lt_of_le_of_lt (norm_sliceF_first_bound hk_ne _) ?_
    rw [abs_of_pos hk_pos, div_lt_iff₀ hk_pos]
    have := (div_lt_iff₀ hε).mp hpos
    rwa [mul_comm]

/-- Sarason's embedding `C₀(ℝ) ⊆ VMO(ℝ)`: every continuous function on `ℝ` vanishing at `±∞`
is bounded and uniformly continuous, hence belongs to `VMO(ℝ)`. -/
lemma inVMO1D_of_continuous_cocompact {g : ℝ → ℂ} {B : ℝ} (_hB : 0 ≤ B)
    (hcg : Continuous g) (hbd : ∀ x : ℝ, ‖g x‖ ≤ B)
    (hvan : Tendsto g (cocompact ℝ) (𝓝 0)) : InVMO1D g := by
  have hmeas_vol : ∀ a b : ℝ, a < b → (volume (Icc a b)).toReal = b - a := fun a b hab => by
    rw [Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.mpr hab.le)]
  have havg_bd : ∀ a b : ℝ, a < b → ‖intervalAvg g a b‖ ≤ B := fun a b hab => by
    have hlen : 0 < b - a := sub_pos.mpr hab
    unfold intervalAvg
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hlen.le)]
    have hi : ‖∫ x in Icc a b, g x‖ ≤ B * (b - a) := by
      calc ‖∫ x in Icc a b, g x‖
          ≤ B * volume.real (Icc a b) :=
            norm_setIntegral_le_of_norm_le_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top)
              fun x _ => hbd x
        _ = B * (b - a) := by rw [Measure.real, hmeas_vol a b hab]
    exact (mul_le_mul_of_nonneg_left hi (inv_nonneg.mpr hlen.le)).trans
      (le_of_eq (by field_simp [hlen.ne']))
  have hbmo : InBMO1D g := by
    refine ⟨hcg.locallyIntegrable, 2 * B, fun a b hab => ?_⟩
    have hlen : 0 < b - a := sub_pos.mpr hab
    unfold meanOsc1D
    have hint : IntegrableOn (fun x => ‖g x - intervalAvg g a b‖) (Icc a b) volume :=
      ((hcg.sub continuous_const).norm).continuousOn.integrableOn_compact isCompact_Icc
    have hle : ∫ x in Icc a b, ‖g x - intervalAvg g a b‖ ≤
        ∫ _x in Icc a b, (2 * B : ℝ) :=
      setIntegral_mono_on hint (integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top))
        measurableSet_Icc fun x _ => by
          refine (norm_sub_le _ _).trans ?_
          linarith [hbd x, havg_bd a b hab]
    rw [setIntegral_const, smul_eq_mul, Measure.real, hmeas_vol a b hab] at hle
    exact (mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hlen.le)).trans
      (le_of_eq (by field_simp [hlen.ne']))
  refine ⟨hbmo, fun ε hε => ?_⟩
  -- Uniform continuity of `g ∈ C₀(ℝ)` with tolerance `ε / 2`.
  have huc : UniformContinuous g := by
    rw [Metric.uniformContinuous_iff]
    intro η hη
    have hsmall : ∀ᶠ x : ℝ in cocompact ℝ, ‖g x‖ < η / 3 := by
      have := Metric.tendsto_nhds.mp hvan (η / 3) (by positivity)
      exact this.mono fun x hx => by rwa [dist_zero_right] at hx
    rw [cocompact_eq_atBot_atTop, Filter.eventually_sup, Filter.eventually_atBot,
      Filter.eventually_atTop] at hsmall
    rcases hsmall with ⟨⟨R1, hR1⟩, ⟨R2, hR2⟩⟩
    let M : ℝ := max (|R1| + 1) (|R2| + 1)
    have hK_uc : UniformContinuousOn g (Icc (-M - 1) (M + 1)) :=
      isCompact_Icc.uniformContinuousOn_of_continuous hcg.continuousOn
    rw [Metric.uniformContinuousOn_iff] at hK_uc
    obtain ⟨δ0, hδ0, hδK⟩ := hK_uc η hη
    refine ⟨min δ0 1, lt_min hδ0 zero_lt_one, fun x y hxy => ?_⟩
    by_cases hxM : |x| ≤ M
    · have hx1 := abs_le.mp hxM
      have hxy1 : |x - y| < 1 := lt_of_lt_of_le hxy (min_le_right _ _)
      refine hδK x ⟨by linarith, by linarith⟩ y
        ⟨by linarith [(abs_lt.mp hxy1).2], by linarith [(abs_lt.mp hxy1).1]⟩
        (lt_of_lt_of_le hxy (min_le_left _ _))
    · push Not at hxM
      have hxy1 : |x - y| < 1 := lt_of_lt_of_le hxy (min_le_right _ _)
      have hgx : ‖g x‖ < η / 3 := by
        rcases lt_abs.mp hxM with hpos | hneg
        · exact hR2 x (by
            have : |R2| + 1 ≤ M := le_max_right _ _
            linarith [le_abs_self R2])
        · exact hR1 x (by
            have : |R1| + 1 ≤ M := le_max_left _ _
            linarith [neg_le_abs R1])
      have hgy : ‖g y‖ < η / 3 := by
        rcases lt_abs.mp hxM with hpos | hneg
        · exact hR2 y (by
            have : |R2| + 1 ≤ M := le_max_right _ _
            linarith [le_abs_self R2, (abs_lt.mp hxy1).2])
        · exact hR1 y (by
            have : |R1| + 1 ≤ M := le_max_left _ _
            linarith [neg_le_abs R1, (abs_lt.mp hxy1).1])
      rw [dist_eq_norm]
      have := norm_sub_le (g x) (g y)
      linarith
  obtain ⟨δ, hδ, hδu⟩ := Metric.uniformContinuous_iff.mp huc (ε / 2) (half_pos hε)
  refine ⟨δ, hδ, fun a b hab hba => ?_⟩
  have hlen : 0 < b - a := sub_pos.mpr hab
  have hpt : ∀ x ∈ Icc a b, ‖g x - intervalAvg g a b‖ ≤ ε / 2 := fun x hx => by
    have hconst : g x = ((b - a)⁻¹ : ℝ) • ∫ _y in Icc a b, g x := by
      rw [setIntegral_const, Measure.real, hmeas_vol a b hab, smul_smul,
        inv_mul_cancel₀ hlen.ne', one_smul]
    unfold intervalAvg
    conv_lhs => rw [hconst]
    have hic : IntegrableOn (fun _ : ℝ => g x) (Icc a b) volume :=
      continuousOn_const.integrableOn_compact isCompact_Icc
    have hig : IntegrableOn g (Icc a b) volume :=
      hcg.continuousOn.integrableOn_compact isCompact_Icc
    rw [← smul_sub, ← integral_sub hic hig,
      norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hlen.le)]
    have hbi : ‖∫ y in Icc a b, (g x - g y)‖ ≤ (ε / 2) * (b - a) := by
      calc ‖∫ y in Icc a b, (g x - g y)‖
          ≤ (ε / 2) * volume.real (Icc a b) :=
            norm_setIntegral_le_of_norm_le_const
              (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top) fun y hy => by
                have hdxy : dist x y < δ := by
                  rw [Real.dist_eq, abs_lt]
                  exact ⟨by linarith [hx.1, hy.2], by linarith [hx.2, hy.1]⟩
                exact (by simpa [dist_eq_norm] using (hδu hdxy).le)
        _ = (ε / 2) * (b - a) := by rw [Measure.real, hmeas_vol a b hab]
    exact (mul_le_mul_of_nonneg_left hbi (inv_nonneg.mpr hlen.le)).trans
      (le_of_eq (by field_simp [hlen.ne']))
  unfold meanOsc1D
  have hint : IntegrableOn (fun x => ‖g x - intervalAvg g a b‖) (Icc a b) volume :=
    ((hcg.sub continuous_const).norm).continuousOn.integrableOn_compact isCompact_Icc
  have hle : ∫ x in Icc a b, ‖g x - intervalAvg g a b‖ ≤ ∫ _x in Icc a b, (ε / 2 : ℝ) :=
    setIntegral_mono_on hint
      (integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top))
      measurableSet_Icc hpt
  rw [setIntegral_const, smul_eq_mul, Measure.real, hmeas_vol a b hab] at hle
  have hfin : (b - a)⁻¹ * ∫ x in Icc a b, ‖g x - intervalAvg g a b‖ ≤ ε / 2 :=
    (mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hlen.le)).trans
      (le_of_eq (by field_simp [hlen.ne']))
  linarith

lemma inVMO1D_counterF : InVMO1D counterF :=
  inVMO1D_of_continuous_cocompact zero_le_one continuous_counterF norm_counterF_le_one
    tendsto_counterF_cocompact

lemma memLp_top_counterF : MemLp counterF ⊤ volume :=
  memLp_top_of_bound continuous_counterF.aestronglyMeasurable 1
    (Eventually.of_forall norm_counterF_le_one)

/-! ### Section 4: `L¹(ℝ)` and `L²(ℝ)` membership of `counterF` -/

lemma slice_l1_bound {k : ℤ} (hk : k ≠ 0) :
    ∫ x in Ico (0 : ℝ) 1, ‖counterF (x + (k : ℝ))‖ ≤
      50000 / |(k : ℝ)| ^ ((3 : ℝ) / 2) := by
  have hkp : 1 ≤ |(k : ℝ)| := by
    have : 1 ≤ k.natAbs := Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr hk)
    have hcast : (1 : ℝ) ≤ (k.natAbs : ℝ) := by exact_mod_cast this
    rwa [Nat.cast_natAbs, Int.cast_abs] at hcast
  have hpos : 0 < |(k : ℝ)| := lt_of_lt_of_le zero_lt_one hkp
  set a : ℝ := |(k : ℝ)|⁻¹
  have hap : 0 < a := inv_pos.mpr hpos
  have ha1 : a ≤ 1 := inv_le_one_of_one_le₀ hkp
  let boundFn : ℝ → ℝ := fun x =>
    if |x - 1 / 2| ≤ a then 104 / |(k : ℝ)|
    else 10808 / (|x - 1 / 2| * (k : ℝ) ^ 2)
  have hcongr : ∫ x in Ico (0 : ℝ) 1, ‖counterF (x + (k : ℝ))‖ =
      ∫ x in Ico (0 : ℝ) 1, ‖sliceF k x‖ :=
    setIntegral_congr_fun measurableSet_Ico fun x hx => by rw [counterF_add_int hx k]
  rw [hcongr]
  have hmeas_b : Measurable boundFn :=
    Measurable.ite (measurableSet_le
      (continuous_abs.measurable.comp (measurable_id.sub measurable_const)) measurable_const)
      measurable_const
      (measurable_const.div
        ((continuous_abs.measurable.comp (measurable_id.sub measurable_const)).mul measurable_const))
  have hbd_top : ∀ x : ℝ, 0 ≤ boundFn x ∧ boundFn x ≤ 10808 := fun x => by
    dsimp only [boundFn]
    split_ifs with h
    · refine ⟨by positivity, ?_⟩
      exact (div_le_self (by norm_num) hkp).trans (by norm_num)
    · push Not at h
      have hup : 0 < |x - 1 / 2| := lt_trans hap h
      have hden : 1 ≤ |x - 1 / 2| * (k : ℝ) ^ 2 := by
        have h1 : a * |(k : ℝ)| ^ 2 ≤ |x - 1 / 2| * (k : ℝ) ^ 2 := by
          rw [sq_abs]; exact mul_le_mul_of_nonneg_right h.le (sq_nonneg _)
        have h2 : a * |(k : ℝ)| ^ 2 = |(k : ℝ)| := by
          dsimp only [a]; field_simp [hpos.ne']
        linarith
      exact ⟨by positivity, div_le_self (by norm_num) hden⟩
  have hint_b : IntegrableOn boundFn (Ico (0 : ℝ) 1) volume :=
    IntegrableOn.of_bound (by rw [Real.volume_Ico]; exact ENNReal.ofReal_lt_top)
      hmeas_b.aestronglyMeasurable 10808
      (Eventually.of_forall fun x => by rw [Real.norm_of_nonneg (hbd_top x).1]; exact (hbd_top x).2)
  have hint_s : IntegrableOn (fun x => ‖sliceF k x‖) (Ico (0 : ℝ) 1) volume :=
    ((continuous_sliceF k).norm.continuousOn.integrableOn_compact isCompact_Icc).mono_set
      Ico_subset_Icc_self
  have hmono : ∫ x in Ico (0 : ℝ) 1, ‖sliceF k x‖ ≤ ∫ x in Ico (0 : ℝ) 1, boundFn x :=
    setIntegral_mono_on hint_s hint_b measurableSet_Ico fun x _ => by
      dsimp only [boundFn]
      split_ifs with h
      · exact norm_sliceF_first_bound hk x
      · push Not at h
        have hxne : x ≠ 1 / 2 := fun h0 => by simp [h0] at h; linarith
        exact norm_sliceF_second_bound hk hxne
  -- Shift `u = x - 1/2` into `[-1/2, 1/2]` and expand to `[-1, 1]`.
  let gU : ℝ → ℝ := fun u =>
    if |u| ≤ a then 104 / |(k : ℝ)| else 10808 / (|u| * (k : ℝ) ^ 2)
  have hgU_nn : ∀ u : ℝ, 0 ≤ gU u := fun u => by
    simpa [boundFn, gU] using (hbd_top (u + 1 / 2)).1
  have hgU_top : ∀ u : ℝ, gU u ≤ 10808 := fun u => by
    simpa [boundFn, gU] using (hbd_top (u + 1 / 2)).2
  have hmgU : Measurable gU :=
    Measurable.ite (measurableSet_le (continuous_abs.measurable) measurable_const) measurable_const
      (measurable_const.div ((continuous_abs.measurable).mul measurable_const))
  have hint_gU : IntegrableOn gU (Icc (-1 : ℝ) 1) volume :=
    IntegrableOn.of_bound (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top)
      hmgU.aestronglyMeasurable 10808
      (Eventually.of_forall fun u => by rw [Real.norm_of_nonneg (hgU_nn u)]; exact hgU_top u)
  have hshift : ∫ x in Ico (0 : ℝ) 1, boundFn x ≤ ∫ u in Icc (-1 : ℝ) 1, gU u := by
    rw [integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num)]
    have hcomp := intervalIntegral.integral_comp_sub_right gU (1 / 2 : ℝ)
      (a := (0 : ℝ)) (b := (1 : ℝ))
    change ∫ x in (0 : ℝ)..1, gU (x - 1 / 2) ≤ _
    rw [hcomp, show (0 : ℝ) - 1 / 2 = -1 / 2 by norm_num,
      show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num,
      intervalIntegral.integral_of_le (by norm_num)]
    exact setIntegral_mono_set hint_gU (Eventually.of_forall fun u => hgU_nn u)
      (Eventually.of_forall fun u hu => ⟨by linarith [hu.1], by linarith [hu.2]⟩)
  -- Split `[-1, 1]` into `[-a, a]` and `[-1, -a) ∪ (a, 1]`.
  have hsplit : ∫ u in Icc (-1 : ℝ) 1, gU u =
      (208 + 21616 * Real.log |(k : ℝ)|) / (k : ℝ) ^ 2 := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith)]
    have hi : ∀ p q : ℝ, -1 ≤ p → q ≤ 1 → p ≤ q → IntervalIntegrable gU volume p q :=
      fun p q hp hq hpq => by
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hpq]
        exact hint_gU.mono_set fun u hu => ⟨by linarith [hu.1], by linarith [hu.2]⟩
    rw [← intervalIntegral.integral_add_adjacent_intervals
        (hi (-1) (-a) le_rfl (by linarith) (by linarith))
        (hi (-a) 1 (by linarith) le_rfl (by linarith)),
      ← intervalIntegral.integral_add_adjacent_intervals
        (hi (-a) a (by linarith) ha1 (by linarith))
        (hi a 1 (by linarith) le_rfl ha1)]
    have hmid : ∫ u in (-a)..a, gU u = 208 / (k : ℝ) ^ 2 := by
      have heq : ∫ u in (-a)..a, gU u = ∫ _u in (-a)..a, (104 / |(k : ℝ)|) :=
        intervalIntegral.integral_congr fun u hu => by
          rw [uIcc_of_le (by linarith)] at hu
          simp [gU, abs_le.mpr hu]
      rw [heq, intervalIntegral.integral_const, smul_eq_mul]
      have hsq : |(k : ℝ)| ^ 2 = (k : ℝ) ^ 2 := sq_abs _
      dsimp only [a]; rw [← hsq]; field_simp [hpos.ne']; ring
    have hright : ∫ u in a..1, gU u = 10808 * Real.log |(k : ℝ)| / (k : ℝ) ^ 2 := by
      have heq : ∫ u in a..1, gU u = ∫ u in a..1, (10808 / (k : ℝ) ^ 2) * u⁻¹ := by
        rw [intervalIntegral.integral_of_le ha1, intervalIntegral.integral_of_le ha1]
        refine setIntegral_congr_fun measurableSet_Ioc fun u hu => ?_
        have hna : ¬ (|u| ≤ a) := not_le.mpr (lt_of_lt_of_le hu.1 (le_abs_self u))
        have hup : 0 < u := lt_trans hap hu.1
        dsimp only [gU]
        rw [if_neg hna, abs_of_pos hup]
        ring
      rw [heq, intervalIntegral.integral_const_mul, integral_inv_of_pos hap zero_lt_one,
        div_inv_eq_mul, one_mul]
      ring
    have hleft : ∫ u in (-1 : ℝ)..(-a), gU u = ∫ u in a..1, gU u := by
      have := intervalIntegral.integral_comp_neg gU (a := a) (b := (1 : ℝ))
      have heven : (fun u : ℝ => gU (-u)) = gU := by ext u; simp [gU]
      rw [heven] at this
      exact this.symm
    rw [hleft, hmid, hright]; ring
  -- Use `log s = 2 log (s^{1/2}) ≤ 2 s^{1/2}` for `s = |k| ≥ 1`.
  have hlog : Real.log |(k : ℝ)| ≤ 2 * |(k : ℝ)| ^ ((1 : ℝ) / 2) := by
    have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hpos ((1 : ℝ) / 2))
    rw [Real.log_rpow hpos] at h1
    linarith
  have h12 : (1 : ℝ) ≤ |(k : ℝ)| ^ ((1 : ℝ) / 2) := Real.one_le_rpow hkp (by norm_num)
  have hnum : 208 + 21616 * Real.log |(k : ℝ)| ≤ 50000 * |(k : ℝ)| ^ ((1 : ℝ) / 2) := by
    linarith
  have hsq_eq : (k : ℝ) ^ 2 = |(k : ℝ)| ^ ((1 : ℝ) / 2) * |(k : ℝ)| ^ ((3 : ℝ) / 2) := by
    rw [← Real.rpow_add hpos]
    norm_num
  refine (hmono.trans hshift).trans ?_
  rw [hsplit]
  refine (div_le_div_of_nonneg_right hnum (sq_nonneg _)).trans (le_of_eq ?_)
  rw [hsq_eq]
  have hrp : |(k : ℝ)| ^ ((1 : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hpos _).ne'
  have hrp3 : |(k : ℝ)| ^ ((3 : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hpos _).ne'
  field_simp [hrp, hrp3]

lemma summable_slice_l1 :
    Summable fun k : ℤ => ∫ x in Ico (0 : ℝ) 1, ‖counterF (x + (k : ℝ))‖ := by
  have hshift_nat : Summable fun n : ℕ =>
      (50000 : ℝ) / (((n + 1 : ℕ) : ℝ)) ^ ((3 : ℝ) / 2) := by
    have h0 : Summable fun n : ℕ => (50000 : ℝ) / (n : ℝ) ^ ((3 : ℝ) / 2) := by
      simpa [div_eq_mul_inv] using
        (Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 3 / 2)).mul_left (50000 : ℝ)
    exact (summable_nat_add_iff 1).mpr h0
  let maj : ℤ → ℝ := fun k =>
    if k = 0 then 1 else 50000 / |(k : ℝ)| ^ ((3 : ℝ) / 2)
  have hmaj : Summable maj := by
    refine Summable.of_nat_of_neg ?_ ?_
    · rw [← summable_nat_add_iff 1]
      refine hshift_nat.congr fun n => ?_
      have hne : ((n + 1 : ℕ) : ℤ) ≠ 0 := by omega
      have hpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
      dsimp only [maj]
      simp only [hne, ↓reduceIte, Int.cast_natCast, abs_of_pos hpos]
    · rw [← summable_nat_add_iff 1]
      refine hshift_nat.congr fun n => ?_
      have hne : -((n + 1 : ℕ) : ℤ) ≠ 0 := by omega
      have hpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
      dsimp only [maj]
      simp only [hne, ↓reduceIte, Int.cast_neg, Int.cast_natCast, abs_neg, abs_of_pos hpos]
  refine Summable.of_nonneg_of_le
    (fun k => setIntegral_nonneg measurableSet_Ico fun _ _ => norm_nonneg _)
    (fun k => ?_) hmaj
  dsimp only [maj]
  by_cases hk : k = 0
  · subst hk
    simp only [↓reduceIte, Int.cast_zero, add_zero]
    have hint : IntegrableOn (fun x => ‖counterF x‖) (Ico (0 : ℝ) 1) volume :=
      (continuous_counterF.norm.continuousOn.integrableOn_compact isCompact_Icc).mono_set
        Ico_subset_Icc_self
    have hle := setIntegral_mono_on hint
      (integrableOn_const (by rw [Real.volume_Ico]; exact ENNReal.ofReal_ne_top))
      measurableSet_Ico fun x _ => norm_counterF_le_one x
    simpa [Measure.real, Real.volume_Ico] using hle
  · simp only [hk, ↓reduceIte]
    exact slice_l1_bound hk

lemma iUnion_unit_shifts : (⋃ k : ℤ, Ico (k : ℝ) ((k : ℝ) + 1)) = univ := by
  ext t
  simp only [mem_iUnion, mem_Ico, mem_univ, iff_true]
  exact ⟨⌊t⌋, Int.floor_le t, Int.lt_floor_add_one t⟩

lemma pairwise_disjoint_unit_shifts :
    Pairwise fun k m : ℤ => Disjoint (Ico (k : ℝ) ((k : ℝ) + 1)) (Ico (m : ℝ) ((m : ℝ) + 1)) := by
  intro k m hkm
  refine Set.disjoint_left.mpr fun t htk htm => hkm ?_
  have h1 : ⌊t⌋ = k := Int.floor_eq_iff.mpr htk
  have h2 : ⌊t⌋ = m := Int.floor_eq_iff.mpr htm
  exact h1.symm.trans h2

lemma shift_setIntegral_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : ℝ → E) (k : ℤ) :
    ∫ t in Ico (k : ℝ) ((k : ℝ) + 1), g t = ∫ x in Ico (0 : ℝ) 1, g (x + (k : ℝ)) := by
  rw [integral_Ico_eq_integral_Ioc, integral_Ico_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith),
    ← intervalIntegral.integral_of_le zero_le_one]
  have h := intervalIntegral.integral_comp_add_right g (k : ℝ) (a := (0 : ℝ)) (b := (1 : ℝ))
  simp only [zero_add] at h
  rw [add_comm (1 : ℝ) (k : ℝ)] at h
  exact h.symm

lemma integrable_counterF : Integrable counterF volume := by
  have hblock : ∀ k : ℤ, IntegrableOn counterF (Ico (k : ℝ) ((k : ℝ) + 1)) volume := fun k =>
    (continuous_counterF.continuousOn.integrableOn_compact isCompact_Icc).mono_set
      Ico_subset_Icc_self
  have hsum_enorm : (∑' k : ℤ, ∫⁻ t in Ico (k : ℝ) ((k : ℝ) + 1), ‖counterF t‖ₑ ∂volume) ≠ ⊤ := by
    have hconv : ∀ k : ℤ, ∫⁻ t in Ico (k : ℝ) ((k : ℝ) + 1), ‖counterF t‖ₑ ∂volume =
        ENNReal.ofReal (∫ x in Ico (0 : ℝ) 1, ‖counterF (x + (k : ℝ))‖) := fun k => by
      rw [← shift_setIntegral_eq (fun t => ‖counterF t‖) k,
        integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ => norm_nonneg _)
          (hblock k).norm.aestronglyMeasurable]
      have hlint : ∫⁻ t in Ico (k : ℝ) ((k : ℝ) + 1), ENNReal.ofReal ‖counterF t‖ ∂volume =
          ∫⁻ t in Ico (k : ℝ) ((k : ℝ) + 1), ‖counterF t‖ₑ ∂volume :=
        lintegral_congr fun t => ofReal_norm (counterF t)
      rw [hlint, ENNReal.ofReal_toReal (hblock k).2.ne]
    simp_rw [hconv]
    rw [← ENNReal.ofReal_tsum_of_nonneg
      (fun k => setIntegral_nonneg measurableSet_Ico fun _ _ => norm_nonneg _)
      summable_slice_l1]
    exact ENNReal.ofReal_ne_top
  refine ⟨continuous_counterF.aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral, ← setLIntegral_univ, ← iUnion_unit_shifts,
    lintegral_iUnion (fun _ => measurableSet_Ico) pairwise_disjoint_unit_shifts]
  exact hsum_enorm.lt_top

lemma memLp_two_counterF : MemLp counterF 2 volume := by
  have hint_sq : Integrable (fun t => ‖counterF t‖ ^ 2) volume := by
    refine integrable_counterF.norm.mono'
      (continuous_counterF.norm.pow 2).aestronglyMeasurable
      (Eventually.of_forall fun t => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), sq]
    exact mul_le_of_le_one_left (norm_nonneg _) (norm_counterF_le_one t)
  exact (memLp_two_iff_integrable_sq_norm continuous_counterF.aestronglyMeasurable).mpr hint_sq

/-! ### Section 5: Pointwise Zak inversion `Zf = F₀` on `[0, 1)²` and `Zf ∈ L^∞(ℝ²)` -/

lemma summable_counterF_shifts {x : ℝ} (hx0 : x ∈ Ico (0 : ℝ) 1) (hx : x ≠ 1 / 2) :
    Summable fun k : ℤ => ‖counterF (x + (k : ℝ))‖ := by
  have hup : 0 < |x - 1 / 2| := abs_pos.mpr (sub_ne_zero.mpr hx)
  let C : ℝ := 10808 / |x - 1 / 2|
  have hnat : Summable fun n : ℕ => C / ((n + 1 : ℕ) : ℝ) ^ 2 := by
    have h0 : Summable fun n : ℕ => C * ((n : ℝ) ^ 2)⁻¹ :=
      (Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 2)).mul_left C
    simpa [div_eq_mul_inv] using (summable_nat_add_iff 1).mpr h0
  let maj : ℤ → ℝ := fun k => if k = 0 then 1 else C / (k : ℝ) ^ 2
  have hmaj : Summable maj := by
    refine Summable.of_nat_of_neg ?_ ?_
    · rw [← summable_nat_add_iff 1]
      exact hnat.congr fun n => by
        have hne : ((n + 1 : ℕ) : ℤ) ≠ 0 := by omega
        dsimp only [maj]; rw [if_neg hne]; push_cast; rfl
    · rw [← summable_nat_add_iff 1]
      exact hnat.congr fun n => by
        have hne : -((n + 1 : ℕ) : ℤ) ≠ 0 := by omega
        dsimp only [maj]; rw [if_neg hne]; push_cast; ring
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_) hmaj
  rw [counterF_add_int hx0 k]
  dsimp only [maj]
  by_cases hk : k = 0
  · subst hk; simp only [↓reduceIte]; exact norm_sliceF_le_one 0 x
  · simp only [hk, ↓reduceIte]
    refine (norm_sliceF_second_bound hk hx).trans (le_of_eq ?_)
    dsimp only [C]; ring

/-- Periodized `ω`-profile of `baseF x` with period `1`, lifted continuously to `AddCircle 1`. -/
def perBaseF (x ω : ℝ) : ℂ := baseF x (ω - (⌊ω⌋ : ℝ))

lemma periodic_perBaseF (x : ℝ) : Function.Periodic (perBaseF x) 1 := fun ω => by
  unfold perBaseF
  have hfl : ⌊ω + 1⌋ = ⌊ω⌋ + 1 := Int.floor_add_one ω
  rw [hfl]; push_cast; congr 1; ring

lemma continuous_perBaseF {x : ℝ} (hx : x ≠ 1 / 2) : Continuous (perBaseF x) := by
  rw [continuous_iff_continuousAt]
  intro ω
  set m : ℤ := ⌊ω⌋
  by_cases hint : ω = (m : ℝ)
  · have hev : perBaseF x =ᶠ[𝓝 ω] fun _ => (0 : ℂ) := by
      filter_upwards [Ioo_mem_nhds (show (m : ℝ) - 1 / 4 < ω by linarith)
        (show ω < (m : ℝ) + 1 / 4 by linarith)] with s hs
      unfold perBaseF
      by_cases hge : (m : ℝ) ≤ s
      · have hfl : ⌊s⌋ = m := Int.floor_eq_iff.mpr ⟨hge, by linarith [hs.2]⟩
        rw [hfl]; exact baseF_eq_zero_of_ω x (by rw [le_abs]; right; linarith [hs.2])
      · push Not at hge
        have hfl : ⌊s⌋ = m - 1 :=
          Int.floor_eq_iff.mpr ⟨by push_cast; linarith [hs.1], by push_cast; linarith⟩
        rw [hfl]; exact baseF_eq_zero_of_ω x (by push_cast; rw [le_abs]; left; linarith [hs.1])
    exact continuousAt_const.congr hev.symm
  · have hgt : (m : ℝ) < ω := lt_of_le_of_ne (Int.floor_le ω) (Ne.symm hint)
    have hlt : ω < (m : ℝ) + 1 := Int.lt_floor_add_one ω
    have hev : perBaseF x =ᶠ[𝓝 ω] fun s => baseF x (s - (m : ℝ)) :=
      Filter.eventually_of_mem (Ioo_mem_nhds hgt hlt) fun s hs => by
        unfold perBaseF; rw [Int.floor_eq_iff.mpr ⟨hs.1.le, hs.2⟩]
    exact (((continuous_baseF_ω hx).comp (continuous_id'.sub continuous_const)).continuousAt).congr
      hev.symm

/-- Exact pointwise Zak inversion: for every `x ∈ [0, 1) \ {1/2}` and `ω ∈ ℝ`,
`Zf(x, ω) = perBaseF x ω` (and in particular `Zf(x, ω) = baseF x ω` for `ω ∈ [0, 1)`). -/
lemma zakTransform_counterF_eq_perBaseF {x : ℝ} (hx0 : x ∈ Ico (0 : ℝ) 1) (hx : x ≠ 1 / 2)
    (ω : ℝ) :
    zakTransform counterF (x, ω) = perBaseF x ω := by
  have h1 : Fact ((0 : ℝ) < 1) := ⟨zero_lt_one⟩
  let gC : C(AddCircle (1 : ℝ), ℂ) :=
    ⟨(periodic_perBaseF x).lift,
      continuous_coinduced_dom.mpr (continuous_perBaseF hx)⟩
  have hcoeff : ∀ n : ℤ, fourierCoeff gC n = counterF (x + ((-n : ℤ) : ℝ)) := fun n => by
    rw [fourierCoeff_eq_intervalIntegral gC n 0, zero_add, div_one, one_smul,
      counterF_add_int hx0 (-n)]
    unfold sliceF
    refine intervalIntegral.integral_congr_ae ?_
    have hne1 : ∀ᵐ s : ℝ ∂volume, s ≠ 1 := by rw [ae_iff]; simp
    filter_upwards [hne1] with s hs1 hs
    rw [uIoc_of_le zero_le_one] at hs
    have hs_ico : s ∈ Ico (0 : ℝ) 1 := ⟨hs.1.le, lt_of_le_of_ne hs.2 hs1⟩
    have hgC : gC (s : AddCircle (1 : ℝ)) = baseF x s := by
      change perBaseF x s = baseF x s
      unfold perBaseF
      have hfl0 : ⌊s⌋ = 0 := Int.floor_eq_iff.mpr ⟨by simpa using hs_ico.1, by simpa using hs_ico.2⟩
      rw [hfl0]; simp
    rw [hgC, fourier_coe_apply, smul_eq_mul, mul_comm]
    congr 1
    unfold oscExp
    congr 1
    push_cast
    ring
  have hsum_c : Summable (fourierCoeff gC) := by
    refine Summable.of_norm ?_
    have heq : (fun n : ℤ => ‖fourierCoeff gC n‖) = fun n : ℤ => ‖counterF (x + ((-n : ℤ) : ℝ))‖ :=
      funext fun n => by rw [hcoeff n]
    rw [heq]
    exact (Equiv.neg ℤ).summable_iff.mpr (summable_counterF_shifts hx0 hx)
  have hpt := has_pointwise_sum_fourier_series_of_summable hsum_c (ω : AddCircle (1 : ℝ))
  have htsum : (∑' n : ℤ, fourierCoeff gC n • fourier n (ω : AddCircle (1 : ℝ))) = perBaseF x ω :=
    hpt.tsum_eq
  rw [← htsum]
  unfold zakTransform
  rw [← (Equiv.neg ℤ).tsum_eq]
  refine tsum_congr fun n => ?_
  dsimp only [Equiv.neg_apply]
  simp only [Equiv.neg_apply]
  rw [hcoeff n, fourier_coe_apply, smul_eq_mul]
  congr 1
  push_cast
  ring

lemma zakTransform_counterF_eq_baseF {x ω : ℝ} (hx0 : x ∈ Ico (0 : ℝ) 1) (hx : x ≠ 1 / 2)
    (hω0 : ω ∈ Ico (0 : ℝ) 1) :
    zakTransform counterF (x, ω) = baseF x ω := by
  rw [zakTransform_counterF_eq_perBaseF hx0 hx ω]
  unfold perBaseF
  have hfl0 : ⌊ω⌋ = 0 := Int.floor_eq_iff.mpr ⟨by simpa using hω0.1, by simpa using hω0.2⟩
  rw [hfl0]; simp

lemma zakTransform_quasiperiodic_int (f : ℝ → ℂ) (x ω : ℝ) (m : ℤ) :
    zakTransform f (x + (m : ℝ), ω) =
      oscExp m ω * zakTransform f (x, ω) := by
  unfold zakTransform
  rw [← tsum_mul_left, ← (Equiv.addRight (-m)).tsum_eq]
  refine tsum_congr fun k => ?_
  change f (x + (m : ℝ) + ((k + -m : ℤ) : ℝ)) *
      Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * ((k + -m : ℤ) : ℂ) * (ω : ℂ)) =
      oscExp m ω * (f (x + (k : ℝ)) *
        Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (ω : ℂ)))
  have harg : x + (m : ℝ) + ((k + -m : ℤ) : ℝ) = x + (k : ℝ) := by push_cast; ring
  have hexp : Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * ((k + -m : ℤ) : ℂ) * (ω : ℂ)) =
      oscExp m ω * Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (ω : ℂ)) := by
    unfold oscExp; rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [harg, hexp]; ring

lemma halfInt_ae_ne : ∀ᵐ x : ℝ ∂volume, x - (⌊x⌋ : ℝ) ≠ 1 / 2 := by
  let S : Set ℝ := ⋃ m : ℤ, {((m : ℝ) + 1 / 2)}
  have hcnt : S.Countable := countable_iUnion fun _ => countable_singleton _
  have hnull : volume S = 0 := hcnt.measure_zero volume
  filter_upwards [compl_mem_ae_iff.mpr hnull] with x hx hbad
  apply hx
  refine mem_iUnion.mpr ⟨⌊x⌋, ?_⟩
  rw [mem_singleton_iff]; linarith

lemma ae_norm_zakTransform_counterF_le_one :
    ∀ᵐ p : ℝ × ℝ ∂volume, ‖zakTransform counterF p‖ ≤ 1 := by
  have hae : ∀ᵐ p : ℝ × ℝ ∂(volume.prod volume), p.1 - (⌊p.1⌋ : ℝ) ≠ 1 / 2 :=
    Measure.QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst halfInt_ae_ne
  filter_upwards [hae] with ⟨x, ω⟩ hx
  dsimp only at hx
  set m : ℤ := ⌊x⌋
  set x0 : ℝ := x - (m : ℝ)
  have hx0 : x0 ∈ Ico (0 : ℝ) 1 :=
    ⟨sub_nonneg.mpr (Int.floor_le x), sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one x)⟩
  have hsplit : x = x0 + (m : ℝ) := by dsimp only [x0]; ring
  rw [hsplit, zakTransform_quasiperiodic_int, norm_mul, norm_oscExp, one_mul,
    zakTransform_counterF_eq_perBaseF hx0 hx ω]
  exact norm_baseF_le_one _ _

lemma aEStronglyMeasurable_zakTransform_counterF :
    AEStronglyMeasurable (zakTransform counterF) volume := by
  have hmeas_term : ∀ k : ℤ, Measurable fun p : ℝ × ℝ =>
      counterF (p.1 + (k : ℝ)) *
        Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (p.2 : ℂ)) := fun k =>
    (continuous_counterF.comp (continuous_fst.add continuous_const)).measurable.mul
      (by fun_prop)
  -- Measurability of `tsum` via limit of symmetric partial sums on a.e. `p`.
  let partSum : ℕ → ℝ × ℝ → ℂ := fun N p =>
    ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
      counterF (p.1 + (k : ℝ)) *
        Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (p.2 : ℂ))
  have hmp : ∀ N : ℕ, AEStronglyMeasurable (partSum N) volume := fun N =>
    (Finset.measurable_sum _ fun k _ => hmeas_term k).aestronglyMeasurable
  have hae : ∀ᵐ p : ℝ × ℝ ∂(volume.prod volume), p.1 - (⌊p.1⌋ : ℝ) ≠ 1 / 2 :=
    Measure.QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst halfInt_ae_ne
  refine aestronglyMeasurable_of_tendsto_ae atTop hmp ?_
  filter_upwards [hae] with ⟨x, ω⟩ hx
  dsimp only at hx
  set m : ℤ := ⌊x⌋
  set x0 : ℝ := x - (m : ℝ)
  have hx0 : x0 ∈ Ico (0 : ℝ) 1 :=
    ⟨sub_nonneg.mpr (Int.floor_le x), sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one x)⟩
  have hsum_norm : Summable fun k : ℤ =>
      ‖counterF (x + (k : ℝ)) *
        Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (ω : ℂ))‖ := by
    have hnorm : ∀ k : ℤ,
        ‖counterF (x + (k : ℝ)) *
          Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (ω : ℂ))‖ =
        ‖counterF (x0 + ((k + m : ℤ) : ℝ))‖ := fun k => by
      rw [norm_mul]
      have hexp : -2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (ω : ℂ) =
          ((-2 * Real.pi * (k : ℝ) * ω : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [hexp, Complex.norm_exp_ofReal_mul_I, mul_one]
      congr 2; dsimp only [x0]; push_cast; ring
    simp_rw [hnorm]
    exact (Equiv.addRight m).summable_iff.mpr (summable_counterF_shifts hx0 hx)
  have hhs : HasSum (fun k : ℤ => counterF (x + (k : ℝ)) *
      Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (ω : ℂ)))
      (zakTransform counterF (x, ω)) :=
    (Summable.of_norm hsum_norm).hasSum
  have htend_fin : Tendsto (fun N : ℕ => Finset.Icc (-(N : ℤ)) (N : ℤ)) atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro S
    obtain ⟨N, hN⟩ := exists_nat_ge (S.sup fun k : ℤ => k.natAbs)
    refine ⟨N, fun M hM k hk => Finset.mem_Icc.mpr ?_⟩
    have hle : k.natAbs ≤ M := (Finset.le_sup (f := fun j : ℤ => j.natAbs) hk).trans (hN.trans hM)
    have habs : |k| ≤ (M : ℤ) := by
      have h1 : ((k.natAbs : ℕ) : ℤ) ≤ (M : ℤ) := Int.ofNat_le.mpr hle
      rwa [Int.natCast_natAbs] at h1
    exact abs_le.mp habs
  exact hhs.comp htend_fin

lemma memLp_top_zakTransform_counterF : MemLp (zakTransform counterF) ⊤ volume :=
  memLp_top_of_bound aEStronglyMeasurable_zakTransform_counterF 1
    ae_norm_zakTransform_counterF_le_one

/-! ### Section 6: Fourier transform `f̂ ∈ C₀(ℝ) ∩ L^∞(ℝ) ⊆ VMO(ℝ)` -/

/-- Exact Zak–Fourier representation: `f̂(ξ) = ∫_0^1 F₀(x, ξ) e^{-2π i x ξ} dx`
(with `F₀` periodized in its second variable). -/
lemma fourierTransform_counterF_eq (ξ : ℝ) :
    fourierTransform counterF ξ =
      ∫ x in (0 : ℝ)..1,
        perBaseF x ξ * Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (x : ℂ) * (ξ : ℂ)) := by
  unfold fourierTransform
  let G : ℝ → ℂ := fun t =>
    counterF t * Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (t : ℂ) * (ξ : ℂ))
  have hnorm_G : ∀ t : ℝ, ‖G t‖ = ‖counterF t‖ := fun t => by
    dsimp only [G]; rw [norm_mul]
    have : -2 * (Real.pi : ℂ) * Complex.I * (t : ℂ) * (ξ : ℂ) =
        ((-2 * Real.pi * t * ξ : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [this, Complex.norm_exp_ofReal_mul_I, mul_one]
  have hint_G : Integrable G volume :=
    integrable_counterF.norm.mono'
      (continuous_counterF.mul (by fun_prop)).aestronglyMeasurable
      (Eventually.of_forall fun t => (hnorm_G t).le)
  have hdecomp : ∫ t : ℝ, G t =
      ∑' k : ℤ, ∫ x in Ico (0 : ℝ) 1, G (x + (k : ℝ)) := by
    rw [← setIntegral_univ, ← iUnion_unit_shifts,
      integral_iUnion (fun _ => measurableSet_Ico) pairwise_disjoint_unit_shifts
        hint_G.integrableOn]
    exact tsum_congr fun k => shift_setIntegral_eq G k
  change ∫ t : ℝ, G t = _
  rw [hdecomp]
  -- Interchange `∑' k : ℤ` and `∫ x in Ico 0 1` by `integral_tsum_of_summable_integral_norm`.
  let fk : ℤ → ℝ → ℂ := fun k x => G (x + (k : ℝ))
  have hfk_int : ∀ k : ℤ, Integrable (fk k) (volume.restrict (Ico (0 : ℝ) 1)) := fun k =>
    (((continuous_counterF.comp (continuous_id'.add continuous_const)).mul
      (by fun_prop)).continuousOn.integrableOn_compact isCompact_Icc).mono_set Ico_subset_Icc_self
  have hfk_sum : Summable fun k : ℤ => ∫ x in Ico (0 : ℝ) 1, ‖fk k x‖ := by
    refine summable_slice_l1.congr fun k =>
      setIntegral_congr_fun measurableSet_Ico fun x _ => (hnorm_G _).symm
  rw [show (∑' k : ℤ, ∫ x in Ico (0 : ℝ) 1, G (x + (k : ℝ))) =
      ∫ x in Ico (0 : ℝ) 1, ∑' k : ℤ, fk k x from
      integral_tsum_of_summable_integral_norm hfk_int hfk_sum]
  rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Ico_eq_integral_Ioc]
  refine setIntegral_congr_ae measurableSet_Ico ?_
  have hne : ∀ᵐ x : ℝ ∂volume, x ≠ 1 / 2 := by rw [ae_iff]; simp
  filter_upwards [hne] with x hx hx0
  have hterm : ∀ k : ℤ, fk k x =
      (counterF (x + (k : ℝ)) *
        Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (ξ : ℂ))) *
      Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (x : ℂ) * (ξ : ℂ)) := fun k => by
    dsimp only [fk, G]
    rw [mul_assoc (counterF _), ← Complex.exp_add]; congr 1; congr 1; push_cast; ring
  simp_rw [hterm, tsum_mul_right]
  change zakTransform counterF (x, ξ) * _ = _
  rw [zakTransform_counterF_eq_perBaseF hx0 hx ξ]

lemma fourierTransform_counterF_centered (ω : ℝ) (m : ℤ) (hω : ω ∈ Ico (0 : ℝ) 1) :
    fourierTransform counterF (ω + (m : ℝ)) =
      Complex.I * ((chi (ω - 1 / 2) : ℝ) : ℂ) *
        Complex.exp (-(Real.pi : ℂ) * Complex.I * (m : ℂ)) *
        starRingEnd ℂ (∫ u in (-1 / 4 : ℝ)..(1 / 4),
          (((chi u : ℝ) : ℂ) *
            Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((u + 1 / 2 : ℝ) : ℂ) * (ω : ℂ))) *
          vortexK (ω - 1 / 2) u * oscExp m u) := by
  rw [fourierTransform_counterF_eq]
  have hfl : ⌊ω + (m : ℝ)⌋ = m := by
    rw [Int.floor_add_intCast, (Int.floor_eq_iff.mpr ⟨by simpa using hω.1, by simpa using hω.2⟩ : ⌊ω⌋ = 0),
      zero_add]
  have hper : ∀ x : ℝ, perBaseF x (ω + (m : ℝ)) = baseF x ω := fun x => by
    unfold perBaseF; rw [hfl, add_sub_cancel_right]
  simp_rw [hper]
  have hshift : ∫ x in (0 : ℝ)..1,
        baseF x ω * Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (x : ℂ) * ((ω + (m : ℝ) : ℝ) : ℂ)) =
      ∫ u in (-1 / 2 : ℝ)..(1 / 2),
        baseF (u + 1 / 2) ω *
          Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * ((u + 1 / 2 : ℝ) : ℂ) *
            ((ω + (m : ℝ) : ℝ) : ℂ)) := by
    have := intervalIntegral.integral_comp_add_right
      (fun x : ℝ => baseF x ω *
        Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (x : ℂ) * ((ω + (m : ℝ) : ℝ) : ℂ)))
      (1 / 2 : ℝ) (a := (-1 / 2 : ℝ)) (b := (1 / 2 : ℝ))
    have ha : (-1 / 2 : ℝ) + 1 / 2 = 0 := by norm_num
    have hb : (1 / 2 : ℝ) + 1 / 2 = 1 := by norm_num
    rw [ha, hb] at this
    exact this.symm
  rw [hshift]
  have htrim : ∫ u in (-1 / 2 : ℝ)..(1 / 2),
        baseF (u + 1 / 2) ω *
          Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * ((u + 1 / 2 : ℝ) : ℂ) *
            ((ω + (m : ℝ) : ℝ) : ℂ)) =
      ∫ u in (-1 / 4 : ℝ)..(1 / 4),
        baseF (u + 1 / 2) ω *
          Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * ((u + 1 / 2 : ℝ) : ℂ) *
            ((ω + (m : ℝ) : ℝ) : ℂ)) := by
    rw [intervalIntegral.integral_of_le (by norm_num),
      intervalIntegral.integral_of_le (by norm_num)]
    refine setIntegral_eq_of_subset_of_ae_sdiff_eq_zero measurableSet_Ioc.nullMeasurableSet
      (fun u hu => ⟨by linarith [hu.1], by linarith [hu.2]⟩)
      (Eventually.of_forall fun u ⟨_, hnot⟩ => ?_)
    have hge : 1 / 4 ≤ |u| := by
      rw [mem_Ioc, not_and_or, not_lt, not_le] at hnot
      rw [le_abs]
      rcases hnot with h1 | h2
      · right; linarith
      · left; linarith
    rw [baseF_eq_zero_of_x (by simpa using hge) ω, zero_mul]
  have hconj_int : ∀ F : ℝ → ℂ, (starRingEnd ℂ) (∫ u in (-1 / 4 : ℝ)..(1 / 4), F u) =
      ∫ u in (-1 / 4 : ℝ)..(1 / 4), (starRingEnd ℂ) (F u) := fun F => by
    rw [intervalIntegral.integral_of_le (by norm_num),
      intervalIntegral.integral_of_le (by norm_num), ← integral_conj]
  rw [htrim, hconj_int, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun u _ => ?_
  unfold baseF oscExp
  rw [add_sub_cancel_right, vortexK_swap u (ω - 1 / 2)]
  simp only [map_mul, Complex.conj_ofReal, ← Complex.exp_conj,
    Complex.conj_I, Complex.conj_ofNat, map_intCast]
  have hexp : Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * ((u + 1 / 2 : ℝ) : ℂ) *
        ((ω + (m : ℝ) : ℝ) : ℂ)) =
      Complex.exp (-(Real.pi : ℂ) * Complex.I * (m : ℂ)) *
      Complex.exp (2 * (Real.pi : ℂ) * -Complex.I * ((u + 1 / 2 : ℝ) : ℂ) * (ω : ℂ)) *
      Complex.exp (2 * (Real.pi : ℂ) * -Complex.I * (m : ℂ) * (u : ℂ)) := by
    rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
  rw [hexp]
  push_cast
  ring

lemma norm_fourierTransform_counterF_le_one (ξ : ℝ) :
    ‖fourierTransform counterF ξ‖ ≤ 1 := by
  rw [fourierTransform_counterF_eq]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := (1 : ℝ))
      fun x _ => ?_).trans (by norm_num)
  rw [norm_mul]
  have hexp : -2 * (Real.pi : ℂ) * Complex.I * (x : ℂ) * (ξ : ℂ) =
      ((-2 * Real.pi * x * ξ : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [hexp, Complex.norm_exp_ofReal_mul_I, mul_one]
  exact norm_baseF_le_one _ _

lemma norm_fourierTransform_first_bound {ω : ℝ} (hω : ω ∈ Ico (0 : ℝ) 1) {m : ℤ} (hm : m ≠ 0) :
    ‖fourierTransform counterF (ω + (m : ℝ))‖ ≤ 120 / |(m : ℝ)| := by
  let α : ℂ := 2 * (Real.pi : ℂ) * Complex.I * (ω : ℂ)
  let eω : ℝ → ℂ := fun u => Complex.exp (α * ((u + 1 / 2 : ℝ) : ℂ))
  let ψ : ℝ → ℂ := fun u => ((chi u : ℝ) : ℂ) * eω u
  let ψ' : ℝ → ℂ := fun u => (((chi1 u : ℝ) : ℂ) + ((chi u : ℝ) : ℂ) * α) * eω u
  have hnorm_eω : ∀ u : ℝ, ‖eω u‖ = 1 := fun u => by
    dsimp only [eω, α]
    have : 2 * (Real.pi : ℂ) * Complex.I * (ω : ℂ) * ((u + 1 / 2 : ℝ) : ℂ) =
        ((2 * Real.pi * ω * (u + 1 / 2) : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [this, Complex.norm_exp_ofReal_mul_I]
  have hd_eω : ∀ u : ℝ, HasDerivAt eω (α * eω u) u := fun u => by
    have hlin : HasDerivAt (fun t : ℝ => α * ((t + 1 / 2 : ℝ) : ℂ)) α u := by
      have ht : HasDerivAt (fun t : ℝ => ((t + 1 / 2 : ℝ) : ℂ)) 1 u :=
        Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt u
          ((hasDerivAt_id' u).add_const (1 / 2 : ℝ))
      exact (ht.const_mul α).congr_deriv (by ring)
    exact ((Complex.hasDerivAt_exp _).comp u hlin).congr_deriv (by dsimp only [eω]; ring)
  have hdψ : ∀ u : ℝ, HasDerivAt ψ (ψ' u) u := fun u => by
    have hc : HasDerivAt (fun t : ℝ => ((chi t : ℝ) : ℂ)) ((chi1 u : ℝ) : ℂ) u :=
      Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt u (hasDerivAt_chi u)
    exact (hc.mul (hd_eω u)).congr_deriv (by dsimp only [ψ']; ring)
  have hcψ' : Continuous ψ' := by
    have h1 := Complex.continuous_ofReal.comp continuous_chi1
    have h2 : Continuous fun u : ℝ => ((chi u : ℝ) : ℂ) * α :=
      (Complex.continuous_ofReal.comp continuous_chi).mul continuous_const
    have h3 : Continuous eω := by dsimp only [eω]; fun_prop
    exact (h1.add h2).mul h3
  have hb0 : ∀ u : ℝ, ‖ψ u‖ ≤ 1 := fun u => by
    dsimp only [ψ]; rw [norm_mul, hnorm_eω, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (chi_bounds u).1]
    exact (chi_bounds u).2
  have hb1 : ∀ u : ℝ, ‖ψ' u‖ ≤ 110 := fun u => by
    dsimp only [ψ']; rw [norm_mul, hnorm_eω, mul_one]
    refine (norm_add_le _ _).trans ?_
    rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (chi_bounds u).1]
    have hα : ‖α‖ ≤ 8 := by
      dsimp only [α]
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
        Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one, Complex.norm_real,
        Real.norm_of_nonneg hω.1]
      nlinarith [Real.pi_le_four, Real.pi_pos, hω.1, hω.2]
    have hca : chi u * ‖α‖ ≤ 8 := by nlinarith [(chi_bounds u).1, (chi_bounds u).2, hα]
    linarith [abs_chi1_le u]
  have hmain : ∀ v : ℝ, v ≠ 0 →
      ‖∫ u in (-1 / 4 : ℝ)..(1 / 4), ψ u * vortexK v u * oscExp m u‖ ≤ 120 / |(m : ℝ)| :=
    fun v hv => by
      have h := osc_vortex_first_bound (M0 := 1) (M1 := 110) (by norm_num) (by norm_num)
        hdψ hcψ'
        (by dsimp only [ψ]; rw [chi_eq_zero (by norm_num)]; simp)
        (by dsimp only [ψ]; rw [chi_eq_zero (by norm_num)]; simp)
        hb0 hb1 hv hm
      have hmp : 0 < |(m : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hm)
      exact h.trans (div_le_div_of_nonneg_right (by norm_num) hmp.le)
  have hall : ∀ v : ℝ,
      ‖∫ u in (-1 / 4 : ℝ)..(1 / 4), ψ u * vortexK v u * oscExp m u‖ ≤ 120 / |(m : ℝ)| :=
    fun v => by
      by_cases hv : v = 0
      · subst hv
        have hcψ : Continuous ψ := continuous_iff_continuousAt.mpr fun u => (hdψ u).continuousAt
        have hc := (continuous_osc_vortex hcψ hb0 m).norm
        have htend : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝 (0 : ℝ)) :=
          tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        exact le_of_tendsto (hc.continuousAt.tendsto.comp htend)
          (Eventually.of_forall fun n => hmain _ (ne_of_gt (by positivity)))
      · exact hmain v hv
  rw [fourierTransform_counterF_centered ω m hω, norm_mul, norm_mul, norm_mul,
    Complex.norm_I, one_mul, Complex.norm_real, Real.norm_of_nonneg (chi_bounds _).1,
    RCLike.norm_conj]
  have hexpm : ‖Complex.exp (-(Real.pi : ℂ) * Complex.I * (m : ℂ))‖ = 1 := by
    have : -(Real.pi : ℂ) * Complex.I * (m : ℂ) =
        ((-Real.pi * (m : ℝ) : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [this, Complex.norm_exp_ofReal_mul_I]
  rw [hexpm, mul_one]
  have hψ_eq : (fun u : ℝ =>
      (((chi u : ℝ) : ℂ) *
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((u + 1 / 2 : ℝ) : ℂ) * (ω : ℂ))) *
      vortexK (ω - 1 / 2) u * oscExp m u) =
      fun u => ψ u * vortexK (ω - 1 / 2) u * oscExp m u := by
    ext u; dsimp only [ψ, eω, α]; congr 3; ring
  rw [hψ_eq]
  exact (mul_le_of_le_one_left (norm_nonneg _) (chi_bounds _).2).trans (hall (ω - 1 / 2))

lemma continuous_fourierTransform_counterF : Continuous (fourierTransform counterF) := by
  unfold fourierTransform
  refine MeasureTheory.continuous_of_dominated
    (bound := fun x => ‖counterF x‖) ?_ ?_ integrable_counterF.norm ?_
  · intro ω
    exact continuous_counterF.aestronglyMeasurable.mul
      (Continuous.aestronglyMeasurable (by fun_prop))
  · intro ω
    exact Eventually.of_forall fun x => by
      rw [norm_mul]
      have : -2 * (Real.pi : ℂ) * Complex.I * (x : ℂ) * (ω : ℂ) =
          ((-2 * Real.pi * x * ω : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [this, Complex.norm_exp_ofReal_mul_I, mul_one]
  · exact Eventually.of_forall fun x => by fun_prop

lemma tendsto_fourierTransform_cocompact :
    Tendsto (fourierTransform counterF) (cocompact ℝ) (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  rw [cocompact_eq_atBot_atTop, Filter.eventually_sup, Filter.eventually_atBot, Filter.eventually_atTop]
  let R : ℝ := 120 / ε + 2
  have hdec : ∀ ξ : ℝ, ⌊ξ⌋ ≠ 0 → ‖fourierTransform counterF ξ‖ ≤ 120 / |(⌊ξ⌋ : ℝ)| :=
    fun ξ hm => by
      set m : ℤ := ⌊ξ⌋
      set ω : ℝ := ξ - (m : ℝ)
      have hω : ω ∈ Ico (0 : ℝ) 1 :=
        ⟨sub_nonneg.mpr (Int.floor_le ξ), sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one ξ)⟩
      have hξ : ξ = ω + (m : ℝ) := by dsimp only [ω]; ring
      rw [hξ]; exact norm_fourierTransform_first_bound hω hm
  refine ⟨⟨-R, fun ξ hξ => ?_⟩, ⟨R, fun ξ hξ => ?_⟩⟩
  · have hfl : (⌊ξ⌋ : ℝ) ≤ -R := (Int.floor_le ξ).trans hξ
    have hm : ⌊ξ⌋ ≠ 0 := by
      intro h0; simp [h0] at hfl; dsimp only [R] at hfl
      have : 0 < 120 / ε := by positivity
      linarith
    have hgt : 120 / ε < |(⌊ξ⌋ : ℝ)| :=
      lt_of_lt_of_le (by dsimp only [R] at hfl; linarith) (neg_le_abs _)
    rw [dist_zero_right]
    refine lt_of_le_of_lt (hdec ξ hm) ?_
    rw [div_lt_iff₀ (abs_pos.mpr (Int.cast_ne_zero.mpr hm))]
    have := (div_lt_iff₀ hε).mp hgt
    rwa [mul_comm]
  · have hfl : R - 1 < (⌊ξ⌋ : ℝ) := by linarith [Int.lt_floor_add_one ξ]
    have hgt : 120 / ε < (⌊ξ⌋ : ℝ) := by dsimp only [R] at hfl; linarith
    have hpos : 0 < (⌊ξ⌋ : ℝ) := lt_trans (by positivity) hgt
    have hm : ⌊ξ⌋ ≠ 0 := by intro h0; simp [h0] at hpos
    rw [dist_zero_right]
    refine lt_of_le_of_lt (hdec ξ hm) ?_
    rw [abs_of_pos hpos, div_lt_iff₀ hpos]
    have := (div_lt_iff₀ hε).mp hgt
    rwa [mul_comm]

lemma memLp_top_fourierTransform_counterF : MemLp (fourierTransform counterF) ⊤ volume :=
  memLp_top_of_bound continuous_fourierTransform_counterF.aestronglyMeasurable 1
    (Eventually.of_forall norm_fourierTransform_counterF_le_one)

lemma inVMO1D_fourierTransform_counterF : InVMO1D (fourierTransform counterF) :=
  inVMO1D_of_continuous_cocompact zero_le_one continuous_fourierTransform_counterF
    norm_fourierTransform_counterF_le_one tendsto_fourierTransform_cocompact

/-! ### Section 7: Uniform unit mean oscillation of `Zf` on shrinking squares around `(1/2, 1/2)` -/

lemma meanOsc2D_zakTransform_eq_one {r : ℝ} (hr0 : 0 < r) (hr8 : r ≤ 1 / 8) :
    meanOsc2D (zakTransform counterF) (1 / 2 - r / 2) (1 / 2 - r / 2) r = 1 := by
  set a : ℝ := 1 / 2 - r / 2
  have har : a + r = 1 / 2 + r / 2 := by dsimp only [a]; ring
  set Q : Set (ℝ × ℝ) := square2D a a r
  have hmQ : MeasurableSet Q := measurableSet_Icc.prod measurableSet_Icc
  have hvolQ : volume.real Q = r ^ 2 := by
    dsimp only [Q, square2D]
    rw [Measure.real, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc,
      add_sub_cancel_left, ← ENNReal.ofReal_mul hr0.le,
      ENNReal.toReal_ofReal (mul_nonneg hr0.le hr0.le), sq]
  have h1d_ne : ∀ᵐ x : ℝ ∂(volume : Measure ℝ), x ≠ 1 / 2 := by
    rw [ae_iff]
    have hs : {x : ℝ | ¬ x ≠ 1 / 2} = {(1 / 2 : ℝ)} := by ext x; simp
    rw [hs]; exact measure_singleton (1 / 2 : ℝ)
  have hae_ne : ∀ᵐ p : ℝ × ℝ ∂volume, p.1 ≠ 1 / 2 :=
    Measure.QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst h1d_ne
  have hZ_eq : ∀ᵐ p : ℝ × ℝ ∂volume.restrict Q,
      zakTransform counterF p = vortexK (p.1 - 1 / 2) (p.2 - 1 / 2) := by
    rw [ae_restrict_iff' hmQ]
    filter_upwards [hae_ne] with ⟨x, ω⟩ hx ⟨hxI, hωI⟩
    dsimp only at hx hxI hωI ⊢
    rw [har] at hxI hωI
    have hx0 : x ∈ Ico (0 : ℝ) 1 := ⟨by linarith [hxI.1], by linarith [hxI.2]⟩
    have hω0 : ω ∈ Ico (0 : ℝ) 1 := ⟨by linarith [hωI.1], by linarith [hωI.2]⟩
    have hxu : |x - 1 / 2| ≤ 1 / 8 := abs_le.mpr ⟨by linarith [hxI.1], by linarith [hxI.2]⟩
    have hωu : |ω - 1 / 2| ≤ 1 / 8 := abs_le.mpr ⟨by linarith [hωI.1], by linarith [hωI.2]⟩
    rw [zakTransform_counterF_eq_baseF hx0 hx hω0]
    unfold baseF
    rw [chi_eq_one hxu, chi_eq_one hωu]
    simp
  -- Average over `Q` vanishes by point symmetry `(x, ω) ↦ (1 - x, 1 - ω)`.
  have havg_zero : squareAvg (zakTransform counterF) a a r = 0 := by
    unfold squareAvg
    suffices hint0 : ∫ p in Q, zakTransform counterF p = 0 by
      dsimp only [Q] at hint0; rw [hint0, smul_zero]
    rw [integral_congr_ae hZ_eq]
    dsimp only [Q, square2D]
    rw [Measure.volume_eq_prod]
    -- Direct Fubini integral `∫ x in Icc a (a+r), ∫ ω in Icc a (a+r), K(x-1/2, ω-1/2)`:
    have h1 : ∫ p in Icc a (a + r) ×ˢ Icc a (a + r),
          vortexK (p.1 - 1 / 2) (p.2 - 1 / 2) ∂(volume.prod volume) =
        ∫ x in Icc a (a + r), ∫ ω in Icc a (a + r), vortexK (x - 1 / 2) (ω - 1 / 2) := by
      refine setIntegral_prod (fun p : ℝ × ℝ => vortexK (p.1 - 1 / 2) (p.2 - 1 / 2)) ?_
      have hmeasK : AEStronglyMeasurable
          (fun p : ℝ × ℝ => vortexK (p.1 - 1 / 2) (p.2 - 1 / 2)) (volume.prod volume) := by
        have hm : Measurable fun p : ℝ × ℝ => vortexK (p.1 - 1 / 2) (p.2 - 1 / 2) := by
          unfold vortexK
          refine Measurable.ite ?_ measurable_const (by fun_prop)
          exact (measurableSet_eq_fun (by fun_prop) measurable_const).inter
            (measurableSet_eq_fun (by fun_prop) measurable_const)
        exact hm.aestronglyMeasurable
      refine IntegrableOn.of_bound ?_ hmeasK.restrict 1
        (Eventually.of_forall fun p => norm_vortexK_le_one _ _)
      rw [Measure.prod_prod, Real.volume_Icc]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
    rw [h1]
    let Φ : ℝ → ℂ := fun x => ∫ ω in Icc a (a + r), vortexK (x - 1 / 2) (ω - 1 / 2)
    have hΦ_odd : ∀ x : ℝ, Φ (1 - x) = -Φ x := fun x => by
      dsimp only [Φ]
      rw [integral_Icc_eq_integral_Ioc, integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le (by linarith),
        ← intervalIntegral.integral_of_le (by linarith),
        ← intervalIntegral.integral_neg]
      have hsub := intervalIntegral.integral_comp_sub_left
        (fun ω : ℝ => vortexK ((1 - x) - 1 / 2) (ω - 1 / 2)) (1 : ℝ)
        (a := a) (b := a + r)
      have ha1 : 1 - (a + r) = a := by rw [har]; dsimp only [a]; ring
      have ha2 : 1 - a = a + r := by rw [har]; dsimp only [a]; ring
      rw [ha1, ha2] at hsub
      rw [← hsub]
      refine intervalIntegral.integral_congr fun ω _ => ?_
      have h1x : (1 - x) - 1 / 2 = -(x - 1 / 2) := by ring
      have h1ω : (1 - ω) - 1 / 2 = -(ω - 1 / 2) := by ring
      rw [h1x, h1ω, vortexK_neg]
    change ∫ x in Icc a (a + r), Φ x = 0
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith)]
    have hself : ∫ x in a..(a + r), Φ x = -(∫ x in a..(a + r), Φ x) := by
      have hsub := intervalIntegral.integral_comp_sub_left Φ (1 : ℝ) (a := a) (b := a + r)
      have ha1 : 1 - (a + r) = a := by rw [har]; dsimp only [a]; ring
      have ha2 : 1 - a = a + r := by rw [har]; dsimp only [a]; ring
      rw [ha1, ha2] at hsub
      calc ∫ x in a..(a + r), Φ x
          = ∫ x in a..(a + r), Φ (1 - x) := hsub.symm
        _ = ∫ x in a..(a + r), -Φ x := intervalIntegral.integral_congr fun x _ => hΦ_odd x
        _ = -(∫ x in a..(a + r), Φ x) := intervalIntegral.integral_neg
    have h2 : (2 : ℂ) * ∫ x in a..(a + r), Φ x = 0 := by
      rw [two_mul, add_eq_zero_iff_eq_neg]; exact hself
    exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
  -- Now `‖Zf(p) - 0‖ = 1` a.e. on `Q`, so `meanOsc2D = r⁻² * r² = 1`.
  unfold meanOsc2D
  rw [havg_zero]
  have hnorm1 : ∀ᵐ p : ℝ × ℝ ∂volume.restrict Q, ‖zakTransform counterF p - 0‖ = 1 := by
    filter_upwards [hZ_eq, ae_restrict_of_ae hae_ne] with p hp hne
    rw [sub_zero, hp]
    exact norm_vortexK_of_ne fun h => hne (by linarith [h.1])
  change (r ^ 2)⁻¹ * ∫ p in Q, ‖zakTransform counterF p - 0‖ = 1
  rw [integral_congr_ae hnorm1, setIntegral_const, smul_eq_mul, mul_one, hvolQ,
    inv_mul_cancel₀ (pow_pos hr0 2).ne']

lemma not_inVMOLoc2D_zakTransform_counterF :
    ¬ InVMOLoc2D (zakTransform counterF) := by
  intro ⟨_, hloc⟩
  let U : Set (ℝ × ℝ) := Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1
  have hU_open : IsOpen U := isOpen_Ioo.prod isOpen_Ioo
  have hU_bdd : Bornology.IsBounded U :=
    (Metric.isBounded_Ioo (0 : ℝ) 1).prod (Metric.isBounded_Ioo (0 : ℝ) 1)
  obtain ⟨_, hvmo⟩ := hloc U hU_open hU_bdd
  obtain ⟨δ, hδ, hsmall⟩ := hvmo (1 / 2) (by norm_num)
  let r : ℝ := min (δ / 2) (1 / 8)
  have hr0 : 0 < r := lt_min (half_pos hδ) (by norm_num)
  have hrδ : r < δ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ)
  have hr8 : r ≤ 1 / 8 := min_le_right _ _
  have hsub : square2D (1 / 2 - r / 2) (1 / 2 - r / 2) r ⊆ U := by
    rintro ⟨x, ω⟩ ⟨hx, hω⟩
    exact ⟨⟨by linarith [hx.1], by linarith [hx.2]⟩,
      ⟨by linarith [hω.1], by linarith [hω.2]⟩⟩
  have hlt := hsmall (1 / 2 - r / 2) (1 / 2 - r / 2) r hr0 hrδ hsub
  rw [meanOsc2D_zakTransform_eq_one hr0 hr8] at hlt
  linarith

/-- Complete disproof of `OMA.S_mo_286015.main`. -/
theorem disproof : ¬ (type_of% @OMA.S_mo_286015.main) := fun hmain =>
  not_inVMOLoc2D_zakTransform_counterF
    (hmain counterF
      integrable_counterF
      memLp_two_counterF
      memLp_top_counterF
      memLp_top_fourierTransform_counterF
      memLp_top_zakTransform_counterF
      inVMO1D_counterF
      inVMO1D_fourierTransform_counterF)

end MO286015Proof

end

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_286015.main) := MO286015Proof.disproof
