import OMAStatements.S_mo_424326
import Mathlib

noncomputable section

namespace MO424326Disproof

open OMA.S_mo_424326 Set Filter Topology Complex

/-! ### Part 1: Gevrey-`3/2` flat function `g(s) = exp(-1/s²)` (`s > 0`), `0` (`s ≤ 0`) -/

def gC (w : ℂ) : ℂ := Complex.exp (-(w ^ 2)⁻¹)

lemma gC_contDiffOn : ContDiffOn ℂ ⊤ gC {w : ℂ | 0 < w.re} := by
  have hopen : IsOpen {w : ℂ | 0 < w.re} := isOpen_lt continuous_const Complex.continuous_re
  refine DifferentiableOn.contDiffOn (fun w (hw : 0 < w.re) => ?_) hopen
  have hne : w ≠ 0 := by intro h; rw [h, zero_re] at hw; exact lt_irrefl 0 hw
  exact (((differentiableAt_id.pow 2).inv (pow_ne_zero 2 hne)).neg).cexp.differentiableWithinAt

lemma gC_iteratedDeriv_diffOn (k : ℕ) :
    DifferentiableOn ℂ (iteratedDeriv k gC) {w : ℂ | 0 < w.re} := by
  have hopen : IsOpen {w : ℂ | 0 < w.re} := isOpen_lt continuous_const Complex.continuous_re
  exact ((gC_contDiffOn.of_le le_top : ContDiffOn ℂ (↑(k + 1)) gC _).differentiableOn_iteratedDerivWithin
    (by norm_cast; exact Nat.lt_succ_self k) hopen.uniqueDiffOn).congr
    fun z hz => (iteratedDerivWithin_of_isOpen hopen hz).symm

/-- Cauchy derivative estimate on the disc `|w - s| ≤ s / 4` in `{Re w > 0}`. -/
lemma norm_iteratedDeriv_gC_le (k : ℕ) {s : ℝ} (hs : 0 < s) :
    ‖iteratedDeriv k gC (s : ℂ)‖ ≤
      (k.factorial : ℝ) * (4 / s) ^ k * Real.exp (-(6 * s ^ 2)⁻¹) := by
  have hR : 0 < s / 4 := by linarith
  have hdiff : DiffContOnCl ℂ gC (Metric.ball (s : ℂ) (s / 4)) := by
    refine DifferentiableOn.diffContOnCl (gC_contDiffOn.differentiableOn (by decide) |>.mono ?_)
    rw [closure_ball (s : ℂ) hR.ne']
    intro z hz
    have hzn : ‖z - (s : ℂ)‖ ≤ s / 4 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hz
    have hre : |z.re - s| ≤ s / 4 := (Complex.abs_re_le_norm (z - (s : ℂ))).trans hzn
    change 0 < z.re
    rw [abs_le] at hre; linarith
  have hsph : ∀ z ∈ Metric.sphere (s : ℂ) (s / 4),
      ‖gC z‖ ≤ Real.exp (-(6 * s ^ 2)⁻¹) := by
    intro z hz
    have hzn : ‖z - (s : ℂ)‖ = s / 4 := by simpa [Metric.mem_sphere, dist_eq_norm] using hz
    have hsne : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
    set ζ : ℂ := (z - (s : ℂ)) / (s : ℂ)
    have hζ : ‖ζ‖ = 1 / 4 := by
      simp only [ζ, norm_div, hzn, Complex.norm_real, Real.norm_of_nonneg hs.le]
      field_simp
    have hz_eq : z = (s : ℂ) * (1 + ζ) := by simp only [ζ]; field_simp; ring
    set q : ℂ := (1 + ζ) ^ 2
    have hq_exp : q = 1 + 2 * ζ + ζ ^ 2 := by simp only [q]; ring
    have hq_re : 7 / 16 ≤ q.re := by
      have h1 : -(1 / 4 : ℝ) ≤ ζ.re := by
        have := neg_abs_le ζ.re
        linarith [Complex.abs_re_le_norm ζ, hζ]
      have h2 : -(1 / 16 : ℝ) ≤ (ζ ^ 2).re := by
        have hsq : ‖ζ ^ 2‖ = 1 / 16 := by rw [norm_pow, hζ]; norm_num
        linarith [neg_abs_le (ζ ^ 2).re, Complex.abs_re_le_norm (ζ ^ 2), hsq]
      have hre : q.re = 1 + 2 * ζ.re + (ζ ^ 2).re := by
        rw [hq_exp]; simp
      linarith
    have hq_nsq : Complex.normSq q ≤ 625 / 256 := by
      have h1 : ‖1 + ζ‖ ≤ 5 / 4 := by
        calc ‖1 + ζ‖ ≤ ‖(1 : ℂ)‖ + ‖ζ‖ := norm_add_le _ _
          _ = 5 / 4 := by rw [norm_one, hζ]; norm_num
      have h2 : ‖q‖ ≤ 25 / 16 := by
        calc ‖q‖ = ‖1 + ζ‖ ^ 2 := norm_pow _ 2
          _ ≤ (5 / 4) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
          _ = 25 / 16 := by norm_num
      rw [Complex.normSq_eq_norm_sq]
      calc ‖q‖ ^ 2 ≤ (25 / 16) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h2 2
        _ = 625 / 256 := by norm_num
    have hq_pos : 0 < Complex.normSq q := by
      have hne : q ≠ 0 := by intro h; rw [h, zero_re] at hq_re; linarith
      exact Complex.normSq_pos.mpr hne
    have hqinv_re : 1 / 6 ≤ q⁻¹.re := by
      rw [Complex.inv_re]
      calc (1 : ℝ) / 6 ≤ (7 / 16) / (625 / 256) := by norm_num
        _ ≤ q.re / Complex.normSq q :=
          div_le_div₀ (by positivity) hq_re hq_pos hq_nsq
    rw [gC, Complex.norm_exp]
    refine Real.exp_le_exp.mpr ?_
    have hexp_re : (-(z ^ 2)⁻¹).re = -(s ^ 2)⁻¹ * q⁻¹.re := by
      have hze : -(z ^ 2)⁻¹ = (((-(s ^ 2)⁻¹ : ℝ) : ℂ)) * q⁻¹ := by
        rw [hz_eq, mul_pow, mul_inv]; push_cast; ring
      rw [hze, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]
    rw [hexp_re]
    have hsi : 0 ≤ (s ^ 2)⁻¹ := by positivity
    have : (s ^ 2)⁻¹ * (1 / 6) ≤ (s ^ 2)⁻¹ * q⁻¹.re := mul_le_mul_of_nonneg_left hqinv_re hsi
    have heq : -(6 * s ^ 2)⁻¹ = -((s ^ 2)⁻¹ * (1 / 6)) := by ring
    linarith
  have hc := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le k hR hdiff hsph
  refine hc.trans_eq ?_
  have hsne : s ≠ 0 := hs.ne'
  rw [div_pow, div_pow]; field_simp

lemma inv_pow_mul_exp_le (m : ℕ) {s : ℝ} (hs : 0 < s) :
    (s⁻¹) ^ m * Real.exp (-(6 * s ^ 2)⁻¹) ≤ 2 ^ m * Real.sqrt (m.factorial : ℝ) := by
  set y : ℝ := (6 * s ^ 2)⁻¹
  have hy : 0 < y := by positivity
  have hsq : ((s⁻¹) ^ m * Real.exp (-y)) ^ 2 ≤ (2 ^ m * Real.sqrt (m.factorial : ℝ)) ^ 2 := by
    have hs2 : (s⁻¹) ^ 2 = 6 * y := by simp only [y]; field_simp
    have hlhs : ((s⁻¹) ^ m * Real.exp (-y)) ^ 2 = 3 ^ m * ((2 * y) ^ m * Real.exp (-(2 * y))) := by
      rw [mul_pow, ← pow_mul, mul_comm m 2, pow_mul, hs2, ← Real.exp_nat_mul]
      have h6 : (6 * y) ^ m = 3 ^ m * (2 * y) ^ m := by
        rw [show (6 * y : ℝ) = 3 * (2 * y) by ring, mul_pow]
      have he : ((2 : ℕ) : ℝ) * -y = -(2 * y) := by push_cast; ring
      rw [h6, he, mul_assoc]
    have hfac : (2 * y) ^ m * Real.exp (-(2 * y)) ≤ (m.factorial : ℝ) := by
      have h1 := Real.pow_div_factorial_le_exp (2 * y) (by positivity) m
      have hfp : (0 : ℝ) < m.factorial := Nat.cast_pos.mpr (Nat.factorial_pos m)
      rw [div_le_iff₀ hfp] at h1
      calc (2 * y) ^ m * Real.exp (-(2 * y))
          ≤ (Real.exp (2 * y) * (m.factorial : ℝ)) * Real.exp (-(2 * y)) :=
            mul_le_mul_of_nonneg_right h1 (Real.exp_nonneg _)
        _ = (m.factorial : ℝ) * (Real.exp (2 * y) * Real.exp (-(2 * y))) := by ring
        _ = (m.factorial : ℝ) := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    have h34 : (3 : ℝ) ^ m ≤ (2 ^ m) ^ 2 := by
      rw [← pow_mul, mul_comm m 2, pow_mul]
      exact pow_le_pow_left₀ (by norm_num) (by norm_num) m
    rw [hlhs, mul_pow (2 ^ m), Real.sq_sqrt (Nat.cast_nonneg m.factorial)]
    exact mul_le_mul h34 hfac (by positivity) (by positivity)
  exact le_of_sq_le_sq hsq (by positivity)

/-- `k`-th derivative of the Gevrey-`3/2` cutoff `g(s) = exp(-1/s²)` (`s > 0`), `0` (`s ≤ 0`). -/
def gD (k : ℕ) (s : ℝ) : ℝ :=
  if 0 < s then (iteratedDeriv k gC (s : ℂ)).re else 0

/-- Global Gevrey-`3/2` magnitude constant `B k = 8^k * k! * √(k!)`. -/
def gevB (k : ℕ) : ℝ := 8 ^ k * (k.factorial : ℝ) * Real.sqrt (k.factorial : ℝ)

lemma gevB_nonneg (k : ℕ) : 0 ≤ gevB k := by unfold gevB; positivity

lemma abs_gD_le (k : ℕ) (s : ℝ) : |gD k s| ≤ gevB k := by
  unfold gD gevB
  split_ifs with hs
  · calc |(iteratedDeriv k gC (s : ℂ)).re|
        ≤ ‖iteratedDeriv k gC (s : ℂ)‖ := Complex.abs_re_le_norm _
      _ ≤ (k.factorial : ℝ) * (4 / s) ^ k * Real.exp (-(6 * s ^ 2)⁻¹) :=
          norm_iteratedDeriv_gC_le k hs
      _ = (k.factorial : ℝ) * 4 ^ k * ((s⁻¹) ^ k * Real.exp (-(6 * s ^ 2)⁻¹)) := by
          rw [div_eq_mul_inv, mul_pow]; ring
      _ ≤ (k.factorial : ℝ) * 4 ^ k * (2 ^ k * Real.sqrt (k.factorial : ℝ)) :=
          mul_le_mul_of_nonneg_left (inv_pow_mul_exp_le k hs) (by positivity)
      _ = 8 ^ k * (k.factorial : ℝ) * Real.sqrt (k.factorial : ℝ) := by
          have : (4 : ℝ) ^ k * 2 ^ k = 8 ^ k := by rw [← mul_pow]; norm_num
          calc (k.factorial : ℝ) * 4 ^ k * (2 ^ k * Real.sqrt (k.factorial : ℝ))
              = (4 ^ k * 2 ^ k) * (k.factorial : ℝ) * Real.sqrt (k.factorial : ℝ) := by ring
            _ = _ := by rw [this]
  · rw [abs_zero]; positivity

lemma hasDerivAt_gD (k : ℕ) (s : ℝ) : HasDerivAt (gD k) (gD (k + 1) s) s := by
  rcases lt_trichotomy s 0 with hs | rfl | hs
  · have h0 : gD (k + 1) s = 0 := by simp [gD, not_lt.mpr hs.le]
    rw [h0]
    refine (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hs] with r (hr : r < 0)
    simp [gD, not_lt.mpr hr.le]
  · have h0 : gD (k + 1) 0 = 0 := by simp [gD]
    rw [h0, hasDerivAt_iff_tendsto_slope_zero]
    set C : ℝ := 8 ^ (k + 2) * (k.factorial : ℝ) * Real.sqrt ((k + 2).factorial : ℝ)
    have hbd : ∀ t : ℝ, |gD k t| ≤ t ^ 2 * C := by
      intro t; unfold gD
      split_ifs with ht
      · calc |(iteratedDeriv k gC (t : ℂ)).re|
            ≤ (k.factorial : ℝ) * (4 / t) ^ k * Real.exp (-(6 * t ^ 2)⁻¹) :=
              (Complex.abs_re_le_norm _).trans (norm_iteratedDeriv_gC_le k ht)
          _ = t ^ 2 * (k.factorial : ℝ) * 4 ^ k *
                ((t⁻¹) ^ (k + 2) * Real.exp (-(6 * t ^ 2)⁻¹)) := by
              rw [div_eq_mul_inv, mul_pow, pow_add]; field_simp
          _ ≤ t ^ 2 * (k.factorial : ℝ) * 4 ^ k *
                (2 ^ (k + 2) * Real.sqrt ((k + 2).factorial : ℝ)) :=
              mul_le_mul_of_nonneg_left (inv_pow_mul_exp_le (k + 2) ht) (by positivity)
          _ ≤ t ^ 2 * C := by
              have hle : (4 : ℝ) ^ k * 2 ^ (k + 2) ≤ 8 ^ (k + 2) := by
                calc (4 : ℝ) ^ k * 2 ^ (k + 2) ≤ 4 ^ (k + 2) * 2 ^ (k + 2) :=
                      mul_le_mul_of_nonneg_right
                        (pow_le_pow_right₀ (by norm_num) (by omega)) (by positivity)
                  _ = 8 ^ (k + 2) := by rw [← mul_pow]; norm_num
              simp only [C]
              have hfac : 0 ≤ t ^ 2 * (k.factorial : ℝ) * Real.sqrt ((k + 2).factorial : ℝ) := by
                positivity
              nlinarith
      · rw [abs_zero]; positivity
    have htend : Tendsto (fun t : ℝ => C * |t|) (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds 0) := by
      have h0 : Tendsto (fun t : ℝ => C * |t|) (nhds 0) (nhds (C * |0|)) :=
        (continuous_const.mul continuous_abs).tendsto 0
      simpa using h0.mono_left nhdsWithin_le_nhds
    refine squeeze_zero_norm' ?_ htend
    filter_upwards [self_mem_nhdsWithin] with t (ht : t ≠ 0)
    have hg0 : gD k 0 = 0 := by simp [gD]
    rw [zero_add, hg0, sub_zero, smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_inv]
    calc |t|⁻¹ * |gD k t| ≤ |t|⁻¹ * (t ^ 2 * C) :=
          mul_le_mul_of_nonneg_left (hbd t) (by positivity)
      _ = C * |t| := by
          have hat : 0 < |t| := abs_pos.mpr ht
          have hsq : t ^ 2 = |t| ^ 2 := (sq_abs t).symm
          rw [hsq]; field_simp
  · have hda : DifferentiableAt ℂ (iteratedDeriv k gC) (s : ℂ) :=
      (gC_iteratedDeriv_diffOn k).differentiableAt
        ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by simpa using hs))
    have hc : HasDerivAt (fun r : ℝ => iteratedDeriv k gC (r : ℂ))
        (iteratedDeriv (k + 1) gC (s : ℂ)) s :=
      (HasDerivAt.comp s hda.hasDerivAt (hasDerivAt_id s).ofReal_comp).congr_deriv
        (by rw [Complex.ofReal_one, mul_one, ← iteratedDeriv_succ])
    have hre : HasDerivAt (fun r : ℝ => (iteratedDeriv k gC (r : ℂ)).re)
        (iteratedDeriv (k + 1) gC (s : ℂ)).re s :=
      (Complex.reCLM.hasFDerivAt.comp_hasDerivAt s hc)
    rw [gD, if_pos hs]
    refine hre.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hs] with r (hr : 0 < r)
    simp [gD, hr]

lemma contDiff_nat_gD (m k : ℕ) : ContDiff ℝ m (gD k) := by
  induction m generalizing k with
  | zero =>
    exact contDiff_zero.mpr (continuous_iff_continuousAt.mpr fun s => (hasDerivAt_gD k s).continuousAt)
  | succ m ih =>
    rw [show (((m + 1 : ℕ) : WithTop ℕ∞)) = (m : ℕ) + 1 from rfl, contDiff_succ_iff_deriv]
    refine ⟨fun s => (hasDerivAt_gD k s).differentiableAt, by simp, ?_⟩
    rw [show deriv (gD k) = gD (k + 1) from funext fun s => (hasDerivAt_gD k s).deriv]
    exact ih (k + 1)

lemma continuous_gD (k : ℕ) : Continuous (gD k) := (contDiff_nat_gD 0 k).continuous

lemma gD_eq_zero_of_nonpos (k : ℕ) {s : ℝ} (hs : s ≤ 0) : gD k s = 0 := by
  simp [gD, not_lt.mpr hs]

lemma gD_zero_pos {s : ℝ} (hs : 0 < s) : 0 < gD 0 s := by
  have hre : (gC (s : ℂ)).re = Real.exp (-(s ^ 2)⁻¹) := by
    have : gC (s : ℂ) = ((Real.exp (-(s ^ 2)⁻¹) : ℝ) : ℂ) := by
      simp [gC, Complex.ofReal_exp]
    rw [this, ofReal_re]
  simp only [gD, if_pos hs, iteratedDeriv_zero, hre]
  exact Real.exp_pos _

/-! ### Part 2: Entire-in-`y` Gevrey heat solution `U(y, s) = ∑_{k ≥ 0} g^{(k)}(s) y^{2k} / (2k)!` -/

/-- Dominant series coefficients on `|y| ≤ 2` with derivative shift `r`. -/
def majCoeff (r k : ℕ) : ℝ :=
  gevB (k + r) / ((2 * k).factorial : ℝ) * (2 : ℝ) ^ (2 * k)

lemma summable_majCoeff (r : ℕ) : Summable (majCoeff r) := by
  have hpos : ∀ k : ℕ, 0 < majCoeff r k := by
    intro k; unfold majCoeff gevB; positivity
  refine summable_of_ratio_norm_eventually_le (r := (1 / 2 : ℝ)) (by norm_num) ?_
  set K : ℕ := r + 1 + 20000
  filter_upwards [Filter.eventually_ge_atTop K] with k hk
  rw [Real.norm_of_nonneg (hpos (k + 1)).le, Real.norm_of_nonneg (hpos k).le]
  have hrat : majCoeff r (k + 1) =
      (32 * ((k + r + 1 : ℕ) : ℝ) * Real.sqrt ((k + r + 1 : ℕ) : ℝ) /
        (((2 * k + 1 : ℕ) : ℝ) * ((2 * k + 2 : ℕ) : ℝ))) * majCoeff r k := by
    simp only [majCoeff, gevB]
    have he1 : k + 1 + r = (k + r) + 1 := by omega
    have he2 : 2 * (k + 1) = 2 * k + 2 := by omega
    rw [he1, he2, pow_succ 8, Nat.factorial_succ (k + r), Nat.cast_mul,
      Real.sqrt_mul (Nat.cast_nonneg _), Nat.factorial_succ (2 * k + 1),
      Nat.factorial_succ (2 * k), pow_add (2 : ℝ) (2 * k) 2]
    push_cast
    have hf1 : ((2 * k).factorial : ℝ) ≠ 0 := by positivity
    have hf2 : ((2 * k : ℝ) + 1) ≠ 0 := by positivity
    have hf3 : ((2 * k : ℝ) + 1 + 1) ≠ 0 := by positivity
    field_simp; ring
  rw [hrat]
  refine mul_le_mul_of_nonneg_right ?_ (hpos k).le
  have hden_pos : (0 : ℝ) < ((2 * k + 1 : ℕ) : ℝ) * ((2 * k + 2 : ℕ) : ℝ) := by positivity
  rw [div_le_iff₀ hden_pos]
  have hkr : ((k + r + 1 : ℕ) : ℝ) ≤ 2 * ((k + 1 : ℕ) : ℝ) := by
    have : k + r + 1 ≤ 2 * (k + 1) := by omega
    exact_mod_cast this
  have hsq : Real.sqrt ((k + r + 1 : ℕ) : ℝ) ≤ ((k + 1 : ℕ) : ℝ) / 64 := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    have hkbig : (10000 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by
      have : 10000 ≤ k + 1 := by omega
      exact_mod_cast this
    nlinarith
  have hnum : 32 * ((k + r + 1 : ℕ) : ℝ) * Real.sqrt ((k + r + 1 : ℕ) : ℝ) ≤
      ((k + 1 : ℕ) : ℝ) ^ 2 := by
    calc 32 * ((k + r + 1 : ℕ) : ℝ) * Real.sqrt ((k + r + 1 : ℕ) : ℝ)
        ≤ 32 * (2 * ((k + 1 : ℕ) : ℝ)) * (((k + 1 : ℕ) : ℝ) / 64) := by
          have h1 : 32 * ((k + r + 1 : ℕ) : ℝ) ≤ 32 * (2 * ((k + 1 : ℕ) : ℝ)) := by linarith
          exact mul_le_mul h1 hsq (Real.sqrt_nonneg _) (by positivity)
      _ = ((k + 1 : ℕ) : ℝ) ^ 2 := by ring
  have hden : ((k + 1 : ℕ) : ℝ) ^ 2 ≤
      1 / 2 * (((2 * k + 1 : ℕ) : ℝ) * ((2 * k + 2 : ℕ) : ℝ)) := by
    push_cast; nlinarith
  exact hnum.trans hden

/-- General shifted series `S r (y, s) = ∑_{k ≥ 0} g^{(k+r)}(s) / (2k)! * y^{2k}`. -/
def heatEven (r : ℕ) (y s : ℝ) : ℝ :=
  ∑' k : ℕ, gD (k + r) s / ((2 * k).factorial : ℝ) * y ^ (2 * k)

/-- Odd spatial-derivative series `S_odd r (y, s) = ∑_{k ≥ 0} g^{(k+r+1)}(s) / (2k+1)! * y^{2k+1}`. -/
def heatOdd (r : ℕ) (y s : ℝ) : ℝ :=
  ∑' k : ℕ, gD (k + r + 1) s / ((2 * k + 1).factorial : ℝ) * y ^ (2 * k + 1)

lemma term_even_le (r k : ℕ) {y : ℝ} (hy : |y| ≤ 2) (s : ℝ) :
    ‖gD (k + r) s / ((2 * k).factorial : ℝ) * y ^ (2 * k)‖ ≤ majCoeff r k := by
  rw [Real.norm_eq_abs, abs_mul, abs_div, abs_pow,
    abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (2 * k).factorial), majCoeff]
  exact mul_le_mul (div_le_div_of_nonneg_right (abs_gD_le (k + r) s) (Nat.cast_nonneg _))
    (pow_le_pow_left₀ (abs_nonneg y) hy (2 * k)) (by positivity)
    (div_nonneg (gevB_nonneg _) (Nat.cast_nonneg _))

lemma term_odd_le (r k : ℕ) {y : ℝ} (hy : |y| ≤ 2) (s : ℝ) :
    ‖gD (k + r + 1) s / ((2 * k + 1).factorial : ℝ) * y ^ (2 * k + 1)‖ ≤ 2 * majCoeff (r + 1) k := by
  rw [Real.norm_eq_abs, abs_mul, abs_div, abs_pow,
    abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (2 * k + 1).factorial), majCoeff]
  have hfac : ((2 * k).factorial : ℝ) ≤ ((2 * k + 1).factorial : ℝ) := by
    exact_mod_cast Nat.factorial_le (Nat.le_succ (2 * k))
  have hd : |gD (k + r + 1) s| / ((2 * k + 1).factorial : ℝ) ≤
      gevB (k + (r + 1)) / ((2 * k).factorial : ℝ) := by
    have he : k + r + 1 = k + (r + 1) := by omega
    rw [← he]
    exact div_le_div₀ (gevB_nonneg _) (abs_gD_le _ s)
      (Nat.cast_pos.mpr (Nat.factorial_pos _)) hfac
  have hp : |y| ^ (2 * k + 1) ≤ 2 * (2 : ℝ) ^ (2 * k) := by
    rw [pow_succ, mul_comm _ |y|]
    exact mul_le_mul hy (pow_le_pow_left₀ (abs_nonneg y) hy (2 * k)) (by positivity) (by norm_num)
  calc |gD (k + r + 1) s| / ((2 * k + 1).factorial : ℝ) * |y| ^ (2 * k + 1)
      ≤ (gevB (k + (r + 1)) / ((2 * k).factorial : ℝ)) * (2 * (2 : ℝ) ^ (2 * k)) :=
        mul_le_mul hd hp (by positivity) (div_nonneg (gevB_nonneg _) (Nat.cast_nonneg _))
    _ = 2 * (gevB (k + (r + 1)) / ((2 * k).factorial : ℝ) * (2 : ℝ) ^ (2 * k)) := by ring

lemma summable_even (r : ℕ) {y : ℝ} (hy : |y| ≤ 2) (s : ℝ) :
    Summable (fun k : ℕ => gD (k + r) s / ((2 * k).factorial : ℝ) * y ^ (2 * k)) :=
  Summable.of_norm_bounded (summable_majCoeff r) fun k => term_even_le r k hy s

lemma summable_odd (r : ℕ) {y : ℝ} (hy : |y| ≤ 2) (s : ℝ) :
    Summable (fun k : ℕ => gD (k + r + 1) s / ((2 * k + 1).factorial : ℝ) * y ^ (2 * k + 1)) :=
  Summable.of_norm_bounded ((summable_majCoeff (r + 1)).mul_left 2) fun k => term_odd_le r k hy s

lemma continuousOn_heatEven (r : ℕ) :
    ContinuousOn (fun q : ℝ × ℝ => heatEven r q.1 q.2) (Icc (-2) 2 ×ˢ univ) :=
  continuousOn_tsum
    (fun k => ((((continuous_gD (k + r)).comp continuous_snd).div_const _).mul
      (continuous_fst.pow (2 * k))).continuousOn)
    (summable_majCoeff r)
    (fun k q hq => term_even_le r k (abs_le.mpr hq.1) q.2)

lemma continuousOn_heatOdd (r : ℕ) :
    ContinuousOn (fun q : ℝ × ℝ => heatOdd r q.1 q.2) (Icc (-2) 2 ×ˢ univ) :=
  continuousOn_tsum
    (fun k => ((((continuous_gD (k + r + 1)).comp continuous_snd).div_const _).mul
      (continuous_fst.pow (2 * k + 1))).continuousOn)
    ((summable_majCoeff (r + 1)).mul_left 2)
    (fun k q hq => term_odd_le r k (abs_le.mpr hq.1) q.2)

lemma hasDerivAt_heatEven_time (r : ℕ) {y : ℝ} (hy : |y| ≤ 2) (s : ℝ) :
    HasDerivAt (fun τ => heatEven r y τ) (heatEven (r + 1) y s) s := by
  have hd : ∀ k τ, HasDerivAt (fun τ => gD (k + r) τ / ((2 * k).factorial : ℝ) * y ^ (2 * k))
      (gD (k + (r + 1)) τ / ((2 * k).factorial : ℝ) * y ^ (2 * k)) τ := fun k τ => by
    have he : k + r + 1 = k + (r + 1) := by omega
    simpa [he] using ((hasDerivAt_gD (k + r) τ).div_const ((2 * k).factorial : ℝ)).mul_const
      (y ^ (2 * k))
  exact hasDerivAt_tsum (summable_majCoeff (r + 1)) hd
    (fun k τ => term_even_le (r + 1) k hy τ) (summable_even r hy 0) s

lemma hasDerivAt_heatEven_space (r : ℕ) {y : ℝ} (hy : y ∈ Ioo (-2 : ℝ) 2) (s : ℝ) :
    HasDerivAt (fun z => heatEven r z s) (heatOdd r y s) y := by
  set dterm : ℕ → ℝ → ℝ := fun k z =>
    gD (k + r) s / ((2 * k).factorial : ℝ) * (((2 * k : ℕ) : ℝ) * z ^ (2 * k - 1))
  have hshift : ∀ z : ℝ, ∀ k : ℕ,
      dterm (k + 1) z = gD (k + r + 1) s / ((2 * k + 1).factorial : ℝ) * z ^ (2 * k + 1) := by
    intro z k
    simp only [dterm]
    have he1 : k + 1 + r = k + r + 1 := by omega
    have he2 : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
    have he3 : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
    rw [he1, he3, he2, Nat.factorial_succ (2 * k + 1), Nat.cast_mul]
    have h1 : (((2 * k + 1) + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have h2 : ((2 * k + 1).factorial : ℝ) ≠ 0 := by positivity
    field_simp
  have hd0 : ∀ z : ℝ, dterm 0 z = 0 := fun z => by simp [dterm]
  set u : ℕ → ℝ := fun k => match k with | 0 => 0 | m + 1 => 2 * majCoeff (r + 1) m
  have hu : Summable u := by
    rw [← summable_nat_add_iff 1]
    exact (summable_majCoeff (r + 1)).mul_left 2
  have hd : ∀ k z, z ∈ Ioo (-2 : ℝ) 2 →
      HasDerivAt (fun z => gD (k + r) s / ((2 * k).factorial : ℝ) * z ^ (2 * k)) (dterm k z) z := by
    intro k z _
    rcases k with _ | m
    · simpa [dterm] using hasDerivAt_const z (gD r s)
    · simpa [dterm] using ((hasDerivAt_pow (2 * (m + 1)) z).const_mul
        (gD (m + 1 + r) s / ((2 * (m + 1)).factorial : ℝ)))
  have hbd : ∀ k z, z ∈ Ioo (-2 : ℝ) 2 → ‖dterm k z‖ ≤ u k := by
    intro k z hz
    rcases k with _ | m
    · simp [hd0, u]
    · rw [hshift z m]; exact term_odd_le r m (abs_le.mpr ⟨hz.1.le, hz.2.le⟩) s
  have hmain := hasDerivAt_tsum_of_isPreconnected hu isOpen_Ioo isPreconnected_Ioo hd hbd
    (show (0 : ℝ) ∈ Ioo (-2) 2 by norm_num) (summable_even r (by norm_num) s) hy
  have hsum_eq : ∑' k : ℕ, dterm k y = heatOdd r y s := by
    have hs1 : Summable (fun m : ℕ => dterm (m + 1) y) :=
      (summable_odd r (abs_le.mpr ⟨hy.1.le, hy.2.le⟩) s).congr fun m => (hshift y m).symm
    have hs0 : Summable (fun k : ℕ => dterm k y) := (summable_nat_add_iff 1).mp hs1
    rw [hs0.tsum_eq_zero_add, hd0, zero_add, heatOdd]
    exact tsum_congr (hshift y)
  rwa [hsum_eq] at hmain

lemma hasDerivAt_heatOdd_space (r : ℕ) {y : ℝ} (hy : y ∈ Ioo (-2 : ℝ) 2) (s : ℝ) :
    HasDerivAt (fun z => heatOdd r z s) (heatEven (r + 1) y s) y := by
  have hd : ∀ k z, z ∈ Ioo (-2 : ℝ) 2 →
      HasDerivAt (fun z => gD (k + r + 1) s / ((2 * k + 1).factorial : ℝ) * z ^ (2 * k + 1))
        (gD (k + (r + 1)) s / ((2 * k).factorial : ℝ) * z ^ (2 * k)) z := by
    intro k z _
    have h1 := (hasDerivAt_pow (2 * k + 1) z).const_mul
      (gD (k + r + 1) s / ((2 * k + 1).factorial : ℝ))
    refine h1.congr_deriv ?_
    have he : k + r + 1 = k + (r + 1) := by omega
    rw [he, Nat.add_sub_cancel, Nat.factorial_succ (2 * k), Nat.cast_mul]
    have hn1 : ((2 * k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hn2 : ((2 * k).factorial : ℝ) ≠ 0 := by positivity
    field_simp
  exact hasDerivAt_tsum_of_isPreconnected (summable_majCoeff (r + 1)) isOpen_Ioo isPreconnected_Ioo
    hd (fun k z hz => term_even_le (r + 1) k (abs_le.mpr ⟨hz.1.le, hz.2.le⟩) s)
    (show (0 : ℝ) ∈ Ioo (-2) 2 by norm_num) (summable_odd r (by norm_num) s) hy

lemma hasFDerivAt_heatEven (r : ℕ) {q : ℝ × ℝ} (hq : q ∈ Ioo (-2 : ℝ) 2 ×ˢ univ) :
    HasFDerivAt (fun p : ℝ × ℝ => heatEven r p.1 p.2)
      (heatOdd r q.1 q.2 • ContinuousLinearMap.fst ℝ ℝ ℝ +
        heatEven (r + 1) q.1 q.2 • ContinuousLinearMap.snd ℝ ℝ ℝ) q := by
  -- Immediate from termwise HasFDerivAt on the convex open strip (-2, 2) × ℝ
  set dL : ℕ → ℝ × ℝ → (ℝ × ℝ →L[ℝ] ℝ) := fun k p =>
    (gD (k + r) p.2 / ((2 * k).factorial : ℝ) * (((2 * k : ℕ) : ℝ) * p.1 ^ (2 * k - 1))) •
      ContinuousLinearMap.fst ℝ ℝ ℝ +
    (gD (k + (r + 1)) p.2 / ((2 * k).factorial : ℝ) * p.1 ^ (2 * k)) •
      ContinuousLinearMap.snd ℝ ℝ ℝ
  set u : ℕ → ℝ := fun k =>
    (match k with | 0 => 0 | m + 1 => 2 * majCoeff (r + 1) m) + majCoeff (r + 1) k
  have hu1 : Summable (fun k : ℕ => match k with | 0 => (0 : ℝ) | m + 1 => 2 * majCoeff (r + 1) m) := by
    rw [← summable_nat_add_iff 1]; exact (summable_majCoeff (r + 1)).mul_left 2
  have hu : Summable u := hu1.add (summable_majCoeff (r + 1))
  have hshift : ∀ p : ℝ × ℝ, ∀ m : ℕ,
      gD (m + 1 + r) p.2 / ((2 * (m + 1)).factorial : ℝ) *
        (((2 * (m + 1) : ℕ) : ℝ) * p.1 ^ (2 * (m + 1) - 1)) =
      gD (m + r + 1) p.2 / ((2 * m + 1).factorial : ℝ) * p.1 ^ (2 * m + 1) := by
    intro p m
    have he1 : m + 1 + r = m + r + 1 := by omega
    have he2 : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
    have he3 : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
    rw [he1, he3, he2, Nat.factorial_succ (2 * m + 1), Nat.cast_mul]
    have h1 : (((2 * m + 1) + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have h2 : ((2 * m + 1).factorial : ℝ) ≠ 0 := by positivity
    field_simp
  have hdf : ∀ k (p : ℝ × ℝ), p ∈ Ioo (-2 : ℝ) 2 ×ˢ univ →
      HasFDerivAt (fun p : ℝ × ℝ => gD (k + r) p.2 / ((2 * k).factorial : ℝ) * p.1 ^ (2 * k))
        (dL k p) p := by
    intro k p _
    have hB : HasFDerivAt (fun p : ℝ × ℝ => gD (k + r) p.2 / ((2 * k).factorial : ℝ))
        ((gD (k + (r + 1)) p.2 / ((2 * k).factorial : ℝ)) • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
      have he : k + r + 1 = k + (r + 1) := by omega
      exact (((hasDerivAt_gD (k + r) p.2).div_const
        ((2 * k).factorial : ℝ)).hasFDerivAt.comp p
        (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt).congr_fderiv
        (by apply ContinuousLinearMap.ext; intro v; simp [he, mul_comm])
    have hA : HasFDerivAt (fun p : ℝ × ℝ => p.1 ^ (2 * k))
        ((((2 * k : ℕ) : ℝ) * p.1 ^ (2 * k - 1)) • ContinuousLinearMap.fst ℝ ℝ ℝ) p := by
      rcases k with _ | m
      · simpa using hasFDerivAt_const (1 : ℝ) p
      · exact ((hasDerivAt_pow (2 * (m + 1)) p.1).hasFDerivAt.comp p
          (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt).congr_fderiv
          (by apply ContinuousLinearMap.ext; intro v; simp [mul_comm])
    exact (hB.mul hA).congr_fderiv (by apply ContinuousLinearMap.ext; intro v; simp [dL]; ring)
  have hbd : ∀ k (p : ℝ × ℝ), p ∈ Ioo (-2 : ℝ) 2 ×ˢ univ → ‖dL k p‖ ≤ u k := by
    intro k p hp
    have hpy : |p.1| ≤ 2 := abs_le.mpr ⟨hp.1.1.le, hp.1.2.le⟩
    have hf1 : ‖ContinuousLinearMap.fst ℝ ℝ ℝ‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w => by simpa using norm_fst_le w
    have hf2 : ‖ContinuousLinearMap.snd ℝ ℝ ℝ‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w => by simpa using norm_snd_le w
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul]
      rcases k with _ | m
      · simp
      · rw [hshift p m]
        exact (mul_le_of_le_one_right (norm_nonneg _) hf1).trans (term_odd_le r m hpy p.2)
    · rw [norm_smul]
      exact (mul_le_of_le_one_right (norm_nonneg _) hf2).trans (term_even_le (r + 1) k hpy p.2)
  have hopen : IsOpen (Ioo (-2 : ℝ) 2 ×ˢ (univ : Set ℝ)) := isOpen_Ioo.prod isOpen_univ
  have hconn : IsPreconnected (Ioo (-2 : ℝ) 2 ×ˢ (univ : Set ℝ)) :=
    isPreconnected_Ioo.prod isPreconnected_univ
  have hmain := hasFDerivAt_tsum_of_isPreconnected hu hopen hconn hdf hbd
    (show ((0, 0) : ℝ × ℝ) ∈ Ioo (-2) 2 ×ˢ univ by norm_num)
    (summable_even r (by norm_num) 0) hq
  refine hmain.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
  have hqy : |q.1| ≤ 2 := abs_le.mpr ⟨hq.1.1.le, hq.1.2.le⟩
  have hsum : Summable (fun k => dL k q) := Summable.of_norm_bounded hu fun k => hbd k q hq
  have happ : (∑' k : ℕ, dL k q) v = ∑' k : ℕ, dL k q v :=
    ((hsum.hasSum.mapL (ContinuousLinearMap.apply ℝ ℝ v)).tsum_eq).symm
  rw [happ]
  simp only [dL, add_apply, smul_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul]
  have hs2 : Summable (fun k => gD (k + (r + 1)) q.2 / ((2 * k).factorial : ℝ) * q.1 ^ (2 * k) * v.2) :=
    (summable_even (r + 1) hqy q.2).mul_right v.2
  have hs1_sh : Summable (fun m : ℕ =>
      gD (m + 1 + r) q.2 / ((2 * (m + 1)).factorial : ℝ) *
        (((2 * (m + 1) : ℕ) : ℝ) * q.1 ^ (2 * (m + 1) - 1)) * v.1) :=
    ((summable_odd r hqy q.2).mul_right v.1).congr fun m => by rw [hshift q m]
  have hs1 : Summable (fun k : ℕ =>
      gD (k + r) q.2 / ((2 * k).factorial : ℝ) * (((2 * k : ℕ) : ℝ) * q.1 ^ (2 * k - 1)) * v.1) :=
    (summable_nat_add_iff 1).mp hs1_sh
  have hs10 : Summable (fun k : ℕ =>
      gD (k + r) q.2 / ((2 * k).factorial : ℝ) * (((2 * k : ℕ) : ℝ) * q.1 ^ (2 * k - 1))) :=
    (summable_nat_add_iff 1).mp ((summable_odd r hqy q.2).congr fun m => (hshift q m).symm)
  rw [hs1.tsum_add hs2, tsum_mul_right, tsum_mul_right, hs10.tsum_eq_zero_add]
  simp only [Nat.cast_zero, zero_mul, mul_zero, zero_add]
  rw [show (∑' m : ℕ, gD (m + 1 + r) q.2 / ((2 * (m + 1)).factorial : ℝ) *
      (((2 * (m + 1) : ℕ) : ℝ) * q.1 ^ (2 * (m + 1) - 1))) = heatOdd r q.1 q.2 from
    tsum_congr fun m => hshift q m]
  rfl

lemma hasFDerivAt_heatOdd (r : ℕ) {q : ℝ × ℝ} (hq : q ∈ Ioo (-2 : ℝ) 2 ×ˢ univ) :
    HasFDerivAt (fun p : ℝ × ℝ => heatOdd r p.1 p.2)
      (heatEven (r + 1) q.1 q.2 • ContinuousLinearMap.fst ℝ ℝ ℝ +
        heatOdd (r + 1) q.1 q.2 • ContinuousLinearMap.snd ℝ ℝ ℝ) q := by
  set dL : ℕ → ℝ × ℝ → (ℝ × ℝ →L[ℝ] ℝ) := fun k p =>
    (gD (k + (r + 1)) p.2 / ((2 * k).factorial : ℝ) * p.1 ^ (2 * k)) •
      ContinuousLinearMap.fst ℝ ℝ ℝ +
    (gD (k + (r + 1) + 1) p.2 / ((2 * k + 1).factorial : ℝ) * p.1 ^ (2 * k + 1)) •
      ContinuousLinearMap.snd ℝ ℝ ℝ
  set u : ℕ → ℝ := fun k => majCoeff (r + 1) k + 2 * majCoeff (r + 2) k
  have hu : Summable u := (summable_majCoeff (r + 1)).add ((summable_majCoeff (r + 2)).mul_left 2)
  have hdf : ∀ k (p : ℝ × ℝ), p ∈ Ioo (-2 : ℝ) 2 ×ˢ univ →
      HasFDerivAt (fun p : ℝ × ℝ =>
        gD (k + r + 1) p.2 / ((2 * k + 1).factorial : ℝ) * p.1 ^ (2 * k + 1)) (dL k p) p := by
    intro k p _
    have hB : HasFDerivAt (fun p : ℝ × ℝ => gD (k + r + 1) p.2 / ((2 * k + 1).factorial : ℝ))
        ((gD (k + (r + 1) + 1) p.2 / ((2 * k + 1).factorial : ℝ)) •
          ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
      have he : k + r + 1 + 1 = k + (r + 1) + 1 := by omega
      exact (((hasDerivAt_gD (k + r + 1) p.2).div_const
        ((2 * k + 1).factorial : ℝ)).hasFDerivAt.comp p
        (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt).congr_fderiv
        (by apply ContinuousLinearMap.ext; intro v; simp [he, mul_comm])
    have hA : HasFDerivAt (fun p : ℝ × ℝ => p.1 ^ (2 * k + 1))
        ((((2 * k + 1 : ℕ) : ℝ) * p.1 ^ (2 * k)) • ContinuousLinearMap.fst ℝ ℝ ℝ) p :=
      ((hasDerivAt_pow (2 * k + 1) p.1).hasFDerivAt.comp p
        (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt).congr_fderiv
        (by apply ContinuousLinearMap.ext; intro v; simp [mul_comm])
    have hcancel : gD (k + r + 1) p.2 / ((2 * k + 1).factorial : ℝ) * ((2 * k + 1 : ℕ) : ℝ) =
        gD (k + (r + 1)) p.2 / ((2 * k).factorial : ℝ) := by
      have he : k + r + 1 = k + (r + 1) := by omega
      rw [he, Nat.factorial_succ (2 * k), Nat.cast_mul]
      have h1 : ((2 * k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have h2 : ((2 * k).factorial : ℝ) ≠ 0 := by positivity
      field_simp
    refine (hB.mul hA).congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
    simp only [dL, add_apply, smul_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', smul_eq_mul]
    linear_combination hcancel * (p.1 ^ (2 * k) * v.1)
  have hbd : ∀ k (p : ℝ × ℝ), p ∈ Ioo (-2 : ℝ) 2 ×ˢ univ → ‖dL k p‖ ≤ u k := by
    intro k p hp
    have hpy : |p.1| ≤ 2 := abs_le.mpr ⟨hp.1.1.le, hp.1.2.le⟩
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul]
      have hf1 : ‖ContinuousLinearMap.fst ℝ ℝ ℝ‖ ≤ 1 :=
        ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w => by simpa using norm_fst_le w
      exact (mul_le_of_le_one_right (norm_nonneg _) hf1).trans (term_even_le (r + 1) k hpy p.2)
    · rw [norm_smul]
      have hf2 : ‖ContinuousLinearMap.snd ℝ ℝ ℝ‖ ≤ 1 :=
        ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w => by simpa using norm_snd_le w
      exact (mul_le_of_le_one_right (norm_nonneg _) hf2).trans
        (term_odd_le (r + 1) k hpy p.2)
  have hmain := hasFDerivAt_tsum_of_isPreconnected hu (isOpen_Ioo.prod isOpen_univ)
    (isPreconnected_Ioo.prod isPreconnected_univ) hdf hbd
    (show ((0, 0) : ℝ × ℝ) ∈ Ioo (-2) 2 ×ˢ univ by norm_num)
    (summable_odd r (by norm_num) 0) hq
  refine hmain.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
  have hqy : |q.1| ≤ 2 := abs_le.mpr ⟨hq.1.1.le, hq.1.2.le⟩
  have hsum : Summable (fun k => dL k q) := Summable.of_norm_bounded hu fun k => hbd k q hq
  have happ : (∑' k : ℕ, dL k q) v = ∑' k : ℕ, dL k q v :=
    ((hsum.hasSum.mapL (ContinuousLinearMap.apply ℝ ℝ v)).tsum_eq).symm
  rw [happ]
  simp only [dL, add_apply, smul_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul]
  rw [((summable_even (r + 1) hqy q.2).mul_right v.1).tsum_add
      ((summable_odd (r + 1) hqy q.2).mul_right v.2),
    tsum_mul_right, tsum_mul_right]
  rfl

lemma contDiffOn_one_heatEven (r : ℕ) :
    ContDiffOn ℝ 1 (fun p : ℝ × ℝ => heatEven r p.1 p.2) (Ioo (-2 : ℝ) 2 ×ˢ univ) := by
  have hopen : IsOpen (Ioo (-2 : ℝ) 2 ×ˢ (univ : Set ℝ)) := isOpen_Ioo.prod isOpen_univ
  rw [show (1 : WithTop ℕ∞) = (0 : ℕ) + 1 by norm_num,
    contDiffOn_succ_iff_fderiv_of_isOpen hopen]
  have hsub : Ioo (-2 : ℝ) 2 ×ˢ (univ : Set ℝ) ⊆ Icc (-2) 2 ×ˢ univ :=
    Set.prod_mono Ioo_subset_Icc_self Subset.rfl
  refine ⟨fun q hq => (hasFDerivAt_heatEven r hq).differentiableAt.differentiableWithinAt,
    by simp, ?_⟩
  have hcont : ContinuousOn (fun q : ℝ × ℝ =>
      heatOdd r q.1 q.2 • ContinuousLinearMap.fst ℝ ℝ ℝ +
        heatEven (r + 1) q.1 q.2 • ContinuousLinearMap.snd ℝ ℝ ℝ) (Ioo (-2 : ℝ) 2 ×ˢ univ) :=
    (((continuousOn_heatOdd r).mono hsub).smul continuousOn_const).add
      (((continuousOn_heatEven (r + 1)).mono hsub).smul continuousOn_const)
  exact (contDiffOn_zero.mpr hcont).congr fun q hq => (hasFDerivAt_heatEven r hq).fderiv

lemma contDiffOn_one_heatOdd (r : ℕ) :
    ContDiffOn ℝ 1 (fun p : ℝ × ℝ => heatOdd r p.1 p.2) (Ioo (-2 : ℝ) 2 ×ˢ univ) := by
  have hopen : IsOpen (Ioo (-2 : ℝ) 2 ×ˢ (univ : Set ℝ)) := isOpen_Ioo.prod isOpen_univ
  rw [show (1 : WithTop ℕ∞) = (0 : ℕ) + 1 by norm_num,
    contDiffOn_succ_iff_fderiv_of_isOpen hopen]
  have hsub : Ioo (-2 : ℝ) 2 ×ˢ (univ : Set ℝ) ⊆ Icc (-2) 2 ×ˢ univ :=
    Set.prod_mono Ioo_subset_Icc_self Subset.rfl
  refine ⟨fun q hq => (hasFDerivAt_heatOdd r hq).differentiableAt.differentiableWithinAt,
    by simp, ?_⟩
  have hcont : ContinuousOn (fun q : ℝ × ℝ =>
      heatEven (r + 1) q.1 q.2 • ContinuousLinearMap.fst ℝ ℝ ℝ +
        heatOdd (r + 1) q.1 q.2 • ContinuousLinearMap.snd ℝ ℝ ℝ) (Ioo (-2 : ℝ) 2 ×ˢ univ) :=
    (((continuousOn_heatEven (r + 1)).mono hsub).smul continuousOn_const).add
      (((continuousOn_heatOdd (r + 1)).mono hsub).smul continuousOn_const)
  exact (contDiffOn_zero.mpr hcont).congr fun q hq => (hasFDerivAt_heatOdd r hq).fderiv

lemma contDiffOn_two_heatEven :
    ContDiffOn ℝ 2 (fun p : ℝ × ℝ => heatEven 0 p.1 p.2) (Ioo (-2 : ℝ) 2 ×ˢ univ) := by
  have hopen : IsOpen (Ioo (-2 : ℝ) 2 ×ˢ (univ : Set ℝ)) := isOpen_Ioo.prod isOpen_univ
  rw [show (2 : WithTop ℕ∞) = (1 : ℕ) + 1 by norm_num,
    contDiffOn_succ_iff_fderiv_of_isOpen hopen]
  refine ⟨fun q hq => (hasFDerivAt_heatEven 0 hq).differentiableAt.differentiableWithinAt,
    by simp, ?_⟩
  have hcd : ContDiffOn ℝ 1 (fun q : ℝ × ℝ =>
      heatOdd 0 q.1 q.2 • ContinuousLinearMap.fst ℝ ℝ ℝ +
        heatEven 1 q.1 q.2 • ContinuousLinearMap.snd ℝ ℝ ℝ) (Ioo (-2 : ℝ) 2 ×ˢ univ) :=
    ((contDiffOn_one_heatOdd 0).smul contDiffOn_const).add
      ((contDiffOn_one_heatEven 1).smul contDiffOn_const)
  exact hcd.congr fun q hq => (hasFDerivAt_heatEven 0 hq).fderiv

lemma heatEven_zero_of_nonpos {s : ℝ} (hs : s ≤ 0) (y : ℝ) : heatEven 0 y s = 0 := by
  simp [heatEven, gD_eq_zero_of_nonpos _ hs]

lemma heatEven_origin_pos {s : ℝ} (hs : 0 < s) : 0 < heatEven 0 0 s := by
  rw [heatEven, tsum_eq_single 0 fun k hk => by
    rw [zero_pow (by omega), mul_zero]]
  simpa using gD_zero_pos hs

/-! ### Part 3: Unit disk `Ω = B(0, 1) ⊆ ℝ²` with `γ = S¹ = ∂Ω` is Lipschitz and `C²` -/

def tangPart (p y : Euclid 2) : Euclid 2 := y - inner ℝ y p • p

def ballChart (p y : Euclid 2) : ℝ :=
  Real.sqrt (max (1 / 2) (1 - ‖tangPart p y‖ ^ 2)) - 1

lemma tangPart_shift (p y : Euclid 2) (s : ℝ) (hp : ‖p‖ = 1) :
    tangPart p (y + s • p) = tangPart p y := by
  have hpp : inner ℝ p p = (1 : ℝ) := by rw [real_inner_self_eq_norm_sq, hp, one_pow]
  simp only [tangPart, inner_add_left, inner_smul_left, RCLike.conj_to_real, hpp, mul_one,
    add_smul]
  abel

lemma norm_tangPart_le (p y : Euclid 2) (hp : ‖p‖ = 1) : ‖tangPart p y‖ ≤ ‖y‖ := by
  have hsq : ‖tangPart p y‖ ^ 2 = ‖y‖ ^ 2 - (inner ℝ y p) ^ 2 := by
    rw [tangPart, norm_sub_sq_real, norm_smul, Real.norm_eq_abs, hp, mul_one, sq_abs,
      inner_smul_right]
    ring
  exact le_of_sq_le_sq (by linarith [sq_nonneg (inner ℝ y p)]) (norm_nonneg y)

lemma ballChart_lipschitz (p : Euclid 2) (hp : ‖p‖ = 1) : LipschitzWith 2 (ballChart p) := by
  refine LipschitzWith.of_dist_le_mul fun y₁ y₂ => ?_
  simp only [NNReal.coe_ofNat, Real.dist_eq, ballChart, sub_sub_sub_cancel_right]
  set a₁ : ℝ := max (1 / 2) (1 - ‖tangPart p y₁‖ ^ 2)
  set a₂ : ℝ := max (1 / 2) (1 - ‖tangPart p y₂‖ ^ 2)
  have ha₁ : 1 / 2 ≤ a₁ := le_max_left _ _
  have ha₂ : 1 / 2 ≤ a₂ := le_max_left _ _
  have hsq1 : Real.sqrt (1 / 2) ≤ Real.sqrt a₁ := Real.sqrt_le_sqrt ha₁
  have hsq2 : Real.sqrt (1 / 2) ≤ Real.sqrt a₂ := Real.sqrt_le_sqrt ha₂
  have hsum : 1 ≤ Real.sqrt a₁ + Real.sqrt a₂ := by
    have : (1 / 2 : ℝ) ≤ Real.sqrt (1 / 2) := by
      rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
    linarith
  have hdiff_sq : |Real.sqrt a₁ - Real.sqrt a₂| ≤ |a₁ - a₂| := by
    have hpos : 0 < Real.sqrt a₁ + Real.sqrt a₂ := by linarith
    have hid : (Real.sqrt a₁ - Real.sqrt a₂) * (Real.sqrt a₁ + Real.sqrt a₂) = a₁ - a₂ := by
      nlinarith [Real.sq_sqrt (show 0 ≤ a₁ by linarith), Real.sq_sqrt (show 0 ≤ a₂ by linarith)]
    have habs : |Real.sqrt a₁ - Real.sqrt a₂| * (Real.sqrt a₁ + Real.sqrt a₂) = |a₁ - a₂| := by
      rw [← abs_of_pos hpos, ← abs_mul, hid]
    nlinarith [abs_nonneg (Real.sqrt a₁ - Real.sqrt a₂)]
  -- Rewrite aᵢ using clamped norm rᵢ = min 1 ‖tangPart p yᵢ‖
  set r₁ : ℝ := min 1 ‖tangPart p y₁‖
  set r₂ : ℝ := min 1 ‖tangPart p y₂‖
  have hclamp : ∀ u : ℝ, 0 ≤ u → max (1 / 2) (1 - u ^ 2) = max (1 / 2) (1 - (min 1 u) ^ 2) := by
    intro u hu
    rcases le_total 1 u with h1 | h1
    · rw [min_eq_left h1, max_eq_left (by nlinarith), max_eq_left (by norm_num)]
    · rw [min_eq_right h1]
  have he1 : a₁ = max (1 / 2) (1 - r₁ ^ 2) := hclamp _ (norm_nonneg _)
  have he2 : a₂ = max (1 / 2) (1 - r₂ ^ 2) := hclamp _ (norm_nonneg _)
  have hmax_lip : ∀ u v : ℝ, |max (1 / 2) u - max (1 / 2) v| ≤ |u - v| := fun u v => by
    simp only [max_def]; split_ifs <;> rw [abs_le] <;> constructor <;>
      linarith [le_abs_self (u - v), neg_abs_le (u - v)]
  have hmin_lip : |r₁ - r₂| ≤ ‖tangPart p y₁ - tangPart p y₂‖ := by
    have h1 : |r₁ - r₂| ≤ |‖tangPart p y₁‖ - ‖tangPart p y₂‖| := by
      simp only [r₁, r₂, min_def]; split_ifs <;> rw [abs_le] <;> constructor <;>
        linarith [le_abs_self (‖tangPart p y₁‖ - ‖tangPart p y₂‖),
          neg_abs_le (‖tangPart p y₁‖ - ‖tangPart p y₂‖)]
    exact h1.trans (abs_norm_sub_norm_le _ _)
  have hlin : tangPart p y₁ - tangPart p y₂ = tangPart p (y₁ - y₂) := by
    simp only [tangPart, inner_sub_left, sub_smul]; abel
  have hr_sum : r₁ + r₂ ≤ 2 := by
    linarith [min_le_left (1 : ℝ) ‖tangPart p y₁‖, min_le_left (1 : ℝ) ‖tangPart p y₂‖]
  have hr_nn : 0 ≤ r₁ + r₂ :=
    add_nonneg (le_min zero_le_one (norm_nonneg _)) (le_min zero_le_one (norm_nonneg _))
  calc |Real.sqrt a₁ - Real.sqrt a₂| ≤ |a₁ - a₂| := hdiff_sq
    _ ≤ |(1 - r₁ ^ 2) - (1 - r₂ ^ 2)| := by rw [he1, he2]; exact hmax_lip _ _
    _ = (r₁ + r₂) * |r₁ - r₂| := by
        rw [show (1 - r₁ ^ 2) - (1 - r₂ ^ 2) = -(r₁ + r₂) * (r₁ - r₂) by ring,
          abs_mul, abs_neg, abs_of_nonneg hr_nn]
    _ ≤ 2 * |r₁ - r₂| := mul_le_mul_of_nonneg_right hr_sum (abs_nonneg _)
    _ ≤ 2 * ‖y₁ - y₂‖ := mul_le_mul_of_nonneg_left
        (hmin_lip.trans (by rw [hlin]; exact norm_tangPart_le p _ hp)) (by norm_num)
    _ = 2 * dist y₁ y₂ := by rw [dist_eq_norm]

lemma ballChart_eq_on_half (p y : Euclid 2) (hp : ‖p‖ = 1) (hy : y ∈ Metric.ball (0 : Euclid 2) (1 / 2)) :
    ballChart p y = Real.sqrt (1 - ‖tangPart p y‖ ^ 2) - 1 := by
  have hyn : ‖y‖ < 1 / 2 := by simpa using hy
  have htn : ‖tangPart p y‖ < 1 / 2 := (norm_tangPart_le p y hp).trans_lt hyn
  have hle : (1 / 2 : ℝ) ≤ 1 - ‖tangPart p y‖ ^ 2 := by nlinarith [norm_nonneg (tangPart p y)]
  rw [ballChart, max_eq_right hle]

lemma ballChart_graph (p : Euclid 2) (hp : ‖p‖ = 1) :
    Metric.ball (0 : Euclid 2) 1 ∩ Metric.ball p (1 / 2) =
      {x ∈ Metric.ball p (1 / 2) | inner ℝ (x - p) p < ballChart p (x - p)} ∧
    Metric.sphere (0 : Euclid 2) 1 ∩ Metric.ball p (1 / 2) =
      {x ∈ Metric.ball p (1 / 2) | inner ℝ (x - p) p = ballChart p (x - p)} := by
  have hpp : inner ℝ p p = (1 : ℝ) := by rw [real_inner_self_eq_norm_sq, hp, one_pow]
  have hkey : ∀ x ∈ Metric.ball p (1 / 2),
      ‖x‖ ^ 2 = (1 + inner ℝ (x - p) p) ^ 2 + ‖tangPart p (x - p)‖ ^ 2 ∧
      0 < 1 + inner ℝ (x - p) p ∧ 0 < 1 - ‖tangPart p (x - p)‖ ^ 2 ∧
      ballChart p (x - p) = Real.sqrt (1 - ‖tangPart p (x - p)‖ ^ 2) - 1 := by
    intro x hx
    have hxn : ‖x - p‖ < 1 / 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hx
    set s : ℝ := inner ℝ (x - p) p
    have hs : |s| < 1 / 2 :=
      (abs_real_inner_le_norm (x - p) p).trans_lt (by rw [hp, mul_one]; exact hxn)
    have ht : ‖tangPart p (x - p)‖ < 1 / 2 := (norm_tangPart_le p _ hp).trans_lt hxn
    have hdec : x = (1 + s) • p + tangPart p (x - p) := by
      simp only [tangPart, s, add_smul, one_smul]; abel
    have horth : inner ℝ p (tangPart p (x - p)) = 0 := by
      simp only [tangPart, inner_sub_right, inner_smul_right, real_inner_comm p (x - p), hpp]
      ring
    have hsq : ‖x‖ ^ 2 = (1 + s) ^ 2 + ‖tangPart p (x - p)‖ ^ 2 := by
      conv_lhs => rw [hdec]
      rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, hp, mul_one, sq_abs,
        inner_smul_left, RCLike.conj_to_real, horth]
      ring
    exact ⟨hsq, by rw [abs_lt] at hs; linarith, by nlinarith [norm_nonneg (tangPart p (x - p))],
      ballChart_eq_on_half p (x - p) hp (by simpa [Metric.mem_ball, dist_eq_norm] using hxn)⟩
  constructor
  · ext x; change (_ ∧ _) ↔ (_ ∧ _)
    constructor
    · rintro ⟨hx1, hxp⟩
      rcases hkey x hxp with ⟨hsq, h1s, h1t, hbc⟩
      refine ⟨hxp, ?_⟩
      have hnx : ‖x‖ < 1 := by simpa using hx1
      have hlt : (1 + inner ℝ (x - p) p) ^ 2 < 1 - ‖tangPart p (x - p)‖ ^ 2 := by
        nlinarith [norm_nonneg x]
      rw [hbc]
      have : 1 + inner ℝ (x - p) p < Real.sqrt (1 - ‖tangPart p (x - p)‖ ^ 2) :=
        (Real.lt_sqrt h1s.le).mpr hlt
      linarith
    · rintro ⟨hxp, hlt⟩
      rcases hkey x hxp with ⟨hsq, h1s, h1t, hbc⟩
      refine ⟨?_, hxp⟩
      rw [hbc] at hlt
      have h1 : 1 + inner ℝ (x - p) p < Real.sqrt (1 - ‖tangPart p (x - p)‖ ^ 2) := by linarith
      have h2 : (1 + inner ℝ (x - p) p) ^ 2 < 1 - ‖tangPart p (x - p)‖ ^ 2 := by
        calc (1 + inner ℝ (x - p) p) ^ 2
            < (Real.sqrt (1 - ‖tangPart p (x - p)‖ ^ 2)) ^ 2 :=
              pow_lt_pow_left₀ h1 h1s.le (by decide)
          _ = 1 - ‖tangPart p (x - p)‖ ^ 2 := Real.sq_sqrt h1t.le
      have hnx : ‖x‖ < 1 := by nlinarith [norm_nonneg x]
      simpa using hnx
  · ext x; change (_ ∧ _) ↔ (_ ∧ _)
    constructor
    · rintro ⟨hx1, hxp⟩
      rcases hkey x hxp with ⟨hsq, h1s, h1t, hbc⟩
      refine ⟨hxp, ?_⟩
      have hnx : ‖x‖ = 1 := by simpa using hx1
      have heq : (1 + inner ℝ (x - p) p) ^ 2 = 1 - ‖tangPart p (x - p)‖ ^ 2 := by nlinarith
      have hsr : Real.sqrt (1 - ‖tangPart p (x - p)‖ ^ 2) = 1 + inner ℝ (x - p) p := by
        rw [← heq, Real.sqrt_sq h1s.le]
      rw [hbc, hsr]; ring
    · rintro ⟨hxp, heq⟩
      rcases hkey x hxp with ⟨hsq, _, h1t, hbc⟩
      refine ⟨?_, hxp⟩
      rw [hbc] at heq
      have h1 : 1 + inner ℝ (x - p) p = Real.sqrt (1 - ‖tangPart p (x - p)‖ ^ 2) := by linarith
      have h2 : ‖x‖ ^ 2 = 1 := by rw [hsq, h1, Real.sq_sqrt h1t.le]; ring
      have hnx : ‖x‖ = 1 := by nlinarith [norm_nonneg x]
      simpa using hnx

lemma ballChart_smooth_and_fderiv (p : Euclid 2) (hp : ‖p‖ = 1) :
    ContDiffOn ℝ 2 (ballChart p) (Metric.ball 0 (1 / 2)) ∧
      fderiv ℝ (ballChart p) 0 = 0 := by
  set L : Euclid 2 →L[ℝ] Euclid 2 :=
    ContinuousLinearMap.id ℝ (Euclid 2) - (innerSL ℝ p).smulRight p
  have hL : ∀ y, L y = tangPart p y := fun y => by
    simp [L, tangPart, real_inner_comm]
  set ψ : Euclid 2 → ℝ := fun y => Real.sqrt (1 - ‖L y‖ ^ 2) - 1
  have hψ_cd : ContDiffOn ℝ 2 ψ (Metric.ball 0 (1 / 2)) := by
    have hsq : ContDiff ℝ 2 (fun y : Euclid 2 => 1 - ‖L y‖ ^ 2) :=
      contDiff_const.sub (contDiff_norm_sq ℝ |>.comp L.contDiff)
    refine (ContDiffOn.sqrt hsq.contDiffOn fun y hy => ?_).sub contDiffOn_const
    have hyn : ‖y‖ < 1 / 2 := by simpa using hy
    have htn : ‖L y‖ < 1 / 2 := by rw [hL]; exact (norm_tangPart_le p y hp).trans_lt hyn
    have : ‖L y‖ ^ 2 < 1 / 4 := by nlinarith [norm_nonneg (L y)]
    linarith
  have heq : EqOn ψ (ballChart p) (Metric.ball 0 (1 / 2)) := fun y hy => by
    simp only [ψ, hL, ballChart_eq_on_half p y hp hy]
  refine ⟨hψ_cd.congr heq.symm, ?_⟩
  have hfd : HasFDerivAt (ballChart p) (0 : Euclid 2 →L[ℝ] ℝ) 0 := by
    have h1 : HasFDerivAt (fun y : Euclid 2 => ‖y‖ ^ 2) (0 : Euclid 2 →L[ℝ] ℝ) 0 := by
      simpa using (hasStrictFDerivAt_norm_sq (0 : Euclid 2)).hasFDerivAt
    have h1L : HasFDerivAt (fun y : Euclid 2 => ‖L y‖ ^ 2) (0 : Euclid 2 →L[ℝ] ℝ) 0 := by
      have h0 : HasFDerivAt (fun y : Euclid 2 => ‖y‖ ^ 2) (0 : Euclid 2 →L[ℝ] ℝ) (L 0) := by
        rw [map_zero]; exact h1
      exact (h0.comp (0 : Euclid 2) L.hasFDerivAt).congr_fderiv (by simp)
    have h2 : HasFDerivAt (fun y : Euclid 2 => 1 - ‖L y‖ ^ 2) (0 : Euclid 2 →L[ℝ] ℝ) 0 :=
      ((hasFDerivAt_const (1 : ℝ) (0 : Euclid 2)).sub h1L).congr_fderiv (by simp)
    have h3 : HasFDerivAt ψ (0 : Euclid 2 →L[ℝ] ℝ) 0 :=
      ((h2.sqrt (by simp)).sub (hasFDerivAt_const (1 : ℝ) (0 : Euclid 2))).congr_fderiv (by simp)
    exact h3.congr_of_eventuallyEq
      (Filter.eventually_of_mem (Metric.ball_mem_nhds 0 (by norm_num : (0 : ℝ) < 1 / 2))
        fun y hy => (heq hy).symm)
  exact hfd.fderiv

lemma unitDisk_lipschitz_and_c2 :
    IsBoundedLipschitzDomain (Metric.ball (0 : Euclid 2) 1) ∧
      IsC2BoundarySubmanifold (Metric.ball (0 : Euclid 2) 1)
        (Metric.sphere (0 : Euclid 2) 1) id := by
  have hfr : frontier (Metric.ball (0 : Euclid 2) 1) = Metric.sphere (0 : Euclid 2) 1 :=
    frontier_ball (0 : Euclid 2) (by norm_num : (1 : ℝ) ≠ 0)
  have hne_ball : (Metric.ball (0 : Euclid 2) 1).Nonempty := ⟨0, by simp⟩
  have hconn : IsConnected (Metric.ball (0 : Euclid 2) 1) :=
    ⟨hne_ball, (convex_ball (0 : Euclid 2) 1).isPreconnected⟩
  have he0 : EuclideanSpace.single (0 : Fin 2) (1 : ℝ) ∈ Metric.sphere (0 : Euclid 2) 1 := by
    simp
  refine ⟨⟨Metric.isOpen_ball, hne_ball, hconn, Metric.isBounded_ball, fun p hp => ?_⟩,
    ⟨hfr.symm.subset, ⟨_, he0⟩, ⟨Set.univ, isOpen_univ, by rw [Set.univ_inter, hfr]⟩,
      fun p hp => ?_⟩⟩
  · rw [hfr] at hp
    have hpn : ‖p‖ = 1 := by simpa using hp
    rcases ballChart_graph p hpn with ⟨hg1, hg2⟩
    exact ⟨1 / 2, 2, p, ballChart p, by norm_num, hpn, ballChart_lipschitz p hpn,
      by simp [ballChart, tangPart]; norm_num, fun y s => by simp [ballChart, tangPart_shift p y s hpn],
      hg1, by rwa [hfr]⟩
  · have hpn : ‖p‖ = 1 := by simpa using hp
    rcases ballChart_graph p hpn with ⟨hg1, hg2⟩
    rcases ballChart_smooth_and_fderiv p hpn with ⟨hcd, hfd⟩
    refine ⟨hpn, 1 / 2, p, ballChart p, by norm_num, hpn, hcd,
      by simp [ballChart, tangPart]; norm_num, fun y s => by simp [ballChart, tangPart_shift p y s hpn],
      hg1, by rwa [hfr], ?_, ?_⟩
    · intro v hv
      rw [hfd, zero_apply] at hv
      simpa [real_inner_comm] using hv
    · dsimp only [id]; rw [real_inner_self_eq_norm_sq, hpn]; norm_num

end MO424326Disproof

open OMA.S_mo_424326 MO424326Disproof Set in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_424326.main) := by
  intro hmain
  set Ω : Set (Euclid 2) := Metric.ball 0 1
  set γ : Set (Euclid 2) := Metric.sphere 0 1
  rcases unitDisk_lipschitz_and_c2 with ⟨hlip, hc2⟩
  -- Counterexample u(x, t) = heatEven 0 (x 0) (t - 2/3) on Ω × [0, 1] with [T₀, T₁] = [1/3, 2/3]
  set u : Euclid 2 → ℝ → ℝ := fun x t => heatEven 0 (x 0) (t - 2 / 3)
  set proj0 : Euclid 2 →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 2)
  have hproj0 : ∀ x : Euclid 2, proj0 x = x 0 := fun _ => rfl
  have hx0_abs : ∀ x : Euclid 2, ‖x‖ ≤ 1 → |x 0| ≤ 2 := fun x hx => by
    have h1 : |x 0| ≤ ‖x‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x 0
    linarith
  have hx0_lt : ∀ x ∈ Ω, x 0 ∈ Ioo (-2 : ℝ) 2 := fun x hx => by
    have hnx : ‖x‖ < 1 := by simpa [Ω] using hx
    have h1 : |x 0| ≤ ‖x‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x 0
    rw [abs_le] at h1; exact ⟨by linarith, by linarith⟩
  set Φ : Euclid 2 × ℝ → ℝ × ℝ := fun q => (proj0 q.1, q.2 - 2 / 3)
  have hΦ_cd : ContDiff ℝ ⊤ Φ :=
    (proj0.contDiff.comp contDiff_fst).prodMk (contDiff_snd.sub contDiff_const)
  have hsol : IsClassicalHeatSolution Ω 1 u := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · refine (continuousOn_heatEven 0).comp hΦ_cd.continuous.continuousOn ?_
      rintro ⟨x, t⟩ ⟨hx, _⟩
      rw [closure_ball (0 : Euclid 2) (by norm_num : (1 : ℝ) ≠ 0)] at hx
      have hnx : ‖x‖ ≤ 1 := by simpa using hx
      exact ⟨abs_le.mp (hx0_abs x hnx), mem_univ _⟩
    · refine contDiffOn_two_heatEven.comp (hΦ_cd.of_le le_top).contDiffOn ?_
      rintro ⟨x, t⟩ ⟨hx, _⟩
      exact ⟨hx0_lt x hx, mem_univ _⟩
    · intro t _
      have hmap : ContDiff ℝ 2 (fun x : Euclid 2 => (proj0 x, t - 2 / 3)) :=
        proj0.contDiff.prodMk contDiff_const
      exact contDiffOn_two_heatEven.comp hmap.contDiffOn fun x hx => ⟨hx0_lt x hx, mem_univ _⟩
    · intro x hx
      have h1 : |x 0| ≤ 2 := by
        rcases hx0_lt x hx with ⟨a, b⟩; exact abs_le.mpr ⟨a.le, b.le⟩
      have hcd : ContDiff ℝ 1 (fun t : ℝ => u x t) := by
        rw [contDiff_one_iff_deriv]
        have hd : ∀ t : ℝ, HasDerivAt (fun s => u x s) (heatEven 1 (x 0) (t - 2 / 3)) t := fun t => by
          have h1d : HasDerivAt (fun τ => heatEven 0 (x 0) τ) (heatEven 1 (x 0) (t - 2 / 3)) (t - 2 / 3) :=
            hasDerivAt_heatEven_time 0 h1 (t - 2 / 3)
          have h2d : HasDerivAt (fun s : ℝ => s - 2 / 3) 1 t :=
            (hasDerivAt_id' t).sub_const (2 / 3 : ℝ)
          exact (HasDerivAt.comp t h1d h2d).congr_deriv (mul_one _)
        refine ⟨fun t => (hd t).differentiableAt, ?_⟩
        rw [show deriv (fun s => u x s) = fun t => heatEven 1 (x 0) (t - 2 / 3) from
          funext fun t => (hd t).deriv]
        exact (continuousOn_heatEven 1).comp_continuous
          (continuous_const.prodMk (continuous_id.sub continuous_const))
          fun t => ⟨abs_le.mp h1, mem_univ _⟩
      exact hcd.contDiffOn
    · intro x hx t ht
      have hxo : x 0 ∈ Ioo (-2 : ℝ) 2 := hx0_lt x hx
      have hxa : |x 0| ≤ 2 := abs_le.mpr ⟨hxo.1.le, hxo.2.le⟩
      -- Time derivative on [0, 1]
      have hdt : HasDerivAt (fun s => u x s) (heatEven 1 (x 0) (t - 2 / 3)) t := by
        have h1d : HasDerivAt (fun τ => heatEven 0 (x 0) τ) (heatEven 1 (x 0) (t - 2 / 3)) (t - 2 / 3) :=
          hasDerivAt_heatEven_time 0 hxa (t - 2 / 3)
        have h2d : HasDerivAt (fun s : ℝ => s - 2 / 3) 1 t :=
          (hasDerivAt_id' t).sub_const (2 / 3 : ℝ)
        exact (HasDerivAt.comp t h1d h2d).congr_deriv (mul_one _)
      have hdtw : derivWithin (fun s => u x s) (Icc 0 1) t = heatEven 1 (x 0) (t - 2 / 3) :=
        (hdt.hasDerivWithinAt).derivWithin (uniqueDiffOn_Icc (by norm_num : (0 : ℝ) < 1) t ht)
      -- Second spatial derivative in x₀ equals heatEven 1 (x 0) (t - 2 / 3)
      set ε : ℝ := min (2 - x 0) (x 0 + 2)
      have hε : 0 < ε := lt_min (by linarith [hxo.2]) (by linarith [hxo.1])
      have hd1 : ∀ᶠ s : ℝ in nhds 0,
          deriv (fun r : ℝ => u (x + r • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) t) s =
            heatOdd 0 (x 0 + s) (t - 2 / 3) := by
        filter_upwards [Ioo_mem_nhds (neg_lt_zero.mpr hε) hε] with s hs
        have hxs : x 0 + s ∈ Ioo (-2 : ℝ) 2 :=
          ⟨by linarith [hs.1, min_le_right (2 - x 0) (x 0 + 2)],
           by linarith [hs.2, min_le_left (2 - x 0) (x 0 + 2)]⟩
        have hfun : (fun r : ℝ => u (x + r • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) t) =
            fun r : ℝ => heatEven 0 (x 0 + r) (t - 2 / 3) := by
          ext r; simp [u]
        rw [hfun]
        have hcomp : HasDerivAt (fun r : ℝ => heatEven 0 (x 0 + r) (t - 2 / 3))
            (heatOdd 0 (x 0 + s) (t - 2 / 3)) s :=
          (HasDerivAt.comp s (hasDerivAt_heatEven_space 0 hxs (t - 2 / 3))
            ((hasDerivAt_id s).const_add (x 0))).congr_deriv (mul_one _)
        exact hcomp.deriv
      have hd2_0 : iteratedDeriv 2
          (fun r : ℝ => u (x + r • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) t) 0 =
          heatEven 1 (x 0) (t - 2 / 3) := by
        rw [iteratedDeriv_succ, iteratedDeriv_one]
        have hxo0 : x 0 + 0 ∈ Ioo (-2 : ℝ) 2 := by simpa using hxo
        have hcomp2 : HasDerivAt (fun s : ℝ => heatOdd 0 (x 0 + s) (t - 2 / 3))
            (heatEven 1 (x 0) (t - 2 / 3)) 0 :=
          (HasDerivAt.comp (0 : ℝ) (hasDerivAt_heatOdd_space 0 hxo0 (t - 2 / 3))
            ((hasDerivAt_id (0 : ℝ)).const_add (x 0))).congr_deriv (by rw [add_zero, mul_one])
        exact (hcomp2.congr_of_eventuallyEq hd1).deriv
      -- Second spatial derivative in x₁ vanishes
      have hd2_1 : iteratedDeriv 2
          (fun r : ℝ => u (x + r • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) t) 0 = 0 := by
        have hconst : (fun r : ℝ => u (x + r • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) t) =
            fun _ : ℝ => u x t := by
          ext r; simp [u]
        rw [hconst, iteratedDeriv_succ, iteratedDeriv_one]
        simp
      have hlap : spatialLaplacian (fun y => u y t) x = heatEven 1 (x 0) (t - 2 / 3) := by
        rw [spatialLaplacian, Fin.sum_univ_two, hd2_0, hd2_1, add_zero]
      rw [hdtw, hlap, sub_self]
  have hcauchy : HasZeroLateralCauchyData γ id (1 / 3) (2 / 3) u := by
    intro p _ t ht
    have hts : t - 2 / 3 ≤ 0 := by linarith [ht.2]
    refine ⟨heatEven_zero_of_nonpos hts (p 0), ?_⟩
    have hzero : (fun s : ℝ => u (p + s • id p) t) = fun _ : ℝ => 0 := by
      ext s; exact heatEven_zero_of_nonpos hts _
    rw [hzero]
    exact (hasDerivAt_const (0 : ℝ) (0 : ℝ)).hasDerivWithinAt
  have hzero_all := hmain 2 (by decide) Ω γ id hlip hc2 1 (1 / 3) (2 / 3)
    (by norm_num) (by norm_num) (by norm_num) u hsol hcauchy
    0 (by simp [Ω]) 1 (by norm_num)
  have hpos : 0 < u 0 1 := by
    simpa [u] using heatEven_origin_pos (by norm_num : (0 : ℝ) < 1 - 2 / 3)
  exact hpos.ne' hzero_all

end
