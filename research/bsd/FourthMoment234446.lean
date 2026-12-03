-- SPDX-License-Identifier: Apache-2.0
import MellinRanksThreeAndFour
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# A certified fourth Mellin moment for 234446.a1

Directed integer rounding bounds the Fourier series and logarithm on a
partition of `[3/2, 250]`. A weighted geometric majorant controls the
omitted Fourier coefficients, the part below `3/2`, and the positive tail
beyond `250`. The kernel checks the finite certificate with `decide +kernel`.

The Fourier inputs are the first 900 coefficients from
`ellan(ellinit([1,-1,0,-79,289]),900)` in PARI/GP. Their identification with
the curve's Hasse–Weil coefficients is an explicit hypothesis. An independent
count used the Legendre symbol of `4*x^3 - 3*x^2 - 316*x + 1156` at every
odd prime below 901, direct counting at 2, and the Euler-factor recurrences.
The final reduction also takes the matching modular form, rank, and the classical
analytic-rank-zero theorem as inputs. In this normalization it reduces
weak Birch and Swinnerton-Dyer for 234446.a1 to the quadratic moment.

[Curve data](https://www.lmfdb.org/EllipticCurve/Q/234446/a/1)
[Status of the analytic rank](https://www.lmfdb.org/knowledge/show/rcs.rigor.ec.q)
[Corrected R2 reduction](https://github.com/lefttosolve2/open-math-agents/pull/121256)
-/

open Asymptotics Complex Filter Finset MeasureTheory Set
open UpperHalfPlane hiding I
open scoped BigOperators MatrixGroups ModularForm Topology

namespace LeftToSolve.BSD

open OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R2

private def scale : ℤ := 10000000000

private theorem roundingDown (z : ℤ) : ((z / scale : ℤ) : ℝ) ≤ (z : ℝ) / (scale : ℝ) := by
  exact (le_div_iff₀ (by norm_num [scale])).mpr (by
    exact_mod_cast Int.ediv_mul_le z (by decide : scale ≠ 0))

private theorem roundingUp (z : ℤ) : (z : ℝ) / (scale : ℝ) ≤ ((-((-z) / scale) : ℤ) : ℝ) := by
  have h := roundingDown (-z)
  push_cast at h ⊢
  rw [neg_div] at h
  linarith

private def powerLo (b : ℤ) : ℕ → ℤ
  | 0 => scale
  | n + 1 => powerLo b n * b / scale

private def powerHi (b : ℤ) : ℕ → ℤ
  | 0 => scale
  | n + 1 => -((-(powerHi b n * b)) / scale)

private theorem powerLo_sound {b : ℤ} {x : ℝ} (hx : 0 ≤ x) (hb : 0 ≤ b)
    (h : (b : ℝ) ≤ (scale : ℝ) * x) (n : ℕ) :
    (powerLo b n : ℝ) ≤ (scale : ℝ) * x ^ n := by
  have hs : (0 : ℝ) < (scale : ℝ) := by norm_num [scale]
  have hb' : (0 : ℝ) ≤ b := by exact_mod_cast hb
  induction n with
  | zero => simp [powerLo]
  | succ n ih =>
    rw [powerLo, pow_succ]
    apply (roundingDown _).trans
    push_cast
    apply (div_le_iff₀ hs).mpr
    have hmul := mul_le_mul ih h hb' (by positivity : 0 ≤ (scale : ℝ) * x ^ n)
    convert hmul using 1; ring

private theorem powerHi_sound {b : ℤ} {x : ℝ} (hx : 0 ≤ x) (h : (scale : ℝ) * x ≤ b)
    (n : ℕ) : (scale : ℝ) * x ^ n ≤ (powerHi b n : ℝ) := by
  have hs : (0 : ℝ) < (scale : ℝ) := by norm_num [scale]
  induction n with
  | zero => simp [powerHi]
  | succ n ih =>
    rw [powerHi, pow_succ]
    apply le_trans _ (roundingUp _)
    push_cast
    apply (le_div_iff₀ hs).mpr
    have hmul := mul_le_mul ih h (by positivity : 0 ≤ (scale : ℝ) * x)
      ((by positivity : 0 ≤ (scale : ℝ) * x ^ n).trans ih)
    convert hmul using 1; ring

private def qBaseLo : ℤ := 9935327401
private def qBaseHi : ℤ := 9935327402
private def logBaseLo : ℤ := 10512710963
private def logBaseHi : ℤ := 10512710964

private noncomputable def halfExponent : ℝ := -Real.pi / Real.sqrt 234446

private theorem halfExponent_bounds :
    -(0.006488263200375 : ℝ) ≤ halfExponent ∧ halfExponent ≤ -0.006488263200374 := by
  have hlo : (484.19624120804572805 : ℝ) < Real.sqrt 234446 :=
    (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have hhi : Real.sqrt 234446 < (484.19624120804572806 : ℝ) :=
    Real.sqrt_lt (by norm_num) (by norm_num) |>.mpr (by norm_num)
  have hpos : 0 < Real.sqrt (234446 : ℝ) := by positivity
  change _ ≤ -Real.pi / Real.sqrt 234446 ∧ -Real.pi / Real.sqrt 234446 ≤ _
  constructor
  · apply (le_div_iff₀ hpos).mpr
    have h₁ := mul_le_mul_of_nonpos_left hlo.le (show -(0.006488263200375 : ℝ) ≤ 0 by norm_num)
    linarith [Real.pi_lt_d20]
  · apply (div_le_iff₀ hpos).mpr
    have h₁ := mul_le_mul_of_nonpos_left hhi.le (show -(0.006488263200374 : ℝ) ≤ 0 by norm_num)
    linarith [Real.pi_gt_d20]

private theorem qBase_bounds :
    (qBaseLo : ℝ) ≤ (scale : ℝ) * Real.exp halfExponent ∧
      (scale : ℝ) * Real.exp halfExponent ≤ (qBaseHi : ℝ) := by
  obtain ⟨hl, hu⟩ := halfExponent_bounds
  have h₁ := (abs_le.mp (Real.exp_bound (x := -(0.006488263200375 : ℝ))
    (by norm_num) (n := 6) (by decide))).1
  have h₂ := (abs_le.mp (Real.exp_bound (x := -(0.006488263200374 : ℝ))
    (by norm_num) (n := 6) (by decide))).2
  have h₃ := Real.exp_le_exp.mpr hl
  have h₄ := Real.exp_le_exp.mpr hu
  norm_num [qBaseLo, qBaseHi, scale, Finset.sum_range_succ, Nat.factorial] at h₁ h₂ ⊢
  constructor <;> linarith

private theorem logBase_bounds :
    (logBaseLo : ℝ) ≤ (scale : ℝ) * Real.exp (1 / 20) ∧
      (scale : ℝ) * Real.exp (1 / 20) ≤ (logBaseHi : ℝ) := by
  obtain ⟨hl, hu⟩ := abs_le.mp (Real.exp_bound (x := (1 / 20 : ℝ))
    (by norm_num) (n := 8) (by decide))
  norm_num [logBaseLo, logBaseHi, scale, Finset.sum_range_succ, Nat.factorial] at hl hu ⊢
  constructor <;> linarith

private theorem q_eq_power (n : ℕ) :
    qConductor 234446 ((n : ℝ) / 2) = Real.exp halfExponent ^ n := by
  rw [← Real.exp_nat_mul, qConductor]
  congr 1
  push_cast
  unfold halfExponent
  ring

private theorem q_antitone : Antitone (qConductor 234446) := by
  intro a b hab
  apply Real.exp_le_exp.mpr
  exact mul_le_mul_of_nonpos_left hab (neg_nonpos.mpr (by positivity))

private theorem q_pos (t : ℝ) : 0 < qConductor 234446 t := Real.exp_pos _

private theorem q_range {a b : ℕ} {t : ℝ} (ha : (a : ℝ) / 2 ≤ t)
    (hb : t ≤ (b : ℝ) / 2) :
    (powerLo qBaseLo b : ℝ) ≤ (scale : ℝ) * qConductor 234446 t ∧
      (scale : ℝ) * qConductor 234446 t ≤ (powerHi qBaseHi a : ℝ) := by
  have hs : (0 : ℝ) ≤ (scale : ℝ) := by norm_num [scale]
  constructor
  · have h := powerLo_sound (Real.exp_nonneg _) (by decide) qBase_bounds.1 b
    rw [← q_eq_power] at h
    exact h.trans (mul_le_mul_of_nonneg_left (q_antitone hb) hs)
  · have h := powerHi_sound (Real.exp_nonneg _) qBase_bounds.2 a
    rw [← q_eq_power] at h
    exact (mul_le_mul_of_nonneg_left (q_antitone ha) hs).trans h

private theorem log_range {a b k h : ℕ} {t : ℝ} (ht : 0 < t)
    (ha : (a : ℝ) / 2 ≤ t) (hb : t ≤ (b : ℝ) / 2)
    (hl : 2 * powerHi logBaseHi k ≤ (a : ℤ) * scale)
    (hu : (b : ℤ) * scale ≤ 2 * powerLo logBaseLo h) :
    (k : ℝ) / 20 ≤ Real.log t ∧ Real.log t ≤ (h : ℝ) / 20 := by
  have hs : (0 : ℝ) < (scale : ℝ) := by norm_num [scale]
  have hl' : (2 : ℝ) * (powerHi logBaseHi k : ℝ) ≤ (a : ℝ) * (scale : ℝ) := by
    exact_mod_cast hl
  have hu' : (b : ℝ) * (scale : ℝ) ≤ (2 : ℝ) * (powerLo logBaseLo h : ℝ) := by
    exact_mod_cast hu
  constructor
  · apply Real.exp_le_exp.mp
    rw [Real.exp_log ht, div_eq_mul_inv, ← one_div (20 : ℝ), Real.exp_nat_mul]
    apply le_of_mul_le_mul_right _ hs
    have hh := powerHi_sound (Real.exp_nonneg _) logBase_bounds.2 k
    have hh' := mul_le_mul_of_nonneg_right ha hs.le
    nlinarith only [hh, hh', hl']
  · apply Real.exp_le_exp.mp
    rw [Real.exp_log ht, div_eq_mul_inv, ← one_div (20 : ℝ), Real.exp_nat_mul]
    apply le_of_mul_le_mul_right _ hs
    have hh := powerLo_sound (Real.exp_nonneg _) (by decide) logBase_bounds.1 h
    have hh' := mul_le_mul_of_nonneg_right hb hs.le
    nlinarith only [hh, hh', hu']

private noncomputable def envelope (B : ℝ) (j : ℕ) : ℝ := 2 * ((j : ℝ) + 1) * B ^ j

private theorem coeff_le_envelope {a : ℕ → ℤ} (ha : ∀ n, |(a n : ℝ)| ≤ 2 * n)
    {q B : ℝ} (hq : 0 ≤ q) (hB : q ≤ B) (j : ℕ) :
    ‖(a (j + 1) : ℝ) * q ^ j‖ ≤ envelope B j := by
  simp only [norm_mul, Real.norm_eq_abs, abs_pow, abs_of_nonneg hq, envelope]
  exact mul_le_mul (by exact_mod_cast ha (j + 1))
    (pow_le_pow_left₀ hq hB _) (by positivity) (by positivity)

private theorem fourier_truncation_error {a : ℕ → ℤ} (ha : ∀ n, |(a n : ℝ)| ≤ 2 * n)
    {q B : ℝ} (hq : 0 ≤ q) (hB : q ≤ B) (m : ℕ)
    (hRatio : B * ((m : ℝ) + 2) ≤ (199 / 200 : ℝ) * ((m : ℝ) + 1)) :
    |normalizedFourier a q - ∑ j ∈ range m, (a (j + 1) : ℝ) * q ^ j| ≤
      400 * ((m : ℝ) + 1) * B ^ m := by
  let r : ℝ := 199 / 200
  have hr₀ : 0 ≤ r := by norm_num [r]
  have hr₁ : r < 1 := by norm_num [r]
  have hB₀ : 0 ≤ B := hq.trans hB
  have hBr : B ≤ r := by
    by_contra! h
    have h₁ := mul_lt_mul_of_pos_right h (show (0 : ℝ) < (m : ℝ) + 2 by positivity)
    have h₂ : r * ((m : ℝ) + 1) ≤ r * ((m : ℝ) + 2) := by gcongr; norm_num
    exact (not_lt_of_ge hRatio) (h₂.trans_lt h₁)
  have hStep (j : ℕ) (hj : m ≤ j) : envelope B (j + 1) ≤ r * envelope B j := by
    have hj' : (m : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
    have hx := mul_le_mul_of_nonpos_left (sub_nonneg.mpr hj') (sub_nonpos.mpr hBr)
    have hR : B * ((j : ℝ) + 2) ≤ r * ((j : ℝ) + 1) := by
      change B * ((m : ℝ) + 2) ≤ r * ((m : ℝ) + 1) at hRatio
      nlinarith only [hx, hRatio]
    simp only [envelope, Nat.cast_add, Nat.cast_one, pow_succ]
    calc
      _ = (2 * B ^ j) * (B * ((j : ℝ) + 2)) := by ring
      _ ≤ (2 * B ^ j) * (r * ((j : ℝ) + 1)) := mul_le_mul_of_nonneg_left hR (by positivity)
      _ = _ := by ring
  have hGeometric (n : ℕ) : envelope B (n + m) ≤ envelope B m * r ^ n := by
    induction n with
    | zero => simp
    | succ n ih =>
      calc
        _ = envelope B ((n + m) + 1) := by rw [Nat.succ_add]
        _ ≤ r * envelope B (n + m) := hStep _ (by omega)
        _ ≤ r * (envelope B m * r ^ n) := mul_le_mul_of_nonneg_left ih hr₀
        _ = _ := by rw [pow_succ]; ring
  have hGeom := (summable_geometric_of_lt_one hr₀ hr₁).mul_left (envelope B m)
  have hNorm (j : ℕ) : ‖(a (j + m + 1) : ℝ) * q ^ (j + m)‖ ≤ envelope B m * r ^ j :=
    (coeff_le_envelope ha hq hB _).trans (hGeometric j)
  have hSumNorm := hGeom.of_nonneg_of_le (fun j ↦ norm_nonneg _) hNorm
  have hSum : Summable (fun j : ℕ ↦ (a (j + 1) : ℝ) * q ^ j) :=
    (summable_nat_add_iff m).mp (hGeom.of_norm_bounded hNorm)
  have hSize := hSumNorm.tsum_le_tsum hNorm hGeom
  rw [tsum_mul_left, tsum_geometric_of_lt_one hr₀ hr₁] at hSize
  unfold normalizedFourier
  rw [← hSum.sum_add_tsum_nat_add m, add_sub_cancel_left, ← Real.norm_eq_abs]
  refine (norm_tsum_le_tsum_norm hSumNorm).trans ?_
  convert hSize using 1
  norm_num [envelope, r]
  ring

set_option maxRecDepth 10000 in
set_option maxHeartbeats 7000000 in
private def coefficients234446 : Array ℤ :=
  #[0, 1, -1, -3, 1, -4, 3, -5, -1, 6, 4, -6, -3, -6, 5, 12,
   1, -6, -6, -8, -4, 15, 6, -6, 3, 11, 6, -9, -5, -6, -12, -4,
   -1, 18, 6, 20, 6, -11, 8, 18, 4, -9, -15, -4, -6, -24, 6, -8,
   -3, 18, -11, 18, -6, -10, 9, 24, 5, 24, 6, 0, 12, -7, 4, -30,
   1, 24, -18, -7, -6, 18, -20, -13, -6, -8, 11, -33, -8, 30, -18, 10,
   -4, 9, 9, -3, 15, 24, 4, 18, 6, -6, 24, 30, -6, 12, 8, 32,
   3, 7, -18, -36, 11, 0, -18, -1, 6, -60, 10, 2, -9, -14, -24, 33,
   -5, -6, -24, 24, -6, -36, 0, 30, -12, 25, 7, 27, -4, -24, 30, -15,
   -1, 12, -24, -19, 18, 40, 7, 36, 6, -2, -18, 12, 20, 24, 13, 36,
   6, 24, 8, -54, -11, -2, 33, 16, 8, -36, -30, 16, 18, 9, -10, 30,
   4, 30, -9, -20, -9, -72, 3, 14, -15, 23, -24, -48, -4, 2, -18, -55,
   -6, 0, 6, -20, -24, -26, -30, 21, 6, 44, -12, 36, -8, 45, -32, -12,
   -3, 5, -7, -72, 18, -12, 36, -20, -11, 21, 0, 30, 18, 36, 1, -36,
   -6, 48, 60, -2, -10, 39, -2, 16, 9, 20, 14, 24, 24, 36, -33, 7,
   5, 66, 6, 10, 24, 7, -24, -90, 6, -10, 36, 32, 0, -30, -30, -15,
   12, 11, -25, 0, -7, -72, -27, 48, 4, 9, 24, 6, -30, 36, 15, -72,
   1, 17, -12, 55, 24, -36, 19, -24, -18, 40, -40, 18, -7, -17, -36, -23,
   -6, -90, 2, -66, 18, -15, -12, -24, -20, -16, -24, 9, -13, -96, -36, 45,
   -6, 19, -24, -21, -8, 24, 54, 0, 11, 54, 2, 36, -33, 20, -16, 0,
   -8, 28, 36, -12, 30, 3, -16, -32, -18, 5, -9, 120, 10, 27, -30, 36,
   -4, -6, -30, 48, 9, -66, 20, 42, 9, 40, 72, 1, -3, -66, -14, 28,
   15, 0, -23, 18, 24, 24, 48, -55, 4, -72, -2, -23, 18, -5, 55, 54,
   6, 2, 0, 52, -6, -90, 20, -4, 24, 45, 26, -75, 30, 32, -21, -26,
   -6, -54, -44, 50, 12, -31, -36, 72, 8, 36, -45, -10, 32, 45, 12, -1,
   3, -120, -5, -24, 7, -4, 72, 36, -18, 57, 12, -40, -36, -27, 20, -120,
   11, 10, -21, 24, 0, -36, -30, 66, -18, 25, -36, 6, -1, 0, 36, 12,
   6, -36, -48, 6, -60, -32, 2, -48, 10, -66, -39, 35, 2, -108, -16, 10,
   -9, -10, -20, -72, -14, 48, -24, 23, -24, 108, -36, -11, 33, 24, -7, 6,
   -5, -6, -66, 54, -6, -48, -10, -120, -24, 24, -7, 54, 24, -6, 90, -40,
   -6, -48, 10, -24, -36, 35, -32, -27, 0, 24, 30, -88, 30, -60, 15, -4,
   -12, 66, -11, -90, 25, -28, 0, -4, 7, 60, 72, 40, 27, 36, -48, 144,
   -4, 65, -9, -7, -24, -42, -6, 32, 30, 0, -36, -69, -15, -21, 72, 40,
   -1, 72, -17, 4, 12, 48, -55, -6, -24, 5, 36, -21, -19, 165, 24, 24,
   18, 13, -40, 0, 40, 54, -18, -8, 7, 60, 17, -108, 36, -5, 23, 78,
   6, 56, 90, -20, -2, -42, 66, 48, -18, -50, 15, -132, 12, -30, 24, 24,
   20, -108, 16, -21, 24, 24, -9, -45, 13, 1, 96, 10, 36, 36, -45, -66,
   6, -18, -19, -15, 24, 15, 21, 60, 8, 144, -24, -18, -54, 32, 0, 36,
   -11, -19, -54, -120, -2, 60, -36, -10, 33, 44, -20, -42, 16, -100, 0, 45,
   8, -90, -28, 48, -36, -10, 12, -108, -30, 41, -3, 44, 16, 54, 32, 30,
   18, 41, -5, -144, 9, 66, -120, -14, -10, 6, -27, 60, 30, -108, -36, -78,
   4, 25, 6, -10, 30, -48, -48, 9, -9, 0, 66, -60, -20, 36, -42, 76,
   -9, -48, -40, -2, -72, -15, -1, -108, 3, -160, 66, 36, 14, -21, -28, 42,
   -15, -27, 0, -99, 23, -24, -18, -35, -24, -30, -24, -46, -48, 8, 55, -21,
   -4, 60, 72, -22, 2, 180, 23, -48, -18, 54, 5, 30, -55, 6, -54, 88,
   -6, -96, -2, 0, 0, -14, -52, 60, 6, 24, 90, -144, -20, 45, 4, -21,
   -24, 5, -45, -33, -26, -66, 75, -26, -30, -27, -32, 24, 21, 17, 26, 216,
   6, 42, 54, 34, 44, -144, -50, -26, -12, 8, 31, -18, 36, -10, -72, 32,
   -8, -18, -36, -64, 45, -10, 10, -108, -32, -7, -45, 70, -12, 144, 1, 0,
   -3, -2, 120, -51, 5, -8, 24, -44, -7, -165, 4, 72, -72, 78, -36, 54,
   18, -36, -57, -18, -12, 72, 40, 30, 36, 42, 27, -120, -20, -49, 120, 48,
   -11, -36, -10, 48, 21, -120, -24, 51, 0, -30, 36, -20, 30, 69, -66, 80,
   18, 32, -25, 180, 36, -35, -6, 4, 1, 198, 0, -15, -36, 51, -12, 45,
   -6, -108, 36, -56, 48, 36, -6, -16, 60, 7, 32, 48, -2, -92, 48, -125,
   -10, -27, 66, 66, 39, -28, -35, 192, -2, -42, 108, 41, 16, -135, -10, 25,
   9, -8, 10, -57, 20, -60, 72, 42, 14, 42, -48, 120, 24, 12, -23, -72,
   24, 19, -108, -4, 36, 0, 11, -1, -33, 75, -24, -54, 7, 64, -6, 80,
   5, -108, 6, 24, 66
  ]

/-- The coefficient prefix in increasing order, including the zero constant. -/
def a234446Prefix (n : ℕ) : ℤ := coefficients234446[n]?.getD 0

private structure MomentCell where
  last : ℕ
  logLo : ℕ
  logHi : ℕ
  terms : ℕ
  kernelLo : ℤ

private def momentCells : List MomentCell :=
  [⟨4, 8, 14, 900, 152925103533⟩,
   ⟨5, 13, 19, 661, 92337479305⟩,
   ⟨6, 18, 22, 521, 53537011834⟩,
   ⟨7, 21, 26, 429, 28223543911⟩,
   ⟨8, 25, 28, 364, 11206537923⟩,
   ⟨9, 27, 31, 316, -626609858⟩,
   ⟨10, 30, 33, 279, -9066518607⟩,
   ⟨12, 32, 36, 249, -20602661671⟩,
   ⟨14, 35, 39, 205, -26085188948⟩,
   ⟨16, 38, 42, 174, -28752465433⟩,
   ⟨18, 41, 44, 151, -29791677586⟩,
   ⟨20, 43, 47, 133, -29846359582⟩,
   ⟨24, 46, 50, 119, -30722179340⟩,
   ⟨28, 49, 53, 98, -28203299309⟩,
   ⟨32, 52, 56, 83, -25506017375⟩,
   ⟨36, 55, 58, 72, -22902975619⟩,
   ⟨40, 57, 60, 64, -20491048189⟩,
   ⟨50, 59, 65, 57, -18764859552⟩,
   ⟨60, 64, 69, 45, -13945009792⟩,
   ⟨70, 68, 72, 37, -10307439158⟩,
   ⟨80, 71, 74, 31, -7533493455⟩,
   ⟨90, 73, 77, 27, -5402519050⟩,
   ⟨100, 76, 79, 24, -3758551815⟩,
   ⟨120, 78, 82, 22, -2511971528⟩,
   ⟨140, 81, 85, 18, -755583620⟩,
   ⟨160, 84, 88, 15, 247319813⟩,
   ⟨180, 87, 90, 13, 770496247⟩,
   ⟨200, 89, 93, 12, 1052500762⟩,
   ⟨220, 92, 95, 11, 1183468893⟩,
   ⟨240, 94, 96, 10, 1220084375⟩,
   ⟨260, 95, 98, 9, 1199280818⟩,
   ⟨280, 97, 99, 8, 1144313034⟩,
   ⟨300, 98, 101, 7, 1070356184⟩,
   ⟨320, 100, 102, 7, 987239173⟩,
   ⟨340, 101, 103, 7, 901318104⟩,
   ⟨360, 102, 104, 6, 816605011⟩,
   ⟨380, 103, 105, 6, 735522668⟩,
   ⟨400, 104, 106, 6, 659479101⟩,
   ⟨420, 105, 107, 5, 589170948⟩,
   ⟨440, 106, 108, 5, 524853461⟩,
   ⟨460, 107, 109, 5, 466474756⟩,
   ⟨480, 108, 110, 5, 413808516⟩,
   ⟨500, 109, 111, 4, 366526879⟩]

private def polynomialLower (lo hi : ℤ) (terms : ℕ) : ℤ :=
  (roundedHorner scale lo hi (fun j ↦ a234446Prefix (j + 1)) 0 terms).1 - scale / 100

private def cellValid (first : ℕ) (cell : MomentCell) : Bool :=
  let lo := powerLo qBaseLo cell.last
  let hi := powerHi qBaseHi first
  let p := polynomialLower lo hi cell.terms
  decide (first ≤ cell.last ∧ cell.terms ≤ 900 ∧
    2 * powerHi logBaseHi cell.logLo ≤ (first : ℤ) * scale ∧
    (cell.last : ℤ) * scale ≤ 2 * powerLo logBaseLo cell.logHi ∧
    200 * hi * ((cell.terms : ℤ) + 2) ≤ 199 * scale * ((cell.terms : ℤ) + 1) ∧
    40000 * ((cell.terms : ℤ) + 1) * powerHi hi cell.terms ≤ scale ∧
    cell.kernelLo ≤ min (lo * p) (hi * p) / scale)

private def cellsValid (first : ℕ) : List MomentCell → Bool
  | [] => true
  | cell :: rest => cellValid first cell && cellsValid cell.last rest

private def logChoice (cell : MomentCell) : ℕ :=
  if 0 ≤ cell.kernelLo then cell.logLo else cell.logHi

private def cellScore (first : ℕ) (cell : MomentCell) : ℤ :=
  ((cell.last : ℤ) - (first : ℤ)) * cell.kernelLo * (logChoice cell : ℤ) ^ 4

private def cellsScore (first : ℕ) : List MomentCell → ℤ
  | [] => 0
  | cell :: rest => cellScore first cell + cellsScore cell.last rest

private def cellsEnd (first : ℕ) : List MomentCell → ℕ
  | [] => first
  | cell :: rest => cellsEnd cell.last rest

set_option maxRecDepth 100000 in
set_option maxHeartbeats 50000000 in
private theorem checkedCells : cellsValid 3 momentCells = true := by
  decide +kernel

private theorem checkedEnd : cellsEnd 3 momentCells = 500 := by decide

private theorem checkedScore : (1050 : ℤ) * (2 * scale * 20 ^ (4 : ℕ)) <
    cellsScore 3 momentCells := by decide

private theorem integral_lower {g : ℝ → ℝ} {a b c : ℝ} (hab : a ≤ b)
    (hg : IntegrableOn g (Ioc a b)) (h : ∀ t ∈ Ioc a b, c ≤ g t) :
    (b - a) * c ≤ ∫ t in Ioc a b, g t := by
  have h' := setIntegral_ge_of_const_le_real (μ := volume) measurableSet_Ioc
    (by simp [Real.volume_Ioc]) h hg
  simpa [measureReal_def, Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr hab), mul_comm]
    using h'

private noncomputable def scoreDenom : ℝ := 2 * (scale : ℝ) * 20 ^ (4 : ℕ)

private theorem scoreDenom_pos : 0 < scoreDenom := by norm_num [scoreDenom, scale]

private theorem cell_sound {a : ℕ → ℤ} (ha : ∀ n, |(a n : ℝ)| ≤ 2 * n)
    (hPrefix : ∀ n < 901, a n = a234446Prefix n) {K : ℝ → ℝ}
    (hFourier : ∀ t ≥ 1, K t = qConductor 234446 t * normalizedFourier a (qConductor 234446 t))
    {first : ℕ} {cell : MomentCell} (hFirst : 3 ≤ first) (hCell : cellValid first cell = true)
    {t : ℝ} (ht : t ∈ Ioc ((first : ℝ) / 2) ((cell.last : ℝ) / 2)) :
    (cell.kernelLo : ℝ) / (scale : ℝ) * ((logChoice cell : ℝ) / 20) ^ (4 : ℕ) ≤
      Real.log t ^ (4 : ℕ) * K t := by
  let lo := powerLo qBaseLo cell.last
  let hi := powerHi qBaseHi first
  let p := polynomialLower lo hi cell.terms
  let q := qConductor 234446 t
  let B := (hi : ℝ) / (scale : ℝ)
  have hs : 0 < (scale : ℝ) := by norm_num [scale]
  have hOne : 1 ≤ t := by
    have hFirst' : (3 : ℝ) ≤ (first : ℝ) := by exact_mod_cast hFirst
    linarith only [hFirst', ht.1]
  have hq : 0 ≤ q := (q_pos t).le
  have ⟨hqlo, hqhi⟩ := q_range ht.1.le ht.2
  have hqB : q ≤ B := (le_div_iff₀ hs).mpr (by simpa only [mul_comm] using hqhi)
  have hB : 0 ≤ B := hq.trans hqB
  simp only [cellValid, decide_eq_true_eq] at hCell
  obtain ⟨_, hTerms, hLogLo, hLogHi, hRatio, hRem, hCellLo⟩ := hCell
  have hLog := log_range (zero_lt_one.trans_le hOne) ht.1.le ht.2 hLogLo hLogHi
  have hRatio' : B * ((cell.terms : ℝ) + 2) ≤ (199 / 200 : ℝ) * ((cell.terms : ℝ) + 1) := by
    have h : (200 : ℝ) * (hi : ℝ) * ((cell.terms : ℝ) + 2) ≤
        199 * (scale : ℝ) * ((cell.terms : ℝ) + 1) := by exact_mod_cast hRatio
    norm_num [B, scale] at h ⊢
    nlinarith only [h]
  have hRem' : 400 * ((cell.terms : ℝ) + 1) * B ^ cell.terms ≤ 1 / 100 := by
    have hBase : (scale : ℝ) * B ≤ (hi : ℝ) := by
      dsimp [B]
      rw [mul_div_cancel₀ _ hs.ne']
    have hPower := powerHi_sound hB hBase cell.terms
    have hProd := mul_le_mul_of_nonneg_left hPower
      (show 0 ≤ (400 : ℝ) * ((cell.terms : ℝ) + 1) by positivity)
    have h : (40000 : ℝ) * ((cell.terms : ℝ) + 1) * (powerHi hi cell.terms : ℝ) ≤
        (scale : ℝ) := by exact_mod_cast hRem
    norm_num [scale] at h hProd ⊢
    nlinarith only [h, hProd]
  have hTail := (fourier_truncation_error ha hq hqB cell.terms hRatio').trans hRem'
  have hPoly := (roundedHorner_sound (by decide : 0 < scale) hq hqlo hqhi
    (fun j ↦ a234446Prefix (j + 1)) 0 cell.terms).1
  have hSum : (∑ j ∈ range cell.terms, (a234446Prefix (j + 1) : ℝ) * q ^ j) =
      ∑ j ∈ range cell.terms, (a (j + 1) : ℝ) * q ^ j := by
    apply sum_congr rfl
    intro j hj
    have hj' := mem_range.mp hj
    rw [hPrefix (j + 1) (by omega)]
  rw [hornerValue_eq_sum] at hPoly
  simp only [zero_add] at hPoly
  rw [hSum] at hPoly
  have hP : (p : ℝ) ≤ (scale : ℝ) * normalizedFourier a q := by
    have h := mul_le_mul_of_nonneg_left (abs_le.mp hTail).1 hs.le
    change (((roundedHorner scale lo hi (fun j ↦ a234446Prefix (j + 1)) 0 cell.terms).1 -
      scale / 100 : ℤ) : ℝ) ≤ _
    push_cast
    rw [show ((scale / 100 : ℤ) : ℝ) = (scale : ℝ) / 100 by norm_num [scale]]
    change ((roundedHorner scale lo hi (fun j ↦ a234446Prefix (j + 1)) 0 cell.terms).1 : ℝ) ≤ _
      at hPoly
    norm_num [scale] at h hPoly ⊢
    linarith only [h, hPoly]
  have hMin : (min (lo * p) (hi * p) : ℤ) ≤ ((scale : ℝ) * q) * (p : ℝ) := by
    push_cast
    by_cases hp : 0 ≤ (p : ℝ)
    · exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_right hqlo hp)
    · exact (min_le_right _ _).trans (mul_le_mul_of_nonpos_right hqhi (le_of_not_ge hp))
  have hChecked : (cell.kernelLo : ℝ) ≤ ((min (lo * p) (hi * p) / scale : ℤ) : ℝ) := by
    exact_mod_cast hCellLo
  have hRound := (le_div_iff₀ hs).mp (hChecked.trans (roundingDown _))
  have hProd := mul_le_mul_of_nonneg_left hP (show 0 ≤ (scale : ℝ) * q by positivity)
  have hK : (cell.kernelLo : ℝ) / (scale : ℝ) ≤ K t := by
    rw [hFourier t hOne]
    apply (div_le_iff₀ hs).mpr
    apply le_of_mul_le_mul_right _ hs
    convert hRound.trans (hMin.trans hProd) using 1; ring
  have hLogNonneg : 0 ≤ Real.log t := Real.log_nonneg hOne
  calc
    _ ≤ ((cell.kernelLo : ℝ) / (scale : ℝ)) * Real.log t ^ (4 : ℕ) := by
      by_cases hsign : 0 ≤ cell.kernelLo
      · have hp : 0 ≤ (cell.kernelLo : ℝ) := by exact_mod_cast hsign
        rw [show logChoice cell = cell.logLo by simp [logChoice, hsign]]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hLog.1 _) (div_nonneg hp hs.le)
      · have hp : (cell.kernelLo : ℝ) ≤ 0 := by exact_mod_cast le_of_not_ge hsign
        rw [show logChoice cell = cell.logHi by simp [logChoice, hsign]]
        exact mul_le_mul_of_nonpos_left (pow_le_pow_left₀ hLogNonneg hLog.2 _) (div_nonpos_of_nonpos_of_nonneg hp hs.le)
    _ ≤ _ := by
      rw [mul_comm ((cell.kernelLo : ℝ) / (scale : ℝ))]
      exact mul_le_mul_of_nonneg_left hK (by positivity)

private theorem cells_sound {a : ℕ → ℤ} (ha : ∀ n, |(a n : ℝ)| ≤ 2 * n)
    (hPrefix : ∀ n < 901, a n = a234446Prefix n) {K : ℝ → ℝ}
    (hFourier : ∀ t ≥ 1, K t = qConductor 234446 t * normalizedFourier a (qConductor 234446 t))
    (hInt : IntegrableOn (fun t ↦ Real.log t ^ (4 : ℕ) * K t) (Ioi 1))
    (cells : List MomentCell) {first : ℕ} (hFirst : 3 ≤ first) (hValid : cellsValid first cells = true) :
    first ≤ cellsEnd first cells ∧ (cellsScore first cells : ℝ) / scoreDenom ≤
      ∫ t in Ioc ((first : ℝ) / 2) ((cellsEnd first cells : ℝ) / 2), Real.log t ^ (4 : ℕ) * K t := by
  induction cells generalizing first with
  | nil => simp [cellsEnd, cellsScore]
  | cons c rest ih =>
    obtain ⟨hc, hRest⟩ := Bool.and_eq_true_iff.mp hValid
    have hOrder : first ≤ c.last := by
      simp only [cellValid, decide_eq_true_eq] at hc
      exact hc.1
    have hRestFirst := hFirst.trans hOrder
    obtain ⟨hEnd, hRestIntegral⟩ := ih hRestFirst hRest
    refine ⟨hOrder.trans hEnd, ?_⟩
    have hLo : (1 : ℝ) ≤ (first : ℝ) / 2 := by
      have h : (3 : ℝ) ≤ first := by exact_mod_cast hFirst
      linarith
    have hOrderR : (first : ℝ) / 2 ≤ (c.last : ℝ) / 2 := by
      exact div_le_div_of_nonneg_right (by exact_mod_cast hOrder) (by norm_num)
    have hEndR : (c.last : ℝ) / 2 ≤ (cellsEnd c.last rest : ℝ) / 2 := by
      exact div_le_div_of_nonneg_right (by exact_mod_cast hEnd) (by norm_num)
    have hIntCell := hInt.mono_set (show Ioc ((first : ℝ) / 2) ((c.last : ℝ) / 2) ⊆ Ioi 1
      from Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi hLo))
    have hIntRest := hInt.mono_set
      (show Ioc ((c.last : ℝ) / 2) ((cellsEnd c.last rest : ℝ) / 2) ⊆ Ioi 1
        from Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi (hLo.trans hOrderR)))
    have hFirstInt := integral_lower hOrderR hIntCell
      (fun t ht ↦ cell_sound ha hPrefix hFourier hFirst hc ht)
    have hScore : (cellScore first c : ℝ) / scoreDenom =
        ((c.last : ℝ) / 2 - (first : ℝ) / 2) *
          ((c.kernelLo : ℝ) / (scale : ℝ) * ((logChoice c : ℝ) / 20) ^ (4 : ℕ)) := by
      simp only [cellScore, Int.cast_mul, Int.cast_sub, Int.cast_pow, Int.cast_natCast]
      norm_num [scoreDenom, scale]
      ring
    simp only [cellsEnd, cellsScore, Int.cast_add, add_div]
    rw [hScore, ← Ioc_union_Ioc_eq_Ioc hOrderR hEndR,
      setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc hIntCell hIntRest]
    exact add_le_add hFirstInt hRestIntegral

private theorem envelope_sum {B : ℝ} (hB₀ : 0 ≤ B) (hB₁ : B < 1) :
    HasSum (envelope B) (2 / (1 - B) ^ 2) := by
  have hNorm : ‖B‖ < 1 := by simpa [Real.norm_eq_abs, abs_of_nonneg hB₀] using hB₁
  have h := (hasSum_choose_mul_geometric_of_norm_lt_one 1 hNorm).mul_left (2 : ℝ)
  rw [show (2 : ℝ) / (1 - B) ^ 2 = 2 * (1 / (1 - B) ^ 2) by
    rw [div_eq_mul_inv, one_div]]
  change HasSum (fun j : ℕ ↦ 2 * ((j : ℝ) + 1) * B ^ j) _
  simpa only [Nat.choose_one_right, Nat.cast_add, Nat.cast_one,
    show (1 + 1 : ℕ) = 2 by decide, mul_assoc] using h

private theorem first_q_bound {t : ℝ} (ht : 1 ≤ t) : qConductor 234446 t ≤ 79 / 80 := by
  have h := (q_range (a := 2) (b := 2) (t := 1) (by norm_num) (by norm_num)).2
  have h' : (80 : ℤ) * powerHi qBaseHi 2 ≤ 79 * scale := by decide
  have h'' : (80 : ℝ) * (powerHi qBaseHi 2 : ℝ) ≤ 79 * (scale : ℝ) := by exact_mod_cast h'
  apply (q_antitone ht).trans
  norm_num [scale] at h h'' ⊢
  linarith only [h, h'']

set_option maxRecDepth 100000 in
private theorem last_q_check : (10 : ℤ) * powerHi qBaseHi 500 ≤ scale := by decide +kernel

private theorem last_q_bound {t : ℝ} (ht : 250 ≤ t) : qConductor 234446 t ≤ 1 / 10 := by
  have h := (q_range (a := 500) (b := 500) (t := 250) (by norm_num) (by norm_num)).2
  have h' : (10 : ℝ) * (powerHi qBaseHi 500 : ℝ) ≤ (scale : ℝ) := by exact_mod_cast last_q_check
  apply (q_antitone ht).trans
  norm_num [scale] at h h' ⊢
  linarith only [h, h']

private theorem first_kernel_bound {a : ℕ → ℤ} (ha : ∀ n, |(a n : ℝ)| ≤ 2 * n)
    {q : ℝ} (hq₀ : 0 ≤ q) (hq₁ : q ≤ (79 / 80 : ℝ)) :
    |q * normalizedFourier a q| ≤ 12800 := by
  have hEnv := envelope_sum (B := 79 / 80) (by norm_num) (by norm_num)
  have hBound := coeff_le_envelope ha hq₀ hq₁
  have hNorm := hEnv.summable.of_nonneg_of_le (fun j ↦ norm_nonneg _) hBound
  have hSum := hNorm.tsum_le_tsum hBound hEnv.summable
  rw [hEnv.tsum_eq] at hSum
  have hValue : |normalizedFourier a q| ≤ 12800 := by
    rw [← Real.norm_eq_abs, normalizedFourier]
    exact (norm_tsum_le_tsum_norm hNorm).trans (hSum.trans (by norm_num))
  rw [abs_mul, abs_of_nonneg hq₀]
  calc
    _ ≤ 1 * |normalizedFourier a q| := by
      exact mul_le_mul_of_nonneg_right (hq₁.trans (by norm_num)) (abs_nonneg _)
    _ ≤ _ := by rw [one_mul]; exact hValue

private theorem last_kernel_nonnegative {a : ℕ → ℤ} (ha : ∀ n, |(a n : ℝ)| ≤ 2 * n)
    (hOne : a 1 = 1) {q : ℝ} (hq₀ : 0 ≤ q) (hq₁ : q ≤ (1 / 10 : ℝ)) :
    0 ≤ q * normalizedFourier a q := by
  let u : ℕ → ℝ := fun j ↦ (a (j + 1) : ℝ) * q ^ j
  have hEnv := envelope_sum (B := 1 / 10) (by norm_num) (by norm_num)
  have hEnvTail := (summable_nat_add_iff 1).mpr hEnv.summable
  have hBound (j : ℕ) : ‖u (j + 1)‖ ≤ envelope (1 / 10) (j + 1) :=
    coeff_le_envelope ha hq₀ hq₁ (j + 1)
  have hNorm := hEnvTail.of_nonneg_of_le (fun j ↦ norm_nonneg _) hBound
  have hSeries : Summable u := (summable_nat_add_iff 1).mp (hEnvTail.of_norm_bounded hBound)
  have hEnvSize : (∑' j : ℕ, envelope (1 / 10 : ℝ) (j + 1)) = 38 / 81 := by
    have h := hEnv.summable.tsum_eq_zero_add
    rw [hEnv.tsum_eq] at h
    norm_num [envelope] at h ⊢
    linarith only [h]
  have hTail := hNorm.tsum_le_tsum hBound hEnvTail
  rw [hEnvSize] at hTail
  have hSize := (norm_tsum_le_tsum_norm hNorm).trans hTail
  apply mul_nonneg hq₀
  change 0 ≤ ∑' j, u j
  rw [hSeries.tsum_eq_zero_add]
  have hStart : u 0 = 1 := by simp [u, hOne]
  rw [hStart]
  rw [Real.norm_eq_abs] at hSize
  linarith only [(abs_le.mp hSize).1]

set_option maxRecDepth 100000 in
private theorem first_coefficient : a234446Prefix 1 = 1 := by decide +kernel

/-- The exact Fourier data and a uniform coefficient bound certify a strictly
positive quartic moment. The lower bound is in the unnormalized Mellin units. -/
theorem fourth_moment234446_gt_650 {a : ℕ → ℤ} (ha : ∀ n, |(a n : ℝ)| ≤ 2 * n)
    (hPrefix : ∀ n < 901, a n = a234446Prefix n) {K : ℝ → ℝ}
    (hFourier : ∀ t ≥ 1, K t = qConductor 234446 t * normalizedFourier a (qConductor 234446 t))
    (hInt : IntegrableOn (fun t ↦ Real.log t ^ (4 : ℕ) * K t) (Ioi 1)) :
    650 < ∫ t in Ioi (1 : ℝ), Real.log t ^ (4 : ℕ) * K t := by
  let g (t : ℝ) := Real.log t ^ (4 : ℕ) * K t
  have hInt₁ : IntegrableOn g (Ioc 1 (3 / 2)) := hInt.mono_set Ioc_subset_Ioi_self
  have hInt₂ : IntegrableOn g (Ioc (3 / 2) 250) :=
    hInt.mono_set (Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi (by norm_num)))
  have hInt₃ : IntegrableOn g (Ioi 250) := hInt.mono_set (Ioi_subset_Ioi (by norm_num))
  have hFirst : (-400 : ℝ) ≤ ∫ t in Ioc (1 : ℝ) (3 / 2), g t := by
    have h := integral_lower (show (1 : ℝ) ≤ 3 / 2 by norm_num) hInt₁ (c := -800) ?_
    · norm_num at h; exact h
    · intro t ht
      have htLog := Real.log_le_sub_one_of_pos (zero_lt_one.trans ht.1)
      have hLog : Real.log t ≤ 1 / 2 := by linarith only [htLog, ht.2]
      have hPow : Real.log t ^ (4 : ℕ) ≤ 1 / 16 := by
        exact (pow_le_pow_left₀ (Real.log_nonneg ht.1.le) hLog _).trans (by norm_num)
      have hAbs : |K t| ≤ 12800 := by
        rw [hFourier t ht.1.le]
        exact first_kernel_bound ha (q_pos t).le (first_q_bound ht.1.le)
      calc
        (-800 : ℝ) = -12800 * (1 / 16) := by norm_num
        _ ≤ -12800 * Real.log t ^ (4 : ℕ) := mul_le_mul_of_nonpos_left hPow (by norm_num)
        _ ≤ g t := by
          dsimp [g]
          rw [mul_comm (-12800 : ℝ)]
          exact mul_le_mul_of_nonneg_left (abs_le.mp hAbs).1 (by positivity)
  have hMiddle : (1050 : ℝ) < ∫ t in Ioc (3 / 2 : ℝ) 250, g t := by
    have hBounds := (cells_sound ha hPrefix hFourier hInt momentCells (by decide) checkedCells).2
    rw [checkedEnd] at hBounds
    have hScore : (1050 : ℝ) < (cellsScore 3 momentCells : ℝ) / scoreDenom := by
      apply (lt_div_iff₀ scoreDenom_pos).mpr
      unfold scoreDenom
      exact_mod_cast checkedScore
    exact hScore.trans_le (by simpa only [Nat.cast_ofNat, show (500 : ℝ) / 2 = 250 by norm_num]
      using hBounds)
  have hLast : 0 ≤ ∫ t in Ioi (250 : ℝ), g t := by
    apply setIntegral_nonneg measurableSet_Ioi
    intro t ht
    dsimp [g]
    have ht' : (250 : ℝ) < t := ht
    have hOne : a 1 = 1 := (hPrefix 1 (by decide)).trans first_coefficient
    rw [hFourier t (by linarith)]
    exact mul_nonneg (by positivity) (last_kernel_nonnegative ha hOne (q_pos t).le (last_q_bound ht'.le))
  have hSplit : (∫ t in Ioi (1 : ℝ), g t) =
      (∫ t in Ioc (1 : ℝ) (3 / 2), g t) + (∫ t in Ioc (3 / 2 : ℝ) 250, g t) +
        ∫ t in Ioi (250 : ℝ), g t := by
    have hJoin : (∫ t in Ioc (1 : ℝ) 250, g t) =
        (∫ t in Ioc (1 : ℝ) (3 / 2), g t) + ∫ t in Ioc (3 / 2 : ℝ) 250, g t := by
      rw [← Ioc_union_Ioc_eq_Ioc (show (1 : ℝ) ≤ 3 / 2 by norm_num) (show (3 / 2 : ℝ) ≤ 250 by norm_num)]
      exact setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc hInt₁ hInt₂
    rw [← hJoin]
    have hInt₁₂ := hInt.mono_set (show Ioc (1 : ℝ) 250 ⊆ Ioi 1 from Ioc_subset_Ioi_self)
    rw [← setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi hInt₁₂ hInt₃,
      Ioc_union_Ioi_eq_Ioi (show (1 : ℝ) ≤ 250 by norm_num)]
  change 650 < ∫ t in Ioi (1 : ℝ), g t
  linarith only [hFirst, hMiddle, hLast, hSplit]

private theorem quartic_integrable {P : WeakFEPair ℂ} (hP : IsStrongFEPair P) :
    IntegrableOn (fun t ↦ Real.log t ^ (4 : ℕ) • P.f t) (Ioi 1) := by
  let F (t : ℝ) : ℂ := Real.log t ^ (4 : ℕ) • P.f t
  have hLogTop : (fun t : ℝ ↦ Real.log t ^ (4 : ℕ)) =O[atTop] fun t ↦ t ^ (1 : ℝ) := by
    simp only [Real.rpow_one]
    exact (Real.isLittleO_pow_log_id_atTop (n := 4)).isBigO
  have hLogZero : (fun t : ℝ ↦ Real.log t ^ (4 : ℕ)) =O[𝓝[>] (0 : ℝ)]
      fun t ↦ t ^ (-1 : ℝ) := by
    rw [← isBigO_norm_left]
    simpa only [Real.norm_eq_abs, abs_pow, Real.rpow_natCast] using
      (isLittleO_abs_log_rpow_rpow_nhdsGT_zero ((4 : ℕ) : ℝ) (by norm_num : (-1 : ℝ) < 0)).isBigO
  have hTop : F =O[atTop] fun t ↦ t ^ (-2 : ℝ) := by
    refine (hLogTop.smul (hP.hf_top (-3))).congr' (EventuallyEq.rfl) ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    rw [smul_eq_mul, ← Real.rpow_add ht, show (1 : ℝ) + (-3) = -2 by norm_num]
  have hZero : F =O[𝓝[>] (0 : ℝ)] fun _ ↦ (1 : ℝ) := by
    refine (hLogZero.smul (hP.hf_zero 1)).congr' (EventuallyEq.rfl) ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    rw [smul_eq_mul, ← Real.rpow_add ht, show (-1 : ℝ) + 1 = 0 by norm_num, Real.rpow_zero]
  have hLoc : LocallyIntegrableOn F (Ioi 0) :=
    P.hf_int.continuousOn_smul isOpen_Ioi.isLocallyClosed
      ((Real.continuousOn_log.mono (subset_compl_singleton_iff.mpr self_notMem_Ioi)).pow 4)
  have hM := mellinConvergent_of_isBigO_rpow (s := (1 : ℂ)) (a := (2 : ℝ)) (b := 0)
    hLoc hTop (by norm_num) (by simpa using hZero) (by norm_num)
  have hInt : IntegrableOn F (Ioi 0) := by simpa [MellinConvergent] using hM
  exact hInt.mono_set (Ioi_subset_Ioi zero_le_one)

/-- The real part of the fourth derivative of the completed L-function exceeds
1300 when the Fourier model has the certified data and the even symmetry. -/
theorem completed_fourth_derivative234446_gt_1300 {P : WeakFEPair ℂ} (hP : IsStrongFEPair P)
    (hk : P.k = 2) (hSelf : P.g = P.f) (hSign : P.ε = 1)
    {a : ℕ → ℤ} (ha : ∀ n, |(a n : ℝ)| ≤ 2 * n) (hPrefix : ∀ n < 901, a n = a234446Prefix n)
    (hFourier : ∀ t ≥ 1,
      (P.f t).re = qConductor 234446 t * normalizedFourier a (qConductor 234446 t)) :
    1300 < (iteratedDeriv (4 : ℕ) P.Λ 1).re := by
  have hInt := quartic_integrable hP
  have hIntReal := hInt.re
  change IntegrableOn (fun t ↦ (Real.log t ^ (4 : ℕ) • P.f t).re) (Ioi 1) at hIntReal
  simp only [Complex.smul_re, smul_eq_mul] at hIntReal
  have hBound := fourth_moment234446_gt_650 ha hPrefix hFourier hIntReal
  have hReal := Complex.reCLM.integral_comp_comm hInt
  simp only [Complex.reCLM_apply, Complex.smul_re, smul_eq_mul] at hReal
  rw [central_derivative_eq_tail_logMoment hP hk hSelf, hSign]
  have hTwo : 1 + (1 : ℂ) * (-1 : ℂ) ^ (4 : ℕ) = 2 := by norm_num
  rw [hTwo, Complex.mul_re]
  rw [show (2 : ℂ).re = 2 by norm_num, show (2 : ℂ).im = 0 by norm_num,
    zero_mul, sub_zero, ← hReal]
  linarith only [hBound]

/-- The curve with LMFDB label 234446.a1. -/
def curve234446 : WeierstrassCurve.Affine ℚ := ⟨1, -1, 0, -79, 289⟩

instance : curve234446.IsElliptic :=
  ⟨isUnit_iff_ne_zero.mpr (by
    norm_num [curve234446, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈])⟩

/-- For this even-sign rank-four model, the remaining analytic equality in
weak BSD is the vanishing of the explicitly specified quadratic moment. -/
theorem weakBSD234446_iff_quadratic_moment
    (f : CuspForm ((CongruenceSubgroup.Gamma0 234446).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2)
    (hRank : Module.finrank ℤ curve234446.Point = 4)
    (hSum : ∀ s : ℂ, 3 / 2 < s.re → LSeriesSummable (fun n ↦ (curve234446.LFunction n : ℂ)) s)
    (hCoeff : ∀ n : ℕ, 1 ≤ n → (qExpansion 1 f).coeff n = (curve234446.LFunction n : ℂ))
    (hEigen : (f : ℍ → ℂ) ∣[(2 : ℤ)] frickeMatrix 234446 (by decide) = (-1 : ℂ) • (f : ℍ → ℂ))
    (hBound : ∀ n : ℕ, |(curve234446.LFunction n : ℝ)| ≤ 2 * n)
    (hPrefix : ∀ n < 901, curve234446.LFunction n = a234446Prefix n)
    (hRankZero : ∀ L : ℂ → ℂ, HasseWeil.HasMeromorphicContinuation curve234446 L →
      meromorphicOrderAt L 1 = 0 → Module.finrank ℤ curve234446.Point = 0) :
    WeierstrassCurve.Affine.NumberField.WeakBSD curve234446 ↔
      (∫ t in Ioi (1 : ℝ), Real.log t ^ (2 : ℕ) * (qConductor 234446 t *
        normalizedFourier (fun n ↦ curve234446.LFunction n) (qConductor 234446 t))) = 0 := by
  let a (n : ℕ) := curve234446.LFunction n
  have hFricke (t : ℝ) (ht : 0 < t) :
      f (ofComplex (I * ↑((Real.sqrt (234446 : ℝ))⁻¹ * (1 / t)))) =
        ((1 : ℂ) * (t : ℂ) ^ 2) * f (ofComplex (I * ↑((Real.sqrt (234446 : ℝ))⁻¹ * t))) := by
    simpa using fricke_imaginary_axis 234446 (by decide) f (-1) hEigen ht
  obtain ⟨P, hP, hk, hSelf, hAgree, hReal, hSign, hKernel⟩ :=
    real_selfDual_mellin_of_cuspForm curve234446 234446 (by decide) f 1 (by norm_num)
      hSum hCoeff hFricke
  have hFourier (t : ℝ) (ht : 1 ≤ t) :
      (P.f t).re = qConductor 234446 t * normalizedFourier a (qConductor 234446 t) := by
    rw [hKernel]
    exact normalizedFourier_of_cuspForm_coefficients 234446 f a hCoeff t (zero_lt_one.trans_le ht)
  have hD4 := completed_fourth_derivative234446_gt_1300 hP hk hSelf hSign hBound hPrefix hFourier
  have hM4 : (∫ t in Ioi (1 : ℝ), Real.log t ^ (4 : ℕ) • P.f t) ≠ 0 := by
    intro h
    rw [central_derivative_eq_tail_logMoment hP hk hSelf, h, mul_zero, Complex.zero_re] at hD4
    norm_num at hD4
  rw [rank_four_weakBSD_iff_quadratic_and_quartic_moments curve234446 234446
    hP hk hSelf hAgree hRank hSign hRankZero, and_iff_left hM4]
  let G (t : ℝ) := Real.log t ^ (2 : ℕ) * (qConductor 234446 t * normalizedFourier a (qConductor 234446 t))
  have hMoment : (∫ t in Ioi (1 : ℝ), Real.log t ^ (2 : ℕ) • P.f t) =
      Complex.ofReal (∫ t in Ioi (1 : ℝ), G t) := by
    rw [← integral_complex_ofReal]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    apply Complex.ext
    · simp only [Complex.smul_re, smul_eq_mul, Complex.ofReal_re, hFourier t ht.le, G]
    · simp only [Complex.smul_im, hReal t (zero_lt_one.trans ht), smul_zero, Complex.ofReal_im]
  rw [hMoment, Complex.ofReal_eq_zero]

end LeftToSolve.BSD

#print axioms LeftToSolve.BSD.fourth_moment234446_gt_650
#print axioms LeftToSolve.BSD.completed_fourth_derivative234446_gt_1300
#print axioms LeftToSolve.BSD.weakBSD234446_iff_quadratic_moment
