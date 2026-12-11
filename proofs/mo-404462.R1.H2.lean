import OMAReductions.R_mo_404462_R1
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.PSeries
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

namespace MO404462Numeric
open Real
noncomputable section

def weight : ℝ := (2/3) + (14949/10000)*(2/3)^2 + (4821/2500)*(2/3)^3 +
  (407/250)*(2/3)^4 + (6393/5000)*(2/3)^5

def eulerPoly (x : ℝ) : ℝ :=
  1 + (14949/10000)*x + (4821/5000)*x^2 + (407/1500)*x^3 + (6393/120000)*x^4

def primePart (p : ℕ) (x : ℝ) : ℝ :=
  8 * (3*x) * (eulerPoly (3*x)/(p:ℝ)^6 + eulerPoly (6*x)/(p:ℝ)^12 +
    eulerPoly (9*x)/(p:ℝ)^18)

private theorem primePart_mono (p : ℕ) {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    primePart p x ≤ primePart p y := by
  have hy : 0 ≤ y := hx.trans hxy
  unfold primePart eulerPoly
  gcongr

private theorem log163_upper : log 163 < 5.09376 := by
  have h := Real.log_div_le_sum_range_add (x := (35/291 : ℝ))
    (by norm_num) (by norm_num) 4
  have hr : (1 + (35/291 : ℝ)) / (1 - 35/291) = 163/128 := by norm_num
  rw [hr, Real.log_div (by norm_num) (by norm_num)] at h
  norm_num [Finset.sum_range_succ] at h
  have h128 : Real.log 128 = 7 * Real.log 2 := by
    rw [show (128:ℝ) = 2^7 by norm_num, Real.log_pow]
    norm_num
  rw [h128] at h
  linarith [Real.log_two_lt_d9]

private theorem logPi_lower : 1.14472 < log π := by
  have h := Real.sum_range_le_log_div (x := (141592/6141592 : ℝ))
    (by norm_num) (by norm_num) 2
  have hr : (1 + (141592/6141592 : ℝ))/(1-141592/6141592) = 3.141592/3 := by norm_num
  rw [hr, Real.log_div (by norm_num) (by norm_num)] at h
  norm_num [Finset.sum_range_succ] at h
  have hp : Real.log 3.141592 < Real.log π :=
    Real.strictMonoOn_log (by norm_num) (by simpa using Real.pi_pos) Real.pi_gt_d6
  linarith [Real.log_three_gt_d9]

set_option maxHeartbeats 3000000 in
private theorem gamma_lower : 0.573 < Real.eulerMascheroniConstant := by
  have h := Real.eulerMascheroniSeq_lt_eulerMascheroniConstant 128
  unfold Real.eulerMascheroniSeq at h
  have hH : (5.4331 : ℝ) < (harmonic 128 : ℚ) := by
    norm_num [harmonic, Finset.sum_range_succ]
  have h129 : Real.log (128 + 1 : ℝ) ≤ 7 * Real.log 2 + 1/128 := by
    rw [show (128 + 1 : ℝ) = (2^7)*(129/128) by norm_num,
      Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    have hl := Real.log_le_sub_one_of_pos (x := (129/128 : ℝ)) (by norm_num)
    linarith
  have h128' : (((128 : ℕ) : ℝ) + 1) = (128 + 1 : ℝ) := by norm_num
  rw [h128'] at h
  norm_num at h h129
  linarith only [h, hH, h129, Real.log_two_lt_d9]

def zetaInteger (r : ℕ) : ℝ := ∑' n : ℕ, 1 / (n:ℝ)^r

private theorem zetaInteger_ge_partial (r N : ℕ) (hr : 1 < r) :
    (∑ n ∈ Finset.range N, 1/(n:ℝ)^r) ≤ zetaInteger r := by
  exact Summable.sum_le_tsum _ (fun i _ => by positivity)
    (summable_one_div_nat_pow.mpr hr)

private theorem zetaThree_lower : (1.2012:ℝ) ≤ zetaInteger 3 := by
  refine le_trans ?_ (zetaInteger_ge_partial 3 25 (by decide))
  norm_num [Finset.sum_range_succ]

private theorem zetaFive_lower : (1.0368:ℝ) ≤ zetaInteger 5 := by
  refine le_trans ?_ (zetaInteger_ge_partial 5 9 (by decide))
  norm_num [Finset.sum_range_succ]

def arch : ℝ :=
  (3/2 + 8*log 163 + 12*(1-eulerMascheroniConstant-log 2-log π)) +
  (14949/10000)*(5/4-12*(π^2/6-1)) +
  (4821/2500)*(9/8-12*(zetaInteger 3-1)) +
  (407/250)*(17/16-12*(π^4/90-1)) +
  (6393/5000)*(33/32-12*(zetaInteger 5-1))

theorem numeric_lt_four :
    arch - primePart 2 (log 2) - primePart 3 (log 3) < 4*weight := by
  have hpi2 : (3.141592:ℝ)^2 ≤ π^2 :=
    pow_le_pow_left₀ (by norm_num) Real.pi_gt_d6.le 2
  have hpi4 : (3.141592:ℝ)^4 ≤ π^4 :=
    pow_le_pow_left₀ (by norm_num) Real.pi_gt_d6.le 4
  have hl2 : (0.693147:ℝ) < log 2 := (by norm_num : (0.693147:ℝ) < 0.6931471803).trans log_two_gt_d9
  have hl3 : (1.098612:ℝ) < log 3 := (by norm_num : (1.098612:ℝ) < 1.0986122885).trans log_three_gt_d9
  have he2 : (3.29:ℝ) ≤ primePart 2 (log 2) :=
    le_trans (by norm_num [primePart, eulerPoly]) (primePart_mono 2 (x := 0.693147) (by norm_num) hl2.le)
  have he3 : (1.18:ℝ) ≤ primePart 3 (log 3) :=
    le_trans (by norm_num [primePart, eulerPoly]) (primePart_mono 3 (x := 1.098612) (by norm_num) hl3.le)
  unfold arch weight
  linarith only [log163_upper, logPi_lower, gamma_lower, hl2, hpi2, hpi4,
    zetaThree_lower, zetaFive_lower, he2, he3]

theorem order_lt_four (m : ℕ) (h : (m:ℝ)*weight ≤
    arch - primePart 2 (log 2) - primePart 3 (log 3)) : m < 4 := by
  have hw : 0 < weight := by norm_num [weight]
  have hr : (m:ℝ) < 4 := lt_of_mul_lt_mul_right (h.trans_lt numeric_lt_four) hw.le
  exact_mod_cast hr


end
end MO404462Numeric

theorem OMA.solution : OMA.R_mo_404462_R1.H2 :=
  MO404462Numeric.order_lt_four
