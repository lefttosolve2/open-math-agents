import OMAStatements.S_oeis_a290408
import Mathlib

open Real
open Complex (I)

namespace A290408

/-- Write the fixed point in polar coordinates about the point -i. -/
private theorem core (z : ℂ) (hz : (I + z) ^ (-I) = z) (h1 : 1 < z.re) :
    ∃ t : ℝ, 0 < t ∧ t < π / 2 ∧ exp t * sin t = 1 / 2 ∧
      z.re = exp t * cos t ∧ z.im = -(exp t * sin t) := by
  generalize hw : I + z = w at hz
  have hr : w.re = z.re := by simp [← hw]
  have hi : w.im = 1 + z.im := by simp [← hw]
  have hn : 1 < ‖w‖ := by linarith [Complex.re_le_norm w]
  rw [Complex.cpow_def_of_ne_zero (norm_pos_iff.mp (by linarith : 0 < ‖w‖))] at hz
  let a := Complex.arg w
  let b := log ‖w‖
  have hR : z.re = exp a * cos b := by rw [← hz]; simp [Complex.exp_re, Complex.log_re, Complex.log_im, a, b]
  have hI : z.im = -(exp a * sin b) := by rw [← hz]; simp [Complex.exp_im, Complex.log_re, Complex.log_im, a, b]
  have hzNorm : ‖z‖ = exp a := by rw [← hz]; simp [Complex.norm_exp, Complex.log_im, a]
  have ha : 0 < a := one_lt_exp_iff.mp (by linarith [Complex.re_le_norm z])
  have hb : 0 < b := log_pos hn
  have hap : a < π / 2 := Complex.arg_lt_pi_div_two_iff.mpr (.inl (by linarith))
  have e : exp b = ‖w‖ := exp_log (by linarith)
  have R : exp b * cos a = z.re := by rw [e, Complex.norm_mul_cos_arg, hr]
  have J : exp b * sin a = 1 + z.im := by rw [e, Complex.norm_mul_sin_arg, hi]
  have hbp : b < π := by
    have bound := norm_add_le I z
    rw [hw, Complex.norm_I, hzNorm, ← e] at bound
    have : b < a + 1 := by
      apply exp_lt_exp.mp
      rw [exp_add]
      nlinarith [one_lt_exp_iff.mpr ha, add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0),
        mul_pos (exp_pos a) (sub_pos.mpr (add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)))]
    linarith [pi_gt_three]
  have cross {x y : ℝ} (hx : 0 ≤ x) (hy : y ≤ π) (hc : 0 < cos y) (h : x < y) :
      exp x * cos y < exp y * cos x :=
    (mul_lt_mul_of_pos_right (exp_lt_exp.mpr h) hc).trans
      (mul_lt_mul_of_pos_left (cos_lt_cos_of_nonneg_of_le_pi hx hy h) (exp_pos y))
  have eq : a = b := by
    have ca : 0 < cos a := pos_of_mul_pos_right (by linarith : 0 < exp b * cos a) (exp_pos b).le
    have cb : 0 < cos b := pos_of_mul_pos_right (by linarith : 0 < exp a * cos b) (exp_pos a).le
    rcases lt_trichotomy a b with h | h | h
    · linarith [cross ha.le hbp.le cb h]
    · exact h
    · linarith [cross hb.le (by linarith [pi_pos]) ca h]
  rw [← eq] at hR hI J
  exact ⟨a, ha, hap, by linarith, hR, hI⟩

private theorem g_inj {t s : ℝ} (ht0 : 0 < t) (ht1 : t < π / 2) (hs0 : 0 < s) (hs1 : s < π / 2)
    (hgt : exp t * sin t = 1 / 2) (hgs : exp s * sin s = 1 / 2) : t = s := by
  have key {a b : ℝ} (ha : 0 < a) (hb : b < π / 2) (h : a < b) :
      exp a * sin a < exp b * sin b :=
    (mul_lt_mul_of_pos_right (exp_lt_exp.mpr h)
      (sin_pos_of_pos_of_lt_pi ha (by linarith [pi_pos]))).trans
      (mul_lt_mul_of_pos_left (sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [pi_pos]) hb.le h) (exp_pos b))
  rcases lt_trichotomy t s with h | h | h
  · linarith [key ht0 hs1 h]
  · exact h
  · linarith [key hs0 ht1 h]

private theorem fix_unique {z y : ℂ} (hz : (I + z) ^ (-I) = z) (hz1 : 1 < z.re)
    (hy : (I + y) ^ (-I) = y) (hy1 : 1 < y.re) : z = y := by
  obtain ⟨t, ht0, ht1, hgt, hzre, hzim⟩ := core z hz hz1
  obtain ⟨s, hs0, hs1, hgs, hyre, hyim⟩ := core y hy hy1
  have hts := g_inj ht0 ht1 hs0 hs1 hgt hgs
  subst hts
  exact Complex.ext (hzre.trans hyre.symm) (hzim.trans hyim.symm)

/-- Existence: `z₀ = e^((1+i)t₀) - i` with `e^t₀ sin t₀ = 1/2`, `t₀ ∈ (0, 1/2]`. -/
private theorem exists_fix : ∃ z : ℂ, (I + z) ^ (-I) = z ∧ 1 < z.re := by
  have hcont : ContinuousOn (fun t : ℝ => exp t * sin t) (Set.Icc 0 (1 / 2)) :=
    (continuous_exp.mul continuous_sin).continuousOn
  have hhalf : 1 / 2 < exp (1 / 2) * sin (1 / 2) := by
    have h1 : (1 / 2 : ℝ) - (1 / 2) ^ 3 / 6 < sin (1 / 2) := sin_gt_sub_cube (by norm_num)
    have h2 : (1 / 2 : ℝ) + 1 ≤ exp (1 / 2) := add_one_le_exp (1 / 2)
    nlinarith
  have hmem : (1 / 2 : ℝ) ∈ Set.Icc ((fun t : ℝ => exp t * sin t) 0)
      ((fun t : ℝ => exp t * sin t) (1 / 2)) := by
    simp only [Set.mem_Icc, sin_zero, mul_zero]
    exact ⟨by norm_num, hhalf.le⟩
  obtain ⟨t, ⟨ht0, ht1⟩, hgt⟩ := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1 / 2) hcont hmem
  have hgt' : exp t * sin t = 1 / 2 := hgt
  have htpos : 0 < t := by
    rcases ht0.lt_or_eq with h | h
    · exact h
    · rw [← h] at hgt'
      norm_num at hgt'
  have harg : (↑t + ↑t * I) * -I = (↑t - ↑t * I : ℂ) := by
    linear_combination (-(t : ℂ)) * Complex.I_sq
  refine ⟨Complex.exp (↑t + ↑t * I) - I, ?_, ?_⟩
  · have hI : I + (Complex.exp (↑t + ↑t * I) - I) =
        Complex.exp (↑t + ↑t * I) := by ring
    rw [hI, Complex.cpow_def_of_ne_zero (Complex.exp_ne_zero _), Complex.log_exp, harg]
    · apply Complex.ext
      · simp [Complex.exp_re]
      · simp [Complex.exp_im]
        linarith
    · simp
      linarith [pi_pos]
    · simp
      linarith [pi_gt_three]
  · have hc : 1 - t ^ 2 / 2 ≤ cos t := one_sub_sq_div_two_le_cos
    have he : t + 1 ≤ exp t := add_one_le_exp t
    have hcpos : 0 < cos t :=
      cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith [pi_gt_three]⟩
    have hq : 0 < 1 - t / 2 - t ^ 2 / 2 := by nlinarith
    have hre : (Complex.exp (↑t + ↑t * I) - I).re = exp t * cos t := by
      simp [Complex.exp_re]
    rw [hre]
    nlinarith [mul_le_mul_of_nonneg_right he hcpos.le,
      mul_le_mul_of_nonneg_left hc (by linarith : (0 : ℝ) ≤ t + 1), mul_pos htpos hq]

end A290408

theorem OMA.solution : type_of% @OMA.S_oeis_a290408.main := by
  refine ⟨?_, ?_⟩
  · obtain ⟨z, hz, hz1⟩ := A290408.exists_fix
    exact ⟨z, ⟨hz, hz1⟩, fun y hy => A290408.fix_unique hy.1 hy.2 hz hz1⟩
  · intro z hz hz1
    obtain ⟨t, -, -, hgt, -, hzim⟩ := A290408.core z hz hz1
    linarith [hzim, hgt]
