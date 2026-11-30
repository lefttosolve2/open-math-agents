import OMAStatements.S_arxiv_2611_23461
import Mathlib

/-!
`f(z) = z + (b/3) z³` is injective on the closed unit disc for `0 < b ≤ 1`.

If `f z = f w` then `(z - w) (1 + (b/3)(z² + zw + w²)) = 0`. Suppose `z ≠ w`; then
`(b/3) S = -1` with `S = z² + zw + w²`. Since `|z|, |w| ≤ 1` we have `|S| ≤ 3`, so `1 = (b/3)|S| ≤ b ≤ 1`
forces equality everywhere: `b = 1`, `|S| = 3` and `S = -3`. Equality in the triangle inequality
`|z²| + |zw| + |w²| = 3` with all three moduli at most `1` gives `|z| = |w| = 1`, and then
`z² + zw + w² = -3` with each term of modulus 1 forces `z² = zw = w² = -1`. From `z² = zw` and
`z ≠ 0` we get `z = w`, a contradiction.
-/

open OMA.S_arxiv_2611_23461

/-- Three complex numbers of modulus at most one summing to `-3` are all equal to `-1`. -/
lemma eq_neg_one_of_sum (a b c : ℂ) (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (hc : ‖c‖ ≤ 1)
    (h : a + b + c = -3) : a = -1 := by
  -- Real parts: each is ≥ -1 and they sum to -3, so each is -1.
  have hre : a.re + b.re + c.re = -3 := by
    have := congrArg Complex.re h; simpa using this
  have ra : -1 ≤ a.re := by
    exact (abs_le.mp ((Complex.abs_re_le_norm a).trans ha)).1
  have rb : -1 ≤ b.re := by
    exact (abs_le.mp ((Complex.abs_re_le_norm b).trans hb)).1
  have rc : -1 ≤ c.re := by
    exact (abs_le.mp ((Complex.abs_re_le_norm c).trans hc)).1
  have hare : a.re = -1 := by linarith
  -- Then `|a|² = re² + im² ≤ 1` forces `im = 0`.
  have him : a.im = 0 := by
    have h1 : Complex.normSq a ≤ 1 := by
      rw [Complex.normSq_eq_norm_sq]; nlinarith [norm_nonneg a]
    rw [Complex.normSq_apply, hare] at h1
    nlinarith [mul_self_nonneg a.im]
  exact Complex.ext (by simp [hare]) (by simp [him])

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_23461.main := by
  intro b hb0 hb1 z hz w hw hzw
  simp only [Metric.mem_closedBall, dist_zero_right] at hz hw
  by_contra hne
  have hsub : z - w ≠ 0 := sub_ne_zero.mpr hne
  -- Factor the difference.
  have hfac : (z - w) * (1 + ((b : ℂ) / 3) * (z ^ 2 + z * w + w ^ 2)) = 0 := by
    have : cubic b z - cubic b w = 0 := sub_eq_zero.mpr hzw
    rw [← this]; simp only [cubic]; ring
  have hS : ((b : ℂ) / 3) * (z ^ 2 + z * w + w ^ 2) = -1 := by
    have := (mul_eq_zero.mp hfac).resolve_left hsub
    linear_combination this
  set S := z ^ 2 + z * w + w ^ 2 with hSdef
  have hb0' : (b : ℂ) ≠ 0 := by exact_mod_cast hb0.ne'
  -- `S = -3 / b`, and `|S| ≤ 3`, so `b = 1` and `S = -3`.
  have hSval : S = -3 / (b : ℂ) := by field_simp; linear_combination 3 * hS
  have hSle : ‖S‖ ≤ 3 := by
    have e1 : ‖z ^ 2‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hz
    have e2 : ‖z * w‖ ≤ 1 := by rw [norm_mul]; exact mul_le_one₀ hz (norm_nonneg _) hw
    have e3 : ‖w ^ 2‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hw
    calc ‖S‖ ≤ ‖z ^ 2‖ + ‖z * w‖ + ‖w ^ 2‖ := norm_add₃_le
      _ ≤ 3 := by linarith
  have hnormS : ‖S‖ = 3 / b := by
    rw [hSval, norm_div, norm_neg]; simp [abs_of_pos hb0]
  have hb : b = 1 := by
    rw [hnormS] at hSle
    have : 3 / b ≤ 3 := hSle
    have : 1 ≤ b := by
      by_contra h; push Not at h
      have : 3 < 3 / b := by rw [lt_div_iff₀ hb0]; nlinarith
      linarith
    linarith
  subst hb
  have hS3 : z ^ 2 + z * w + w ^ 2 = -3 := by rw [← hSdef, hSval]; simp
  have e1 : ‖z ^ 2‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hz
  have e2 : ‖z * w‖ ≤ 1 := by rw [norm_mul]; exact mul_le_one₀ hz (norm_nonneg _) hw
  have e3 : ‖w ^ 2‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hw
  -- All three terms equal `-1`.
  have hz2 : z ^ 2 = -1 := eq_neg_one_of_sum _ _ _ e1 e2 e3 hS3
  have hzw' : z * w = -1 := eq_neg_one_of_sum _ _ _ e2 e3 e1 (by linear_combination hS3)
  -- So `z * z = z * w` with `z ≠ 0`, giving `z = w`.
  have hz0 : z ≠ 0 := by rintro rfl; norm_num at hz2
  exact hne (mul_left_cancel₀ hz0 (by rw [← sq, hz2, hzw']))
