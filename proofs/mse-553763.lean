import OMAStatements.S_mse_553763
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_553763.main := by
  have key : ∀ n : ℕ, 2 ≤ n → |(n : ℝ) ^ 2 * Real.log (1 + 1 / (n : ℝ)) - n + 1 / 2| ≤ 2 * (1 / (n : ℝ)) := by
    intro n hn
    have hx : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have hn0 : (n : ℝ) ≠ 0 := ne_of_gt (by linarith)
    have hy1 : (n : ℝ) * (1 / (n : ℝ)) = 1 := by field_simp
    have hy0 : 0 < 1 / (n : ℝ) := one_div_pos.mpr (by linarith)
    have hyh : 1 / (n : ℝ) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]
      linarith
    have habs : |(-(1 / (n : ℝ)))| < 1 := by
      rw [abs_neg, abs_of_pos hy0]
      linarith
    have h := Real.abs_log_sub_add_sum_range_le habs 2
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero, abs_neg, abs_of_pos hy0,
      show (1 : ℝ) - -(1 / (n : ℝ)) = 1 + 1 / (n : ℝ) by ring] at h
    generalize Real.log (1 + 1 / (n : ℝ)) = L at h ⊢
    generalize 1 / (n : ℝ) = y at h hy1 hy0 hyh ⊢
    have hu : L - y + y ^ 2 / 2 ≤ y ^ 3 / (1 - y) := by
      rw [abs_le] at h
      have h' := h.2
      ring_nf at h' ⊢
      linarith
    have hl : -(y ^ 3 / (1 - y)) ≤ L - y + y ^ 2 / 2 := by
      rw [abs_le] at h
      have h' := h.1
      ring_nf at h' ⊢
      linarith
    have hc : y ^ 3 / (1 - y) ≤ 2 * y ^ 3 := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith [mul_nonneg (pow_pos hy0 3).le (by linarith : (0 : ℝ) ≤ 1 - 2 * y)]
    have hy2 : (n : ℝ) ^ 2 * y = n := by rw [sq, mul_assoc, hy1, mul_one]
    have hy3 : (n : ℝ) ^ 2 * y ^ 2 = 1 := by rw [← mul_pow, hy1, one_pow]
    have hy4 : (n : ℝ) ^ 2 * y ^ 3 = y := by
      rw [show (n : ℝ) ^ 2 * y ^ 3 = ((n : ℝ) ^ 2 * y ^ 2) * y by ring, hy3, one_mul]
    have hA := mul_le_mul_of_nonneg_left (hu.trans hc) (sq_nonneg (n : ℝ))
    have hB := mul_le_mul_of_nonneg_left ((neg_le_neg hc).trans hl) (sq_nonneg (n : ℝ))
    rw [abs_le]
    constructor <;> nlinarith [hA, hB, hy2, hy3, hy4]
  have h0 : Filter.Tendsto (fun n : ℕ => (n : ℝ) ^ 2 * Real.log (1 + 1 / (n : ℝ)) - n + 1 / 2) Filter.atTop (nhds 0) := by
    refine squeeze_zero_norm' ?_ (tendsto_const_div_atTop_nhds_zero_nat 2)
    filter_upwards [Filter.eventually_ge_atTop 2] with n hn
    rw [Real.norm_eq_abs]
    have h1 := key n hn
    rwa [mul_one_div] at h1
  have hg1 := h0.sub_const (1 / 2)
  rw [zero_sub] at hg1
  have hg : Filter.Tendsto (fun n : ℕ => (n : ℝ) ^ 2 * Real.log (1 + 1 / (n : ℝ)) - n) Filter.atTop (nhds (-(1 / 2))) :=
    hg1.congr (fun n => by ring)
  have hev : ∀ n : ℕ, 1 ≤ n → (((n : ℝ) + 1) / n) ^ (n ^ 2) * (1 / Real.exp n) = Real.exp ((n : ℝ) ^ 2 * Real.log (1 + 1 / (n : ℝ)) - n) := by
    intro n hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    have hq : ((n : ℝ) + 1) / n = 1 + 1 / (n : ℝ) := by
      have hn0' := hn0.ne'
      first
      | (field_simp; done)
      | (field_simp; ring)
      | (rw [add_div, div_self hn0']; ring)
    have hq0 : (0 : ℝ) < 1 + 1 / (n : ℝ) := by positivity
    have e1 : Real.exp ((n : ℝ) ^ 2 * Real.log (1 + 1 / (n : ℝ))) = (1 + 1 / (n : ℝ)) ^ (n ^ 2) := by
      rw [(Nat.cast_pow n 2).symm, Real.exp_nat_mul, Real.exp_log hq0]
    rw [hq, Real.exp_sub, e1]
    ring
  have hlim := (Real.continuous_exp.tendsto (-(1 / 2))).comp hg
  refine Filter.Tendsto.congr' ?_ hlim
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  exact (hev n hn).symm
