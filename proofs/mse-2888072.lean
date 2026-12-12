import OMAStatements.S_mse_2888072
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2888072.main := by
  intro a h0 hrec
  have hs : Real.sqrt 13 ^ 2 = 13 := Real.sq_sqrt (by norm_num)
  have hs3 : 3 < Real.sqrt 13 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  set L := (-3 + Real.sqrt 13) / 2 with hL
  have hLpos : 0 < L := by
    rw [hL]
    linarith
  have hLfix : L * (3 + L) = 1 := by
    rw [hL]
    linear_combination hs / 4
  have hpos : ∀ n, 0 ≤ a n := by
    intro n
    induction n with
    | zero =>
      rw [h0]
      norm_num
    | succ m ih =>
      rw [hrec m]
      exact le_of_lt (one_div_pos.mpr (by linarith))
  have hstep : ∀ n, |a (n + 1) - L| ≤ 1 / 9 * |a n - L| := by
    intro n
    have h3a : 0 < 3 + a n := by linarith [hpos n]
    have h3L : 0 < 3 + L := by linarith
    have hinv : 1 / (3 + a n) * (3 + a n) = 1 := one_div_mul_cancel h3a.ne'
    have e : a (n + 1) - L = (L - a n) / ((3 + a n) * (3 + L)) := by
      rw [eq_div_iff (mul_pos h3a h3L).ne', hrec n]
      linear_combination (3 + L) * hinv - (3 + a n) * hLfix
    rw [e, abs_div, abs_of_pos (mul_pos h3a h3L), abs_sub_comm]
    rw [div_le_iff₀ (mul_pos h3a h3L)]
    have h9 : 9 ≤ (3 + a n) * (3 + L) := by nlinarith [hpos n, mul_nonneg (hpos n) hLpos.le]
    nlinarith [abs_nonneg (a n - L)]
  have hbound : ∀ n, |a n - L| ≤ |a 0 - L| * (1 / 9) ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ m ih =>
      calc |a (m + 1) - L| ≤ 1 / 9 * |a m - L| := hstep m
        _ ≤ 1 / 9 * (|a 0 - L| * (1 / 9) ^ m) := by gcongr
        _ = |a 0 - L| * (1 / 9) ^ (m + 1) := by ring
  have hg : Filter.Tendsto (fun n : ℕ => |a 0 - L| * (1 / 9 : ℝ) ^ n) Filter.atTop (nhds 0) := by
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 9) (by norm_num)).const_mul (|a 0 - L|)
    simpa using this
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero (fun n => norm_nonneg _) (fun n => by rw [Real.norm_eq_abs]; exact hbound n) hg
