import OMAStatements.S_mse_260469
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_260469.main := by
  intro y h0 hs
  have hpos : ∀ n, 0 ≤ y n := by
    intro n
    induction n with
    | zero => rw [h0]; norm_num
    | succ n ih => rw [hs]; exact div_nonneg zero_le_one (by linarith)
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs0 := Real.sqrt_nonneg 2
  have hL0 : 0 ≤ Real.sqrt 2 - 1 := by nlinarith [h2, hs0]
  have hLh : Real.sqrt 2 - 1 ≤ 1 / 2 := by nlinarith [h2, hs0]
  have hfix : (Real.sqrt 2 - 1) * (2 + (Real.sqrt 2 - 1)) = 1 := by linear_combination h2
  refine ⟨Real.sqrt 2 - 1, ?_⟩
  set L := Real.sqrt 2 - 1 with hL
  have step : ∀ n, |y (n + 1) - L| ≤ |y n - L| / 4 := by
    intro n
    have hy := hpos n
    have hne : (2 + y n) ≠ 0 := ne_of_gt (by linarith : (0:ℝ) < 2 + y n)
    have e : y (n + 1) - L = L * (L - y n) / (2 + y n) := by
      rw [hs, eq_div_iff hne, sub_mul, div_mul_cancel₀ _ hne]
      linear_combination (-1 : ℝ) * hfix
    rw [e, abs_div, abs_mul, abs_of_nonneg hL0, abs_of_pos (by linarith : (0:ℝ) < 2 + y n), abs_sub_comm L (y n)]
    have hd := abs_nonneg (y n - L)
    have h1 : L * |y n - L| / (2 + y n) ≤ L * |y n - L| / 2 :=
      div_le_div_of_nonneg_left (mul_nonneg hL0 hd) (by norm_num) (by linarith)
    have h3 : L * |y n - L| / 2 ≤ |y n - L| / 4 := by nlinarith [mul_nonneg (sub_nonneg.2 hLh) hd]
    linarith
  have hb : ∀ n, |y n - L| ≤ (1 / 4 : ℝ) ^ n * |y 0 - L| := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ]
      calc |y (n + 1) - L| ≤ |y n - L| / 4 := step n
        _ ≤ ((1 / 4 : ℝ) ^ n * |y 0 - L|) / 4 := by linarith
        _ = (1 / 4 : ℝ) ^ n * (1 / 4) * |y 0 - L| := by ring
  have ht : Filter.Tendsto (fun n : ℕ => (1 / 4 : ℝ) ^ n * |y 0 - L|) Filter.atTop (nhds 0) := by
    have h4 := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1 / 4) (by norm_num : (1 / 4 : ℝ) < 1)).mul_const |y 0 - L|
    rwa [zero_mul] at h4
  have habs : Filter.Tendsto (fun n => |y n - L|) Filter.atTop (nhds 0) := squeeze_zero (fun n => abs_nonneg _) hb ht
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simpa [Real.norm_eq_abs] using habs
