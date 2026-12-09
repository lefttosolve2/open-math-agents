import OMAStatements.S_mse_2998175
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2998175.main := by
  intro a h0 hs
  have hnn : ∀ n, 0 ≤ a n := by
    intro n
    cases n with
    | zero => rw [h0]; exact Real.sqrt_nonneg _
    | succ k => rw [hs]; exact Real.sqrt_nonneg _
  have key : ∀ x : ℝ, 0 ≤ x → 3 * |Real.sqrt (6 + x) - 3| ≤ |x - 3| := by
    intro x hx
    have hsq := Real.sq_sqrt (show (0 : ℝ) ≤ 6 + x by linarith)
    have hs0 := Real.sqrt_nonneg (6 + x)
    have h1 : |x - 3| = |Real.sqrt (6 + x) - 3| * (Real.sqrt (6 + x) + 3) := by
      rw [← abs_of_pos (show 0 < Real.sqrt (6 + x) + 3 by linarith), ← abs_mul]
      congr 1
      linear_combination -hsq
    rw [h1]
    nlinarith [abs_nonneg (Real.sqrt (6 + x) - 3), mul_nonneg (abs_nonneg (Real.sqrt (6 + x) - 3)) hs0]
  have hbound : ∀ n : ℕ, |a n - 3| ≤ 3 * (1 / 3 : ℝ) ^ n := by
    intro n
    induction n with
    | zero =>
      rw [h0, pow_zero, mul_one, abs_le]
      have h6 := Real.sq_sqrt (show (0 : ℝ) ≤ 6 by norm_num)
      have h6' := Real.sqrt_nonneg 6
      constructor <;> nlinarith
    | succ k ih =>
      rw [hs, pow_succ]
      have := key (a k) (hnn k)
      nlinarith
  have hg : Filter.Tendsto (fun n : ℕ => 3 * (1 / 3 : ℝ) ^ n) Filter.atTop (nhds 0) := by
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 3) (by norm_num)).const_mul 3
    simpa using this
  rw [← tendsto_sub_nhds_zero_iff]
  exact squeeze_zero_norm (fun n => by rw [Real.norm_eq_abs]; exact hbound n) hg
