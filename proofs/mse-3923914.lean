import OMAStatements.S_mse_3923914
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3923914.main := by
  intro x h1 hrec
  obtain ⟨L, hL⟩ : ∃ L : ℝ, L = Real.sqrt 2 - 1 := ⟨_, rfl⟩
  rw [← hL]
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs0 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  have hs1 : 1 < Real.sqrt 2 := by nlinarith
  have hs2 : Real.sqrt 2 < 3 / 2 := by nlinarith
  have hL0 : 0 < L := by rw [hL]; linarith
  have hLh : L ≤ 1 / 2 := by rw [hL]; linarith
  have hLL : L * (2 + L) = 1 := by rw [hL]; linear_combination hs
  have hpos : ∀ n : ℕ, 1 ≤ n → 0 ≤ x n := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => rw [h1]; norm_num
    | succ k hk ih => rw [hrec k hk]; positivity
  have hstep : ∀ n : ℕ, 1 ≤ n → |x (n + 1) - L| ≤ |x n - L| / 4 := by
    intro n hn
    have h0 := hpos n hn
    have hne : (2 : ℝ) + x n ≠ 0 := by linarith
    rw [hrec n hn]
    have e : 1 / (2 + x n) - L = L * (L - x n) / (2 + x n) := by
      rw [eq_div_iff hne, sub_mul, one_div_mul_cancel hne]
      linear_combination (-1 : ℝ) * hLL
    rw [e, abs_div, abs_mul, abs_of_pos hL0, abs_of_pos (by linarith : (0 : ℝ) < 2 + x n), abs_sub_comm L]
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    nlinarith [abs_nonneg (x n - L)]
  have hbound : ∀ n : ℕ, 1 ≤ n → |x n - L| ≤ (1 / 4 : ℝ) ^ n * (4 * |x 1 - L|) := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => rw [pow_one]; linarith
    | succ k hk ih =>
      rw [pow_succ]
      have := hstep k hk
      linarith
  have hg : Filter.Tendsto (fun n : ℕ => (1 / 4 : ℝ) ^ n * (4 * |x 1 - L|)) Filter.atTop (nhds 0) := by
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num : (1 / 4 : ℝ) < 1)).mul_const (4 * |x 1 - L|)
    simpa using this
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Filter.Eventually.of_forall fun n => norm_nonneg _) ?_ hg
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  rw [Real.norm_eq_abs]
  exact hbound n hn
