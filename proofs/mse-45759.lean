import OMAStatements.S_mse_45759
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_45759.main := by
  have key : ∀ n : ℕ, 1 ≤ n → |Real.cos (Real.pi * Real.sqrt ((n : ℝ) ^ 2 - n))| ≤ (Real.pi / 2) / (n : ℝ) := by
    intro n hn
    have hx : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have h0 : (0 : ℝ) ≤ (n : ℝ) ^ 2 - n := by nlinarith
    have hS0 := Real.sqrt_nonneg ((n : ℝ) ^ 2 - n)
    have hS2 := Real.sq_sqrt h0
    have hSu : Real.sqrt ((n : ℝ) ^ 2 - n) ≤ (n : ℝ) - 1 / 2 := by
      rw [Real.sqrt_le_left (by linarith)]
      nlinarith
    have hcos : Real.cos (Real.pi * Real.sqrt ((n : ℝ) ^ 2 - n)) =
        -((-1) ^ n * Real.sin (Real.pi * ((n : ℝ) - 1 / 2 - Real.sqrt ((n : ℝ) ^ 2 - n)))) := by
      have e : Real.pi * Real.sqrt ((n : ℝ) ^ 2 - n) =
          n * Real.pi - (Real.pi * ((n : ℝ) - 1 / 2 - Real.sqrt ((n : ℝ) ^ 2 - n)) + Real.pi / 2) := by ring
      rw [e, Real.cos_sub, Real.cos_nat_mul_pi, Real.sin_nat_mul_pi, Real.cos_add_pi_div_two]
      ring
    rw [hcos, abs_neg, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    generalize Real.sqrt ((n : ℝ) ^ 2 - n) = S at hS0 hS2 hSu ⊢
    have hδ0 : 0 ≤ (n : ℝ) - 1 / 2 - S := by linarith
    have hδ : ((n : ℝ) - 1 / 2 - S) * ((n : ℝ) - 1 / 2 + S) = 1 / 4 := by
      linear_combination (-1 : ℝ) * hS2
    have hδn : ((n : ℝ) - 1 / 2 - S) * n ≤ 1 / 2 := by
      nlinarith [mul_nonneg hδ0 (by linarith : (0 : ℝ) ≤ (n : ℝ) / 2 - 1 / 2 + S)]
    have hn0 : (0 : ℝ) < n := by linarith
    calc |Real.sin (Real.pi * ((n : ℝ) - 1 / 2 - S))| ≤ |Real.pi * ((n : ℝ) - 1 / 2 - S)| := Real.abs_sin_le_abs
      _ = Real.pi * ((n : ℝ) - 1 / 2 - S) := abs_of_nonneg (mul_nonneg Real.pi_pos.le hδ0)
      _ ≤ (Real.pi / 2) / (n : ℝ) := by
          rw [le_div_iff₀ hn0]
          nlinarith [mul_le_mul_of_nonneg_left hδn Real.pi_pos.le]
  have hq : Filter.Tendsto (fun n : ℕ => (Real.pi / 2) / (n : ℝ)) Filter.atTop (nhds 0) :=
    tendsto_const_div_atTop_nhds_zero_nat _
  refine squeeze_zero_norm' ?_ hq
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  rw [Real.norm_eq_abs]
  exact key n hn
