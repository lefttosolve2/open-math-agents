import OMAStatements.S_mse_498694
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_498694.main := by
  have key : ∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ (n : ℝ) ^ n / (n.factorial : ℝ) := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => norm_num
    | succ n hn ih =>
      have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
      have hn0 : (0 : ℝ) < n := by linarith
      have hf : ((n + 1).factorial : ℝ) = ((n : ℝ) + 1) * (n.factorial : ℝ) := by
        rw [Nat.factorial_succ]
        push_cast
        ring
      have hfp : (0 : ℝ) < n.factorial := by positivity
      have hn0' : (n : ℝ) ≠ 0 := hn0.ne'
      have hq0 : (0 : ℝ) ≤ 1 / n := by positivity
      have hb : 1 + (n : ℝ) * (1 / n) ≤ (1 + 1 / (n : ℝ)) ^ n :=
        one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ 1 / n) n
      have e1 : (n : ℝ) * (1 / n) = 1 := by
        first
        | (field_simp; done)
        | (field_simp; ring)
      have e2 : ((n : ℝ) + 1) ^ n = (n : ℝ) ^ n * (1 + 1 / (n : ℝ)) ^ n := by
        rw [← mul_pow]
        congr 1
        first
        | (field_simp; done)
        | (field_simp; ring)
      have hb2 : 2 * (n : ℝ) ^ n ≤ ((n : ℝ) + 1) ^ n := by
        rw [e2]
        nlinarith [pow_pos hn0 n]
      push_cast
      rw [hf, pow_succ]
      have e3 : ((n : ℝ) + 1) ^ n * ((n : ℝ) + 1) / (((n : ℝ) + 1) * (n.factorial : ℝ)) = ((n : ℝ) + 1) ^ n / (n.factorial : ℝ) := by
        have h1 : ((n : ℝ) + 1) ≠ 0 := by positivity
        have h2 : (n.factorial : ℝ) ≠ 0 := hfp.ne'
        first
        | (field_simp; done)
        | (field_simp; ring)
      rw [e3, le_div_iff₀ hfp]
      rw [le_div_iff₀ hfp] at ih
      nlinarith [mul_le_mul_of_nonneg_right (show (n : ℝ) + 1 ≤ 2 * n by linarith) hfp.le]
  refine Filter.tendsto_atTop_mono' _ ?_ tendsto_natCast_atTop_atTop
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  exact key n hn
