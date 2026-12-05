import OMAStatements.S_mse_699989
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_699989.main := by
  have hg : Summable (fun n : ℕ => 1 / (n : ℝ) ^ 2) := Real.summable_one_div_nat_pow.mpr one_lt_two
  refine Summable.of_norm (Summable.of_nonneg_of_le (fun n => norm_nonneg _) (fun n => ?_) hg)
  rw [Real.norm_eq_abs, abs_div, Nat.abs_cast]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have h1 : |Real.sin (1 / (n : ℝ))| ≤ 1 / (n : ℝ) := by
      have h := Real.abs_sin_le_abs (x := 1 / (n : ℝ))
      rwa [abs_of_pos (one_div_pos.mpr hn' : (0 : ℝ) < 1 / (n : ℝ))] at h
    have e : (1 : ℝ) / (n : ℝ) ^ 2 = (1 / (n : ℝ)) / (n : ℝ) := by ring
    rw [e]
    exact div_le_div_of_nonneg_right h1 hn'.le
