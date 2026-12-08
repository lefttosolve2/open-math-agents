import OMAStatements.S_mse_326609
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_326609.main := by
  have hr : ‖Real.exp (-1)‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_lt_one_iff.mpr (by norm_num)
  have hg : Summable (fun n : ℕ => (n : ℝ) ^ 2 * Real.exp (-1) ^ n) :=
    summable_pow_mul_geometric_of_norm_lt_one 2 hr
  refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_) hg
  · exact div_nonneg (mul_nonneg n.cast_nonneg (Real.log_natCast_nonneg n)) (Real.exp_pos _).le
  · have hn : (0 : ℝ) ≤ n := n.cast_nonneg
    have hl : Real.log n ≤ n := Real.log_le_self hn
    have h1 : (n : ℝ) * Real.log n ≤ (n : ℝ) ^ 2 := by nlinarith
    have e : Real.exp ((n : ℝ) * -1) * Real.exp n = 1 := by
      rw [← Real.exp_add]
      simp
    rw [← Real.exp_nat_mul, div_le_iff₀ (Real.exp_pos _)]
    calc (n : ℝ) * Real.log n ≤ (n : ℝ) ^ 2 := h1
      _ = (n : ℝ) ^ 2 * (Real.exp ((n : ℝ) * -1) * Real.exp n) := by rw [e, mul_one]
      _ = (n : ℝ) ^ 2 * Real.exp ((n : ℝ) * -1) * Real.exp n := by ring
