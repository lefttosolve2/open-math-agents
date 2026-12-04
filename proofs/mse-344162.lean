import OMAStatements.S_mse_344162
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_344162.main := by
  have hn : ∀ n : ℕ, ‖(-1 : ℝ) ^ n / ((n : ℝ) + 1)‖ = 1 / ((n : ℝ) + 1) := by
    intro n
    rw [norm_div, norm_pow, norm_neg, norm_one, one_pow, Real.norm_eq_abs, abs_of_pos (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
  refine ⟨fun n => (-1 : ℝ) ^ n / ((n : ℝ) + 1), fun n => ?_, ?_, ?_⟩
  · exact div_ne_zero (pow_ne_zero _ (by norm_num)) (by positivity)
  · show CauchySeq (fun n : ℕ => (-1 : ℝ) ^ n / ((n : ℝ) + 1))
    apply Filter.Tendsto.cauchySeq (x := (0 : ℝ))
    exact squeeze_zero_norm (fun n => le_of_eq (hn n)) tendsto_one_div_add_atTop_nhds_zero_nat
  · show ¬ CauchySeq (fun n : ℕ => ((-1 : ℝ) ^ n / ((n : ℝ) + 1)) / ‖(-1 : ℝ) ^ n / ((n : ℝ) + 1)‖)
    have hy : (fun n : ℕ => ((-1 : ℝ) ^ n / ((n : ℝ) + 1)) / ‖(-1 : ℝ) ^ n / ((n : ℝ) + 1)‖) = fun n => (-1 : ℝ) ^ n := by
      funext n
      rw [hn n]
      have : (n : ℝ) + 1 ≠ 0 := by positivity
      field_simp
    rw [hy, Metric.cauchySeq_iff]
    intro h
    obtain ⟨N, hN⟩ := h 1 one_pos
    have h3 := hN (N + 1) (by omega) N le_rfl
    rw [pow_succ, Real.dist_eq] at h3
    rcases neg_one_pow_eq_or ℝ N with h2 | h2 <;> rw [h2] at h3 <;> norm_num at h3
