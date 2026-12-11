import OMAStatements.S_mse_2719008
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2719008.main := by
  have h := Real.hasSum_pow_div_log_of_abs_lt_one (show |(1 / 2 : ℝ)| < 1 by norm_num [abs_of_pos])
  have hl : -Real.log (1 - 1 / 2) = Real.log 2 := by
    rw [show (1 : ℝ) - 1 / 2 = (2 : ℝ)⁻¹ by norm_num, Real.log_inv, neg_neg]
  rw [hl] at h
  have e : ∀ m : ℕ, ∑ k ∈ Finset.Icc 1 m, (1 / 2 : ℝ) ^ k / (k : ℝ) =
      ∑ i ∈ Finset.range m, (1 / 2 : ℝ) ^ (i + 1) / ((i : ℝ) + 1) := by
    intro m
    induction m with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_Icc_succ_top (by omega), ih, Finset.sum_range_succ]
      first
      | (push_cast; ring)
      | push_cast
      | simp
  exact Filter.Tendsto.congr (fun m => (e m).symm) h.tendsto_sum_nat
