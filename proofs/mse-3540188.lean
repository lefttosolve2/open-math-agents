import OMAStatements.S_mse_3540188
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_3540188.main := by
  have key : ∀ n : ℕ, 0 ≤ ∏ k ∈ Finset.Icc 1 n, (2 * (k : ℝ)) / (2 * k + 1) ∧
      (∏ k ∈ Finset.Icc 1 n, (2 * (k : ℝ)) / (2 * k + 1)) ^ 2 ≤ 1 / ((n : ℝ) + 1) := by
    intro n
    induction n with
    | zero =>
      first
      | (simp; done)
      | (rw [Finset.Icc_eq_empty_of_lt (show (0 : ℕ) < 1 by norm_num)]; simp)
    | succ k ih =>
      rw [Finset.prod_Icc_succ_top (show 1 ≤ k + 1 by omega)]
      obtain ⟨h0, h1⟩ := ih
      generalize ∏ i ∈ Finset.Icc 1 k, (2 * (i : ℝ)) / (2 * i + 1) = p at h0 h1 ⊢
      push_cast
      have hx : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      have hr : (2 * ((k : ℝ) + 1) / (2 * ((k : ℝ) + 1) + 1)) ^ 2 ≤ ((k : ℝ) + 1) / ((k : ℝ) + 2) := by
        rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [hx]
      constructor
      · exact mul_nonneg h0 (by positivity)
      · rw [mul_pow]
        refine le_trans (mul_le_mul h1 hr (by positivity) (by positivity)) (le_of_eq ?_)
        first
        | (field_simp; ring)
        | field_simp
  have hlim : Filter.Tendsto (fun n : ℕ => Real.sqrt (1 / ((n : ℝ) + 1))) Filter.atTop (nhds 0) := by
    have h := (Real.continuous_sqrt.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat
    rwa [Real.sqrt_zero] at h
  exact squeeze_zero (fun n => (key n).1)
    (fun n => le_trans (le_abs_self _) (Real.abs_le_sqrt (key n).2)) hlim
