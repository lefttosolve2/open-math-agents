import OMAStatements.S_mse_2831104
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2831104.main := by
  intro n hn
  have key : ∀ m : ℕ, ∑ k ∈ Finset.Icc 1 m, 1 / (((k : ℝ) + 1) * Real.sqrt k) ≤ 2 - 2 / Real.sqrt ((m : ℝ) + 1) := by
    intro m
    induction m with
    | zero => norm_num
    | succ j ih =>
      rw [Finset.sum_Icc_succ_top (by omega)]
      push_cast
      have ha0 : 0 < Real.sqrt ((j : ℝ) + 1) := Real.sqrt_pos.2 (by positivity)
      have hb0 : 0 < Real.sqrt ((j : ℝ) + 1 + 1) := Real.sqrt_pos.2 (by positivity)
      have haa : Real.sqrt ((j : ℝ) + 1) ^ 2 = (j : ℝ) + 1 := Real.sq_sqrt (by positivity)
      have hbb : Real.sqrt ((j : ℝ) + 1 + 1) ^ 2 = (j : ℝ) + 1 + 1 := Real.sq_sqrt (by positivity)
      have step : 1 / (((j : ℝ) + 1 + 1) * Real.sqrt ((j : ℝ) + 1)) ≤ 2 / Real.sqrt ((j : ℝ) + 1) - 2 / Real.sqrt ((j : ℝ) + 1 + 1) := by
        rw [div_sub_div _ _ ha0.ne' hb0.ne', div_le_div_iff₀ (by positivity) (by positivity)]
        have h' : Real.sqrt ((j : ℝ) + 1) * Real.sqrt ((j : ℝ) + 1 + 1) * (Real.sqrt ((j : ℝ) + 1 + 1) ^ 2 - Real.sqrt ((j : ℝ) + 1) ^ 2 - 1) = 0 := by
          rw [haa, hbb]
          ring
        have h2 : (2 * Real.sqrt ((j : ℝ) + 1) * Real.sqrt ((j : ℝ) + 1 + 1) - 2 * Real.sqrt ((j : ℝ) + 1) ^ 2) * ((j : ℝ) + 1 + 1 - Real.sqrt ((j : ℝ) + 1 + 1) ^ 2) = 0 := by
          rw [hbb]
          ring
        nlinarith [mul_nonneg (mul_nonneg ha0.le hb0.le) (sq_nonneg (Real.sqrt ((j : ℝ) + 1) - Real.sqrt ((j : ℝ) + 1 + 1)))]
      linarith
  have := key n
  have hp : 0 < 2 / Real.sqrt ((n : ℝ) + 1) := by positivity
  linarith
