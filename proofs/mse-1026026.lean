import OMAStatements.S_mse_1026026
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1026026.main := by
  have hA : ∀ n : ℕ, ∑ k ∈ Finset.Icc 1 n, (k : ℝ) * (k + 1) * (k + 2) = (n : ℝ) * (n + 1) * (n + 2) * (n + 3) / 4 := by
    intro n
    induction n with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_Icc_succ_top (by omega), ih]
      push_cast
      ring
  have hB : ∀ n : ℕ, ∑ k ∈ Finset.Icc 1 n, (k : ℝ) ^ 2 = (n : ℝ) * (n + 1) * (2 * n + 1) / 6 := by
    intro n
    induction n with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_Icc_succ_top (by omega), ih]
      push_cast
      ring
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (tendsto_const_div_atTop_nhds_zero_nat (27 : ℝ)) ?_ ?_
  · filter_upwards with n
    exact div_nonneg (Finset.sum_nonneg (fun k _ => by positivity)) (sq_nonneg _)
  · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    rw [hA, hB]
    have hD : 0 < ((n : ℝ) * (n + 1) * (2 * n + 1) / 6) ^ 2 :=
      pow_pos (div_pos (mul_pos (mul_pos hn0 (by positivity)) (by positivity)) (by norm_num)) 2
    rw [div_le_div_iff₀ hD hn0]
    have hQ : ((n : ℝ) + 2) * (n + 3) ≤ 3 * (n + 1) * (2 * n + 1) ^ 2 := by nlinarith
    have hP : (0 : ℝ) ≤ (n : ℝ) ^ 2 * (n + 1) := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hQ hP]
