import OMAStatements.S_mse_2194172
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2194172.main := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun n => by positivity)]
  have key : ∀ N : ℕ, ∑ n ∈ Finset.range N, 3 / (((n : ℝ) + 2) ^ 2 + 3 * ((n : ℝ) + 2)) = 13 / 12 - (1 / ((N : ℝ) + 2) + 1 / ((N : ℝ) + 3) + 1 / ((N : ℝ) + 4)) := by
    intro N
    induction N with
    | zero => norm_num
    | succ m ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      have h2 : (m : ℝ) + 2 ≠ 0 := by positivity
      have h3 : (m : ℝ) + 3 ≠ 0 := by positivity
      have h4 : (m : ℝ) + 4 ≠ 0 := by positivity
      have h5 : (m : ℝ) + 5 ≠ 0 := by positivity
      have h6 : (m : ℝ) + 1 + 2 ≠ 0 := by positivity
      have h7 : (m : ℝ) + 1 + 3 ≠ 0 := by positivity
      have h8 : (m : ℝ) + 1 + 4 ≠ 0 := by positivity
      have h9 : ((m : ℝ) + 2) ^ 2 + 3 * ((m : ℝ) + 2) ≠ 0 := by positivity
      field_simp
      ring
  have h3 : Filter.Tendsto (fun N : ℕ => 3 * (1 / ((N : ℝ) + 1))) Filter.atTop (nhds (3 * 0)) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.const_mul 3
  rw [mul_zero] at h3
  have hz : Filter.Tendsto (fun N : ℕ => 1 / ((N : ℝ) + 2) + 1 / ((N : ℝ) + 3) + 1 / ((N : ℝ) + 4)) Filter.atTop (nhds 0) := by
    refine squeeze_zero (fun N => by positivity) (fun N => ?_) h3
    have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    have ha : 1 / ((N : ℝ) + 2) ≤ 1 / ((N : ℝ) + 1) := one_div_le_one_div_of_le (by positivity) (by linarith)
    have hb : 1 / ((N : ℝ) + 3) ≤ 1 / ((N : ℝ) + 1) := one_div_le_one_div_of_le (by positivity) (by linarith)
    have hc : 1 / ((N : ℝ) + 4) ≤ 1 / ((N : ℝ) + 1) := one_div_le_one_div_of_le (by positivity) (by linarith)
    linarith
  have hT : Filter.Tendsto (fun N : ℕ => (13 / 12 : ℝ) - (1 / ((N : ℝ) + 2) + 1 / ((N : ℝ) + 3) + 1 / ((N : ℝ) + 4))) Filter.atTop (nhds (13 / 12 - 0)) :=
    tendsto_const_nhds.sub hz
  rw [sub_zero] at hT
  exact hT.congr (fun N => (key N).symm)
