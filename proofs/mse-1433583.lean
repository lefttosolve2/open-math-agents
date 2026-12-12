import OMAStatements.S_mse_1433583
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1433583.main := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun n => by positivity)]
  have key : ∀ N : ℕ, ∑ n ∈ Finset.range N, 1 / (((n : ℝ) + 1) * ((n : ℝ) + 3) * ((n : ℝ) + 5)) = 11 / 96 - (1 / (((N : ℝ) + 1) * ((N : ℝ) + 3)) + 1 / (((N : ℝ) + 2) * ((N : ℝ) + 4))) / 4 := by
    intro N
    induction N with
    | zero => norm_num
    | succ m ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      have h1 : (m : ℝ) + 1 ≠ 0 := by positivity
      have h2 : (m : ℝ) + 2 ≠ 0 := by positivity
      have h3 : (m : ℝ) + 3 ≠ 0 := by positivity
      have h4 : (m : ℝ) + 4 ≠ 0 := by positivity
      have h5 : (m : ℝ) + 5 ≠ 0 := by positivity
      have h6 : (m : ℝ) + 1 + 1 ≠ 0 := by positivity
      have h7 : (m : ℝ) + 1 + 2 ≠ 0 := by positivity
      have h8 : (m : ℝ) + 1 + 3 ≠ 0 := by positivity
      have h9 : (m : ℝ) + 1 + 4 ≠ 0 := by positivity
      field_simp
      ring
  have hz : Filter.Tendsto (fun N : ℕ => (1 / (((N : ℝ) + 1) * ((N : ℝ) + 3)) + 1 / (((N : ℝ) + 2) * ((N : ℝ) + 4))) / 4) Filter.atTop (nhds 0) := by
    refine squeeze_zero (fun N => by positivity) (fun N => ?_) tendsto_one_div_add_atTop_nhds_zero_nat
    have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    have ha : 1 / (((N : ℝ) + 1) * ((N : ℝ) + 3)) ≤ 1 / ((N : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by nlinarith)
    have hb : 1 / (((N : ℝ) + 2) * ((N : ℝ) + 4)) ≤ 1 / ((N : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by nlinarith)
    have hc : 0 ≤ 1 / ((N : ℝ) + 1) := by positivity
    linarith
  have hT : Filter.Tendsto (fun N : ℕ => (11 / 96 : ℝ) - (1 / (((N : ℝ) + 1) * ((N : ℝ) + 3)) + 1 / (((N : ℝ) + 2) * ((N : ℝ) + 4))) / 4) Filter.atTop (nhds (11 / 96 - 0)) :=
    tendsto_const_nhds.sub hz
  rw [sub_zero] at hT
  exact hT.congr (fun N => (key N).symm)
