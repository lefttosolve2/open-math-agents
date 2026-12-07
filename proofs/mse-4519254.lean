import OMAStatements.S_mse_4519254
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_4519254.main := by
  have hp : ∀ N : ℕ, ∑ n ∈ Finset.range N, (1 / ((n : ℝ) + 1) - 1 / ((n : ℝ) + 3)) = 3 / 2 - 1 / ((N : ℝ) + 1) - 1 / ((N : ℝ) + 2) := by
    intro N
    induction N with
    | zero => norm_num
    | succ k ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      field_simp <;> ring
  refine (hasSum_iff_tendsto_nat_of_nonneg (fun n => ?_) _).mpr ?_
  · show 0 ≤ 1 / ((n : ℝ) + 1) - 1 / ((n : ℝ) + 3)
    have := one_div_le_one_div_of_le (by positivity : (0 : ℝ) < n + 1) (by linarith : (n : ℝ) + 1 ≤ n + 3)
    linarith
  · simp only [hp]
    have h1 : Filter.Tendsto (fun N : ℕ => 1 / ((N : ℝ) + 1)) Filter.atTop (nhds 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have h2 : Filter.Tendsto (fun N : ℕ => 1 / ((N : ℝ) + 2)) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop (Filter.tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop)
    have h := ((tendsto_const_nhds : Filter.Tendsto (fun _ : ℕ => (3 / 2 : ℝ)) Filter.atTop (nhds (3 / 2))).sub h1).sub h2
    simpa using h
