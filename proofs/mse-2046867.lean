import OMAStatements.S_mse_2046867
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2046867.main := by
  have key : ∀ N : ℕ, ∏ n ∈ Finset.range N, ((2 * (n : ℝ) + 1) / (2 * n + 3)) = 1 / (2 * N + 1) := by
    intro N
    induction N with
    | zero => simp
    | succ k ih =>
      rw [Finset.prod_range_succ, ih]
      push_cast
      field_simp
      ring
  simp only [key]
  apply tendsto_const_nhds.div_atTop
  apply Filter.tendsto_atTop_add_const_right
  exact Filter.Tendsto.const_mul_atTop (by norm_num) tendsto_natCast_atTop_atTop
