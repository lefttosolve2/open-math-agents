import OMAStatements.S_mse_2585128
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_2585128.main := by
  intro h
  have hlim : Filter.Tendsto (fun n : ℕ => 1 - 1 / ((n : ℝ) + 1)) Filter.atTop (nhds 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_one_div_add_atTop_nhds_zero_nat
  have hb : ∀ n : ℕ, dist (1 - 1 / ((n : ℝ) + 1)) 0 < 1 := by
    intro n
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    have hle : 1 / ((n : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    rw [Real.dist_eq, sub_zero, abs_lt]
    constructor <;> linarith
  have := h (fun n : ℕ => 1 - 1 / ((n : ℝ) + 1)) 0 1 1 hb hlim
  rw [Real.dist_eq] at this
  norm_num at this
