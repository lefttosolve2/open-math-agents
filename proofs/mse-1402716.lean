import OMAStatements.S_mse_1402716
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1402716.main := by
  apply strictAnti_nat_of_succ_lt
  intro n
  rw [Finset.prod_range_succ _ (n + 1)]
  have hpos : 0 < ∏ k ∈ Finset.range (n + 1), ((2 * k + 1 : ℝ) / (2 * k + 2)) :=
    Finset.prod_pos (fun k _ => by positivity)
  have hlt : (2 * ((n + 1 : ℕ) : ℝ) + 1) / (2 * ((n + 1 : ℕ) : ℝ) + 2) < 1 := by
    rw [div_lt_one (by positivity)]
    linarith
  exact mul_lt_of_lt_one_right hpos hlt
