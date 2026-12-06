import OMAStatements.S_mse_1155511
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1155511.main := by
  intro x h
  have key : ∀ n, x 0 + ∑ k ∈ Finset.range n, 1 / ((k : ℝ) + 1) ≤ x n := by
    intro n
    induction n with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ]
      have h1 := h m
      linarith
  exact Filter.tendsto_atTop_mono key
    (Filter.tendsto_atTop_add_const_left _ (x 0) Real.tendsto_sum_range_one_div_nat_succ_atTop)
