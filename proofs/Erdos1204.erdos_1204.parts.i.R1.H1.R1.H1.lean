import OMAReductions.R_Erdos1204_erdos_1204_parts_i_R1_H1_R1
import Mathlib

open Finset

theorem OMA.solution : OMA.R_Erdos1204_erdos_1204_parts_i_R1_H1_R1.H1 := by
  have hs (n : ℕ) : Real.log (n + 1 : ℝ) ≤ ∑ i ∈ range n, (1 : ℝ) / (i + 1) := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hp : (0 : ℝ) < n + 1 := by positivity
      have hq : (0 : ℝ) < n + 1 + 1 := by positivity
      have hpos : 0 < ((n : ℝ) + 1 + 1) / (n + 1) := div_pos hq hp
      have hl := Real.log_le_sub_one_of_pos hpos
      rw [Real.log_div hq.ne' hp.ne'] at hl
      have heq : ((n : ℝ) + 1 + 1) / (n + 1) - 1 = 1 / (n + 1) := by
        field_simp <;> ring
      rw [heq] at hl
      push_cast
      rw [sum_range_succ]
      linarith
  exact hs
