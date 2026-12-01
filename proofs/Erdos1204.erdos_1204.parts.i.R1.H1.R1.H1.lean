import OMAReductions.R_Erdos1204_erdos_1204_parts_i_R1_H1_R1

-- Step Erdos1204.erdos_1204.parts.i.R1.H1.R1.H1: hypothesis H1 of reduction Erdos1204.erdos_1204.parts.i.R1.H1.R1

theorem OMA.solution : OMA.R_Erdos1204_erdos_1204_parts_i_R1_H1_R1.H1 := by
  intro n
  induction n with
  | zero =>
    simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have h1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have h2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have hstep : Real.log (((n : ℝ) + 2) / ((n : ℝ) + 1)) ≤ 1 / ((n : ℝ) + 1) := by
      have hle := Real.log_le_sub_one_of_pos (div_pos h2 h1)
      have heq : ((n : ℝ) + 2) / ((n : ℝ) + 1) - 1 = 1 / ((n : ℝ) + 1) := by
        have h1ne : (n : ℝ) + 1 ≠ 0 := h1.ne'
        field_simp [h1ne]
        ring
      linarith
    rw [Real.log_div h2.ne' h1.ne'] at hstep
    have hadd : ((n + 1 : ℕ) : ℝ) + 1 = (n : ℝ) + 2 := by
      push_cast
      ring
    rw [hadd]
    linarith
