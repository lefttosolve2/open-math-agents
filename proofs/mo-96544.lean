import OMAStatements.S_mo_96544

 theorem OMA.solution : type_of% @OMA.S_mo_96544.main := by
  intro x y e he hb
  apply squeeze_zero_norm _ he
  intro n
  have hn : (0:ℝ) < n + 1 := by positivity
  have hsum : |∑ t ∈ Finset.range (n+1), (x t n - y t)| ≤ (n+1 : ℝ) * e n := by
    calc
      _ ≤ ∑ t ∈ Finset.range (n+1), |x t n - y t| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ t ∈ Finset.range (n+1), e n := by
        apply Finset.sum_le_sum
        intro t ht
        exact hb n t (Finset.mem_range.mp ht)
      _ = (n+1 : ℝ) * e n := by simp
  rw [← sub_div, ← Finset.sum_sub_distrib, Real.norm_eq_abs, abs_div, abs_of_pos hn]
  exact (div_le_iff₀ hn).2 (by simpa [mul_comm] using hsum)