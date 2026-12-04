import OMAStatements.S_mo_96544

theorem OMA.solution : type_of% @OMA.S_mo_96544.main := by
  intro x y e he hb
  have hbound : ∀ n, |(∑ t ∈ Finset.range (n+1), x t n) / (n+1 : ℝ) -
      (∑ t ∈ Finset.range (n+1), y t) / (n+1 : ℝ)| ≤ |e n| := by
    intro n
    have hn : (0 : ℝ) < n + 1 := by positivity
    rw [← sub_div, ← Finset.sum_sub_distrib, abs_div, abs_of_pos hn, div_le_iff₀ hn]
    calc |∑ t ∈ Finset.range (n+1), (x t n - y t)|
        ≤ ∑ t ∈ Finset.range (n+1), |x t n - y t| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ t ∈ Finset.range (n+1), |e n| :=
          Finset.sum_le_sum fun t ht => (hb n t (Finset.mem_range.1 ht)).trans (le_abs_self _)
      _ = |e n| * (n + 1) := by simp [mul_comm]
  have he' : Filter.Tendsto (fun n => |e n|) Filter.atTop (nhds 0) := by
    simpa using he.abs
  exact squeeze_zero_norm (fun n => by simpa [Real.norm_eq_abs] using hbound n) he'
