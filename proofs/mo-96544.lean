import OMAStatements.S_mo_96544

theorem OMA.solution : type_of% @OMA.S_mo_96544.main := by
  intro x y e he hb
  apply squeeze_zero_norm _ he
  intro n
  rw [Real.norm_eq_abs, div_sub_div_same, ← Finset.sum_sub_distrib, abs_div,
    abs_of_pos (by positivity : (0:ℝ) < n + 1), div_le_iff₀ (by positivity)]
  calc |∑ t ∈ Finset.range (n+1), (x t n - y t)|
      ≤ ∑ t ∈ Finset.range (n+1), |x t n - y t| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ t ∈ Finset.range (n+1), e n :=
        Finset.sum_le_sum (fun t ht => hb n t (Finset.mem_range.mp ht))
    _ = e n * (n + 1) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
