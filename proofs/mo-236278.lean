import OMAStatements.S_mo_236278

theorem OMA.solution : type_of% @OMA.S_mo_236278.main := by
  intro t ht C
  obtain ⟨n, hn⟩ := exists_nat_gt (C / t)
  refine ⟨n, ?_⟩
  calc
    C < (n : ℝ) * t := (div_lt_iff₀ ht).mp hn
    _ ≤ ((n : ℝ) + 1) * t :=
      mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) ht.le
    _ ≤ ((n : ℝ) + 1) * t + 1 := le_add_of_nonneg_right zero_le_one
    _ ≤ Real.exp (((n : ℝ) + 1) * t) := Real.add_one_le_exp _
