import OMAStatements.S_mo_372353

theorem OMA.solution : type_of% @OMA.S_mo_372353.main := by
  intro n hn
  have hne : (Finset.range n).Nonempty := Finset.nonempty_range_iff.mpr (by omega)
  calc
    ∑ j ∈ Finset.range n,
        (Real.exp (-((2 * (j : ℝ) + 2) ^ 2)) - Real.exp (-((2 * (j : ℝ) + 1) ^ 2)))
      < ∑ _ ∈ Finset.range n, (0 : ℝ) := by
          refine Finset.sum_lt_sum_of_nonempty hne fun j _ => ?_
          have hj : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
          have hexp : Real.exp (-((2 * (j : ℝ) + 2) ^ 2)) <
              Real.exp (-((2 * (j : ℝ) + 1) ^ 2)) :=
            Real.exp_lt_exp.mpr (by nlinarith)
          linarith
    _ = 0 := by simp
