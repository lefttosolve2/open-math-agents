import OMAStatements.S_mo_410392

theorem OMA.solution : type_of% @OMA.S_mo_410392.main := by
  let x : Fin 4 → ℝ × ℝ := ![(0, 0), (0, 1), (1, 0), (1, 1)]
  refine ⟨x, ?_, ?_, ?_⟩
  · intro k
    fin_cases k <;> norm_num [x]
  · intro k l h
    rw [Real.le_sqrt (by norm_num) (by positivity)]
    fin_cases k <;> fin_cases l <;> norm_num [x] at *
  · have h : (1 + 4 * 1) / (Real.pi * 1 ^ 2) < (2 : ℝ) := by
      apply (div_lt_iff₀ (by positivity)).2
      nlinarith [Real.pi_gt_three]
    have hh : ⌊(1 + 4 * 1) / (Real.pi * 1 ^ 2)⌋ < (2 : ℤ) :=
      Int.floor_lt.mpr (by exact_mod_cast h)
    omega
