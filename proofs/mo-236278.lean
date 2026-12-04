import OMAStatements.S_mo_236278

-- Credit: @cjchaffin

theorem OMA.solution : type_of% @OMA.S_mo_236278.main := by
  intro t ht C
  obtain ⟨n, hn⟩ := exists_nat_gt (C / t)
  refine ⟨n, ?_⟩
  have h1 : C < ((n : ℝ) + 1) * t := by
    rw [div_lt_iff₀ ht] at hn
    nlinarith
  have h2 := Real.add_one_le_exp (((n : ℝ) + 1) * t)
  linarith
