import OMAStatements.S_mo_267261

theorem OMA.solution : type_of% @OMA.S_mo_267261.main := by
  intro t ht
  have hr0 : 0 ≤ Real.exp (-t) := (Real.exp_pos _).le
  have hr1 : Real.exp (-t) < 1 := by
    have h0 : Real.exp (-t) < Real.exp 0 := Real.exp_lt_exp.mpr (by linarith)
    rwa [Real.exp_zero] at h0
  have h2 : Real.exp (-t) = Real.exp (-(t / 2)) * Real.exp (-(t / 2)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have h3 : Real.exp (t / 2) * Real.exp (-(t / 2)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hne : 1 - Real.exp (-t) ≠ 0 := by linarith
  have hlt : Real.exp (-(t / 2)) < Real.exp (t / 2) := Real.exp_lt_exp.mpr (by linarith)
  have hne2 : Real.exp (t / 2) - Real.exp (-(t / 2)) ≠ 0 := by linarith
  have part2 : 1 / (1 - Real.exp (-t))
      = Real.exp (t / 2) / (Real.exp (t / 2) - Real.exp (-(t / 2))) := by
    rw [div_eq_div_iff hne hne2, h2]
    linear_combination (Real.exp (-(t / 2))) * h3
  refine ⟨?_, part2, ?_⟩
  · have h := hasSum_geometric_of_lt_one hr0 hr1
    have e : (fun n : ℕ => Real.exp (-((n : ℝ) * t))) = fun n : ℕ => Real.exp (-t) ^ n := by
      funext n
      rw [← Real.exp_nat_mul]
      congr 1
      ring
    rw [e, one_div]
    exact h
  · rw [part2, Real.sinh_eq]
    congr 1
    ring
