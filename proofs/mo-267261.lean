import OMAStatements.S_mo_267261

-- Credit: @nijv (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_267261.main := by
  intro t ht
  have hrew : ∀ n : ℕ, Real.exp (-((n : ℝ) * t)) = (Real.exp (-t)) ^ n := fun n => by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  have hsum : HasSum (fun n : ℕ => Real.exp (-((n : ℝ) * t))) (1 / (1 - Real.exp (-t))) := by
    simp_rw [hrew]
    simpa [one_div] using hasSum_geometric_of_lt_one
      (le_of_lt (Real.exp_pos (-t))) (Real.exp_lt_one_iff.mpr (by linarith))
  have hmul : Real.exp (t / 2) * Real.exp (-t) = Real.exp (-(t / 2)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have h1 : 1 - Real.exp (-t) ≠ 0 := ne_of_gt (by linarith [Real.exp_lt_one_iff.mpr (show -t < 0 by linarith)])
  have h2 : Real.exp (t / 2) - Real.exp (-(t / 2)) ≠ 0 :=
    ne_of_gt (by linarith [Real.exp_lt_exp.mpr (show -(t / 2) < t / 2 by linarith)])
  have heq1 : 1 / (1 - Real.exp (-t)) =
      Real.exp (t / 2) / (Real.exp (t / 2) - Real.exp (-(t / 2))) := by
    rw [div_eq_div_iff h1 h2]
    linear_combination hmul
  refine ⟨hsum, heq1, ?_⟩
  rw [heq1, Real.sinh_eq]
  congr 1
  ring
