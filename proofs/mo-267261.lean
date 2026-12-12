import OMAStatements.S_mo_267261

theorem OMA.solution : type_of% @OMA.S_mo_267261.main := by
  intro t ht
  have hexp : ∀ n : ℕ, Real.exp (-((n : ℝ) * t)) = (Real.exp (-t)) ^ n := fun n => by
    rw [← Real.exp_nat_mul]; congr 1; ring
  have hlt : Real.exp (-t) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have h1 : HasSum (fun n : ℕ => Real.exp (-((n : ℝ) * t))) (1 / (1 - Real.exp (-t))) := by
    simp_rw [hexp, one_div]
    exact hasSum_geometric_of_lt_one (Real.exp_pos _).le hlt
  have hden1 : 1 - Real.exp (-t) ≠ 0 := by linarith
  have hden2 : Real.exp (t / 2) - Real.exp (-(t / 2)) ≠ 0 := by
    have : Real.exp (-(t / 2)) < Real.exp (t / 2) := Real.exp_lt_exp.mpr (by linarith)
    linarith
  have hprod : Real.exp (t / 2) * Real.exp (-t) = Real.exp (-(t / 2)) := by
    rw [← Real.exp_add]; congr 1; ring
  have h2 : 1 / (1 - Real.exp (-t)) = Real.exp (t / 2) / (Real.exp (t / 2) - Real.exp (-(t / 2))) := by
    rw [div_eq_div_iff hden1 hden2]; linarith
  refine ⟨h1, h2, h2.trans ?_⟩
  rw [Real.sinh_eq]; congr 1; ring
